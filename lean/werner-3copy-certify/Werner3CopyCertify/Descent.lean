module

public import Werner3CopyCertify.OneSite

@[expose] public section

namespace Werner3CopyCertify.Descent

/-- A local contraction reads one entry or takes the trace. -/
inductive Probe (d : Nat)
  | entry (i j : Fin d)
  | diag

def read {d} (p : Probe d) (x : Fin d → Fin d → Rat) : Rat :=
  match p with
  | .entry i j => x i j
  | .diag => sumFin d fun i => x i i

private theorem read_scale {d} (p : Probe d) (a : Rat) (x : Fin d → Fin d → Rat) :
    read p (fun i j => a*x i j) = a*read p x := by
  cases p with
  | entry => rfl
  | diag => exact sumFin_scale _ _ _

def amplitude {d} (c : Matrix d) (x y z : Probe d) : Rat :=
  read x fun i a => read y fun j b => read z fun k e => c (i,j,k) (a,b,e)

def weigh {d} (a : Rat) (f : Probe d → Rat) : Rat :=
  (sumFin d fun i => sumFin d fun j => f (.entry i j)) - a * f .diag

def form {d} (a b c : Rat) (M : Matrix d) : Rat :=
  weigh a fun x => weigh b fun y => weigh c fun z => sq (amplitude M x y z)

private theorem sum_sub {d} (f g : Fin d → Rat) :
    (sumFin d fun i => f i-g i) = sumFin d f - sumFin d g := by
  have neg (v : Rat) : (-1)*v = -v := by grind only
  simpa [Rat.sub_eq_add_neg, neg] using sumFin_linear d f g 1 (-1)

private theorem list_swap (xs : List α) (ys : List β) (f : α → β → Rat) :
    (xs.map fun x => (ys.map (f x)).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  have addMap (a b : β → Rat) :
      (ys.map fun y => a y+b y).sum = (ys.map a).sum + (ys.map b).sum := by
    induction ys with
    | nil => simp [Rat.zero_add]
    | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih]; grind only
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    clear addMap
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [List.map_cons, List.sum_cons, Rat.zero_add]; exact ih
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, addMap, ih]

private theorem swap {d} (f : Fin d → Fin d → Rat) :
    (sumFin d fun i => sumFin d (f i)) = (sumFin d fun j => sumFin d fun i => f i j) :=
  list_swap _ _ _

private theorem weigh_scale {d} (a t : Rat) (f : Probe d → Rat) :
    weigh a (fun p => t*f p) = t*weigh a f := by
  simp only [weigh, sumFin_scale]; grind only

private theorem weigh_comm {d} (a b : Rat) (f : Probe d → Probe d → Rat) :
    (weigh a fun p => weigh b (f p)) = (weigh b fun q => weigh a fun p => f p q) := by
  simp only [weigh, sum_sub, sumFin_scale]
  have h : (sumFin d fun i => sumFin d fun j => sumFin d fun k => sumFin d fun l =>
      f (.entry i j) (.entry k l)) =
      (sumFin d fun k => sumFin d fun l => sumFin d fun i => sumFin d fun j =>
      f (.entry i j) (.entry k l)) := by
    conv => lhs; arg 2; ext i; rw [swap]; arg 2; ext k; rw [swap]
    conv => lhs; rw [swap]; arg 2; ext k; rw [swap]
  rw [h]; grind only

private theorem piece000 {d} (c : Matrix d) :
    (sumFin d fun i => sumFin d fun a => sumFin d fun j => sumFin d fun b => sumFin d fun k => sumFin d fun e => sq (c (i,j,k) (a,b,e))) =
    (sumFin d fun i => sumFin d fun j => sumFin d fun k => sumFin d fun a => sumFin d fun b => sumFin d fun e => sq (c (i,j,k) (a,b,e))) := by
  conv => lhs; arg 2; ext i; rw [swap]
  conv => lhs; arg 2; ext i; arg 2; ext j; arg 2; ext a; rw [swap]
  conv => lhs; arg 2; ext i; arg 2; ext j; rw [swap]

private theorem piece001 {d} (c : Matrix d) :
    (sumFin d fun i => sumFin d fun a => sumFin d fun j => sumFin d fun b => sq (sumFin d fun k => c (i,j,k) (a,b,k))) =
    (sumFin d fun i => sumFin d fun j => sumFin d fun a => sumFin d fun b => sq (sumFin d fun k => c (i,j,k) (a,b,k))) := by
  conv => lhs; arg 2; ext i; rw [swap]

private theorem piece010 {d} (c : Matrix d) :
    (sumFin d fun i => sumFin d fun a => sumFin d fun k => sumFin d fun e => sq (sumFin d fun j => c (i,j,k) (a,j,e))) =
    (sumFin d fun i => sumFin d fun k => sumFin d fun a => sumFin d fun e => sq (sumFin d fun j => c (i,j,k) (a,j,e))) := by
  conv => lhs; arg 2; ext i; rw [swap]

private theorem piece100 {d} (c : Matrix d) :
    (sumFin d fun j => sumFin d fun b => sumFin d fun k => sumFin d fun e => sq (sumFin d fun i => c (i,j,k) (i,b,e))) =
    (sumFin d fun j => sumFin d fun k => sumFin d fun b => sumFin d fun e => sq (sumFin d fun i => c (i,j,k) (i,b,e))) := by
  conv => lhs; arg 2; ext j; rw [swap]

/-- The three local signed sums reproduce all eight squared partial traces. -/
theorem form_eq_q {d} (a : Rat) (c : Matrix d) : form a a a c = q a c := by
  simp only [form, weigh, amplitude, read, sum_sub, sumFin_scale, q, t0, t1, t2, t3,
    normSq, tr1, tr2, tr3, tr12, tr13, tr23, trace]
  rw [piece000, piece001, piece010, piece100]
  unfold sq
  grind only

private def flag {d} (z o i j : Fin d) : Rat :=
  if i = z then (if j = o then 1 else 0) else 0

private def gate {d} (z o : Fin d) : Probe d → Rat
  | .entry i j => flag z o i j
  | .diag => 0

private theorem read_flag {d} {z o : Fin d} (h : z ≠ o) (p : Probe d) (v : Rat) :
    read p (fun i j => flag z o i j * v) = gate z o p * v := by
  cases p with
  | entry => rfl
  | diag =>
    have hz (i : Fin d) : flag z o i i = 0 := by
      by_cases he : i = z
      · subst i; simp [flag, h]
      · simp [flag, he]
    simp [read, hz, gate, sumFin_const]

private theorem weigh_gate {d} (z o : Fin d) (a w : Rat) :
    weigh a (fun p => sq (gate z o p)*w) = w := by
  have line (i : Fin d) : (sumFin d fun j => sq (flag z o i j)*w) =
      (if i=z then w else 0) := by
    by_cases h : i=z
    · subst i
      have term (j : Fin d) : sq (flag z o z j)*w = (if j=o then w else 0) := by
        by_cases he : j=o <;> simp [flag, he, sq]
      simp only [term, sumFin_delta, ite_true]
    · simp [flag, h, sq, sumFin_const]
  simp only [weigh, gate, line, sumFin_delta]
  unfold sq; grind only

private theorem blend {d} {a b : Rat} (hb : 0 < b) (ha : 0 ≤ a) (hab : a ≤ b)
    (f : Probe d → Rat) (h : 0 ≤ weigh b f)
    (he : ∀ i j, 0 ≤ f (.entry i j)) : 0 ≤ weigh a f := by
  have ht : 0 ≤ a/b := Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))
  have hu : 0 ≤ (b-a)/b := Rat.mul_nonneg (by grind only) (Rat.le_of_lt (Rat.inv_pos.mpr hb))
  have hp := Rat.mul_nonneg ht h
  have hq := Rat.mul_nonneg hu (sumFin_nonneg d _ fun i => sumFin_nonneg d _ (he i))
  have cancel := Rat.div_mul_cancel (a := a) (Rat.ne_of_gt hb)
  have cancel' := Rat.div_mul_cancel (a := b-a) (Rat.ne_of_gt hb)
  have sum : a/b + (b-a)/b = 1 := by
    have factor : (a/b + (b-a)/b)*b = 1*b := by grind only
    have eqn := congrArg (fun t : Rat => t*b⁻¹) factor
    have inv := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt hb)
    simp only [Rat.div_def] at inv
    grind only
  unfold weigh at *
  have eqn : (sumFin d fun i => sumFin d fun j => f (.entry i j)) - a*f .diag =
      (a/b)*((sumFin d fun i => sumFin d fun j => f (.entry i j))-b*f .diag) +
      ((b-a)/b)*(sumFin d fun i => sumFin d fun j => f (.entry i j)) := by
    rw [← show 1 - a/b = (b-a)/b by grind only]
    grind only
  rw [eqn]; exact Rat.add_nonneg hp hq


private def slice1 {d} (lo hi u v : Fin d) (M : Matrix d) : Matrix d :=
  fun i j => flag lo hi i.1 j.1 * M (u,i.2.1,i.2.2) (v,j.2.1,j.2.2)

private theorem rank_slice1 {d} (lo hi u v : Fin d) {M : Matrix d} (h : RankAtMostTwo M) :
    RankAtMostTwo (slice1 lo hi u v M) := by
  obtain ⟨f,g,f',g',hm⟩ := h
  refine ⟨fun i => if i.1=lo then f (u,i.2.1,i.2.2) else 0,
    fun j => if j.1=hi then g (v,j.2.1,j.2.2) else 0,
    fun i => if i.1=lo then f' (u,i.2.1,i.2.2) else 0,
    fun j => if j.1=hi then g' (v,j.2.1,j.2.2) else 0, ?_⟩
  intro i j
  by_cases h1 : i.1=lo <;> by_cases h2 : j.1=hi <;>
    simp [slice1, flag, h1, h2, hm, Rat.add_zero]

private theorem amplitude_slice1 {d} {lo hi : Fin d} (h : lo ≠ hi) (u v : Fin d)
    (M : Matrix d) (x y z : Probe d) :
    amplitude (slice1 lo hi u v M) x y z =
      gate lo hi x * amplitude M (.entry u v) y z := by
  simp only [amplitude, slice1, read_scale, read_flag h]
  rfl

private theorem form_slice1 {d} {lo hi : Fin d} (h : lo ≠ hi) (u v : Fin d)
    (a b c : Rat) (M : Matrix d) :
    form a b c (slice1 lo hi u v M) = (weigh b fun y => weigh c fun z => sq (amplitude M (.entry u v) y z)) := by
  rw [form]
  simp only [amplitude_slice1 h, show ∀ v w : Rat, sq (v*w) = sq v*sq w by
    intro v w; unfold sq; grind only, weigh_scale, weigh_gate]

private theorem descend1 {d} (lo hi : Fin d) (hne : lo ≠ hi)
    (a b c t : Rat) (hp : 0 < a) (ht : 0 ≤ t) (hle : t ≤ a)
    (h : ∀ M : Matrix d, RankAtMostTwo M → 0 ≤ form a b c M)
    (M : Matrix d) (hr : RankAtMostTwo M) : 0 ≤ form t b c M := by
  rw [form]
  apply blend hp ht hle
  · rw [← form]
    exact h M hr
  · intro u v
    rw [← form_slice1 hne u v a b c M]
    exact h _ (rank_slice1 lo hi u v hr)

private theorem order2 {d} (a b c : Rat) (M : Matrix d) :
    form a b c M = (weigh b fun y => weigh a fun x => weigh c fun z => sq (amplitude M x y z)) := by
  unfold form
  rw [weigh_comm]

private def slice2 {d} (lo hi u v : Fin d) (M : Matrix d) : Matrix d :=
  fun i j => flag lo hi i.2.1 j.2.1 * M (i.1,u,i.2.2) (j.1,v,j.2.2)

private theorem rank_slice2 {d} (lo hi u v : Fin d) {M : Matrix d} (h : RankAtMostTwo M) :
    RankAtMostTwo (slice2 lo hi u v M) := by
  obtain ⟨f,g,f',g',hm⟩ := h
  refine ⟨fun i => if i.2.1=lo then f (i.1,u,i.2.2) else 0,
    fun j => if j.2.1=hi then g (j.1,v,j.2.2) else 0,
    fun i => if i.2.1=lo then f' (i.1,u,i.2.2) else 0,
    fun j => if j.2.1=hi then g' (j.1,v,j.2.2) else 0, ?_⟩
  intro i j
  by_cases h1 : i.2.1=lo <;> by_cases h2 : j.2.1=hi <;>
    simp [slice2, flag, h1, h2, hm, Rat.add_zero]

private theorem amplitude_slice2 {d} {lo hi : Fin d} (h : lo ≠ hi) (u v : Fin d)
    (M : Matrix d) (x y z : Probe d) :
    amplitude (slice2 lo hi u v M) x y z =
      gate lo hi y * amplitude M x (.entry u v) z := by
  simp only [amplitude, slice2, read_scale, read_flag h]
  rfl

private theorem form_slice2 {d} {lo hi : Fin d} (h : lo ≠ hi) (u v : Fin d)
    (a b c : Rat) (M : Matrix d) :
    form a b c (slice2 lo hi u v M) = (weigh a fun x => weigh c fun z => sq (amplitude M x (.entry u v) z)) := by
  rw [order2]
  simp only [amplitude_slice2 h, show ∀ v w : Rat, sq (v*w) = sq v*sq w by
    intro v w; unfold sq; grind only, weigh_scale, weigh_gate]

private theorem descend2 {d} (lo hi : Fin d) (hne : lo ≠ hi)
    (a b c t : Rat) (hp : 0 < b) (ht : 0 ≤ t) (hle : t ≤ b)
    (h : ∀ M : Matrix d, RankAtMostTwo M → 0 ≤ form a b c M)
    (M : Matrix d) (hr : RankAtMostTwo M) : 0 ≤ form a t c M := by
  rw [order2]
  apply blend hp ht hle
  · rw [← order2]
    exact h M hr
  · intro u v
    rw [← form_slice2 hne u v a b c M]
    exact h _ (rank_slice2 lo hi u v hr)

private theorem order3 {d} (a b c : Rat) (M : Matrix d) :
    form a b c M = (weigh c fun z => weigh a fun x => weigh b fun y => sq (amplitude M x y z)) := by
  unfold form
  conv => lhs; arg 2; ext x; rw [weigh_comm]
  rw [weigh_comm]

private def slice3 {d} (lo hi u v : Fin d) (M : Matrix d) : Matrix d :=
  fun i j => flag lo hi i.2.2 j.2.2 * M (i.1,i.2.1,u) (j.1,j.2.1,v)

private theorem rank_slice3 {d} (lo hi u v : Fin d) {M : Matrix d} (h : RankAtMostTwo M) :
    RankAtMostTwo (slice3 lo hi u v M) := by
  obtain ⟨f,g,f',g',hm⟩ := h
  refine ⟨fun i => if i.2.2=lo then f (i.1,i.2.1,u) else 0,
    fun j => if j.2.2=hi then g (j.1,j.2.1,v) else 0,
    fun i => if i.2.2=lo then f' (i.1,i.2.1,u) else 0,
    fun j => if j.2.2=hi then g' (j.1,j.2.1,v) else 0, ?_⟩
  intro i j
  by_cases h1 : i.2.2=lo <;> by_cases h2 : j.2.2=hi <;>
    simp [slice3, flag, h1, h2, hm, Rat.add_zero]

private theorem amplitude_slice3 {d} {lo hi : Fin d} (h : lo ≠ hi) (u v : Fin d)
    (M : Matrix d) (x y z : Probe d) :
    amplitude (slice3 lo hi u v M) x y z =
      gate lo hi z * amplitude M x y (.entry u v) := by
  simp only [amplitude, slice3, read_scale, read_flag h]
  rfl

private theorem form_slice3 {d} {lo hi : Fin d} (h : lo ≠ hi) (u v : Fin d)
    (a b c : Rat) (M : Matrix d) :
    form a b c (slice3 lo hi u v M) = (weigh a fun x => weigh b fun y => sq (amplitude M x y (.entry u v))) := by
  rw [order3]
  simp only [amplitude_slice3 h, show ∀ v w : Rat, sq (v*w) = sq v*sq w by
    intro v w; unfold sq; grind only, weigh_scale, weigh_gate]

private theorem descend3 {d} (lo hi : Fin d) (hne : lo ≠ hi)
    (a b c t : Rat) (hp : 0 < c) (ht : 0 ≤ t) (hle : t ≤ c)
    (h : ∀ M : Matrix d, RankAtMostTwo M → 0 ≤ form a b c M)
    (M : Matrix d) (hr : RankAtMostTwo M) : 0 ≤ form a b t M := by
  rw [order3]
  apply blend hp ht hle
  · rw [← order3]
    exact h M hr
  · intro u v
    rw [← form_slice3 hne u v a b c M]
    exact h _ (rank_slice3 lo hi u v hr)


/-- Compressing a site onto an off-diagonal matrix unit preserves the two-dyad
rank bound. Mixing these compressions with the identity lowers each parameter. -/
theorem interval_of_nonnegAt {d : Nat} (hd : 2 ≤ d) {a b : Rat}
    (hb : 0 < b) (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ∀ M : Matrix d, RankAtMostTwo M → 0 ≤ q b M)
    (M : Matrix d) (hr : RankAtMostTwo M) : 0 ≤ q a M := by
  let lo : Fin d := ⟨0, by omega⟩
  let hi : Fin d := ⟨1, by omega⟩
  have hn : lo ≠ hi := by intro eqn; have := congrArg Fin.val eqn; contradiction
  have h0 (C : Matrix d) (hc : RankAtMostTwo C) : 0 ≤ form b b b C := by
    rw [form_eq_q]; exact h C hc
  have h1 := descend1 lo hi hn b b b a hb ha hab h0
  have h2 := descend2 lo hi hn a b b a hb ha hab h1
  rw [← form_eq_q]
  exact descend3 lo hi hn a a b a hb ha hab h2 M hr

end Werner3CopyCertify.Descent

end
