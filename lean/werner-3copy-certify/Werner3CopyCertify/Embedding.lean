module

public import Werner3CopyCertify.Dyad
public import Werner3CopyCertify.EndpointFamilies

@[expose] public section

namespace Werner3CopyCertify

/-- Extend a finite coordinate vector by zero to a larger index set. -/
def pad {n d : Nat} (f : Fin n → Rat) (i : Fin d) : Rat :=
  if h : i.val < n then f ⟨i.val, h⟩ else 0

theorem sumFin_succ (d : Nat) (f : Fin (d+1) → Rat) :
    sumFin (d+1) f = sumFin d (fun i => f i.castSucc) + f (Fin.last d) := by
  simp [sumFin, List.finRange_succ_last, List.map_append, List.map_map,
    List.sum_append, Function.comp_def, Rat.add_zero]

@[simp] theorem pad_at_castSucc {n d : Nat} (f : Fin n → Rat) (i : Fin d) :
    pad f i.castSucc = pad f i := by
  simp [pad]

@[simp] theorem pad_zero {n d : Nat} (i : Fin d) : pad (fun _ : Fin n => 0) i = 0 := by
  simp [pad]

@[simp] theorem pad_add {n d : Nat} (f g : Fin n → Rat) (i : Fin d) :
    pad (fun j => f j + g j) i = pad f i + pad g i := by
  by_cases h : i.val < n <;> simp [pad, h, Rat.add_zero]

@[simp] theorem pad_mul {n d : Nat} (f g : Fin n → Rat) (i : Fin d) :
    pad (fun j => f j * g j) i = pad f i * pad g i := by
  by_cases h : i.val < n <;> simp [pad, h]

@[simp] theorem pad_diag {n d : Nat} (f : Fin n → Fin n → Rat) (i : Fin d) :
    pad (fun j => pad (f j) i) i = pad (fun j => f j j) i := by
  by_cases h : i.val < n <;> simp [pad, h]

theorem pad_swap {n d : Nat} (f : Fin n → Fin n → Rat) (i j : Fin d) :
    pad (fun a => pad (f a) j) i = pad (fun b => pad (fun a => f a b) i) j := by
  simp [pad]
  split <;> split <;> simp_all

theorem sumFin_pad {n d : Nat} (hd : n ≤ d) (f : Fin n → Rat) :
    sumFin d (pad f) = sumFin n f := by
  induction d with
  | zero =>
    have : n = 0 := by omega
    subst n
    rfl
  | succ d ih =>
    by_cases h : n ≤ d
    · rw [sumFin_succ]
      rw [show (fun i : Fin d => pad f i.castSucc) = pad f from funext (pad_at_castSucc f)]
      rw [ih h]
      have hl : ¬ d < n := by omega
      simp [pad, hl, Rat.add_zero]
    · have hn : n = d+1 := by omega
      subst n
      have he : (pad f : Fin (d+1) → Rat) = f := by
        funext i
        simp [pad, i.isLt]
      rw [he]

def padIndex {n d : Nat} (f : Index n → Rat) (i : Index d) : Rat :=
  pad (fun a => pad (fun b => pad (fun c => f (a,b,c)) i.2.2) i.2.1) i.1

def embed {n d : Nat} (c : Matrix n) : Matrix d := fun i j =>
  padIndex (fun a => padIndex (c a) j) i

def pad4 {n d : Nat} (f : Fin n → Fin n → Fin n → Fin n → Rat)
    (a b c e : Fin d) : Rat :=
  pad (fun a' => pad (fun b' => pad (fun c' => pad (f a' b' c') e) c) b) a

theorem embed_tr1 {n d : Nat} (hd : n ≤ d) (c : Matrix n) (j k b e : Fin d) :
    tr1 (embed c) j k b e = pad4 (tr1 c) j k b e := by
  by_cases hj : j.val < n <;> by_cases hk : k.val < n <;>
    by_cases hb : b.val < n <;> by_cases he : e.val < n <;>
    simp [tr1, embed, padIndex, pad4, pad, hj, hk, hb, he, sumFin_const, Rat.mul_zero]
  rw [← sumFin_pad hd]
  congr 1
  funext i
  by_cases hi : i.val < n <;> simp [pad, hi]

theorem embed_tr2 {n d : Nat} (hd : n ≤ d) (c : Matrix n) (j k b e : Fin d) :
    tr2 (embed c) j k b e = pad4 (tr2 c) j k b e := by
  by_cases hj : j.val < n <;> by_cases hk : k.val < n <;>
    by_cases hb : b.val < n <;> by_cases he : e.val < n <;>
    simp [tr2, embed, padIndex, pad4, pad, hj, hk, hb, he, sumFin_const, Rat.mul_zero]
  rw [← sumFin_pad hd]
  congr 1
  funext i
  by_cases hi : i.val < n <;> simp [pad, hi]

theorem embed_tr3 {n d : Nat} (hd : n ≤ d) (c : Matrix n) (j k b e : Fin d) :
    tr3 (embed c) j k b e = pad4 (tr3 c) j k b e := by
  by_cases hj : j.val < n <;> by_cases hk : k.val < n <;>
    by_cases hb : b.val < n <;> by_cases he : e.val < n <;>
    simp [tr3, embed, padIndex, pad4, pad, hj, hk, hb, he, sumFin_const, Rat.mul_zero]
  rw [← sumFin_pad hd]
  congr 1
  funext i
  by_cases hi : i.val < n <;> simp [pad, hi]

def pad2 {n d : Nat} (f : Fin n → Fin n → Rat) (a b : Fin d) : Rat :=
  pad (fun a' => pad (f a') b) a

theorem embed_tr12 {n d : Nat} (hd : n ≤ d) (c : Matrix n) (a b : Fin d) :
    tr12 (embed c) a b = pad2 (tr12 c) a b := by
  by_cases ha : a.val < n <;> by_cases hb : b.val < n <;>
    simp [tr12, embed, padIndex, pad2, pad, ha, hb, sumFin_const, Rat.mul_zero]
  rw [← sumFin_pad hd]
  congr 1
  funext i
  by_cases hi : i.val < n
  · simp [pad, hi]
    rw [← sumFin_pad hd]
    congr 1
    funext j
    by_cases hj : j.val < n <;> simp [pad, hj]
  · simp [pad, hi, sumFin_const, Rat.mul_zero]

theorem embed_tr13 {n d : Nat} (hd : n ≤ d) (c : Matrix n) (a b : Fin d) :
    tr13 (embed c) a b = pad2 (tr13 c) a b := by
  by_cases ha : a.val < n <;> by_cases hb : b.val < n <;>
    simp [tr13, embed, padIndex, pad2, pad, ha, hb, sumFin_const, Rat.mul_zero]
  rw [← sumFin_pad hd]
  congr 1
  funext i
  by_cases hi : i.val < n
  · simp [pad, hi]
    rw [← sumFin_pad hd]
    congr 1
    funext j
    by_cases hj : j.val < n <;> simp [pad, hj]
  · simp [pad, hi, sumFin_const, Rat.mul_zero]

theorem embed_tr23 {n d : Nat} (hd : n ≤ d) (c : Matrix n) (a b : Fin d) :
    tr23 (embed c) a b = pad2 (tr23 c) a b := by
  by_cases ha : a.val < n <;> by_cases hb : b.val < n <;>
    simp [tr23, embed, padIndex, pad2, pad, ha, hb, sumFin_const, Rat.mul_zero]
  rw [← sumFin_pad hd]
  congr 1
  funext i
  by_cases hi : i.val < n
  · simp [pad, hi]
    rw [← sumFin_pad hd]
    congr 1
    funext j
    by_cases hj : j.val < n <;> simp [pad, hj]
  · simp [pad, hi, sumFin_const, Rat.mul_zero]

private theorem sum_pad_inside {n d k : Nat} (f : Fin n → Fin k → Rat) (i : Fin d) :
    (sumFin k fun j => pad (fun a => f a j) i) = pad (fun a => sumFin k (f a)) i := by
  by_cases hi : i.val < n <;> simp [pad, hi, sumFin_const]

private theorem pad_square {n d : Nat} (f : Fin n → Rat) (i : Fin d) :
    sq (pad f i) = pad (fun a => sq (f a)) i := by
  by_cases hi : i.val < n <;> simp [sq, pad, hi]

theorem embed_t0 {n d : Nat} (hd : n ≤ d) (c : Matrix n) : t0 (embed (d := d) c) = t0 c := by
  unfold t0 normSq
  change (sumFin d fun i => sumFin d fun j => sumFin d fun k => sumFin d fun a =>
    sumFin d fun b => sumFin d fun e => sq (embed c (i,j,k) (a,b,e))) = _
  simp only [embed, padIndex, pad_square, sum_pad_inside, sumFin_pad hd]
  rfl

theorem embed_q {n d : Nat} (hd : n ≤ d) (a : Rat) (c : Matrix n) :
    q a (embed (d := d) c) = q a c := by
  have traceEq : trace (embed (d := d) c) = trace c := by
    change (sumFin d fun i => tr23 (embed c) i i) = _
    simp only [embed_tr23 hd, pad2, pad_diag, sumFin_pad hd]
    rfl
  simp only [q, embed_t0 hd, t1, t2, t3, traceEq, embed_tr1 hd, embed_tr2 hd,
    embed_tr3 hd, embed_tr12 hd, embed_tr13 hd, embed_tr23 hd, pad4, pad2,
    pad_square, sum_pad_inside, sumFin_pad hd]

private def restrictIndex {n d : Nat} (i : Index d)
    (h : i.1.val < n ∧ i.2.1.val < n ∧ i.2.2.val < n) : Index n :=
  (⟨_, h.1⟩, ⟨_, h.2.1⟩, ⟨_, h.2.2⟩)

private theorem padIndex_apply {n d : Nat} (f : Index n → Rat) (i : Index d) :
    padIndex f i = if h : i.1.val < n ∧ i.2.1.val < n ∧ i.2.2.val < n
      then f (restrictIndex i h) else 0 := by
  by_cases h : i.1.val < n <;> by_cases k : i.2.1.val < n <;> by_cases l : i.2.2.val < n <;>
    simp [padIndex, pad, restrictIndex, h, k, l]

theorem embed_rank {n d : Nat} {c : Matrix n} (hr : RankAtMostTwo c) :
    RankAtMostTwo (embed (d := d) c) := by
  obtain ⟨u,v,x,y,h⟩ := hr
  refine ⟨padIndex u, padIndex v, padIndex x, padIndex y, ?_⟩
  intro i j
  by_cases hi : i.1.val < n ∧ i.2.1.val < n ∧ i.2.2.val < n <;>
    by_cases hj : j.1.val < n ∧ j.2.1.val < n ∧ j.2.2.val < n <;>
    simp [embed, padIndex_apply, hi, hj, h, Rat.add_zero]

private def liftIndex {n d : Nat} (hd : n ≤ d) (i : Index n) : Index d :=
  (i.1.castLE hd, i.2.1.castLE hd, i.2.2.castLE hd)

private theorem embed_at {n d : Nat} (hd : n ≤ d) (c : Matrix n) (i j : Index n) :
    embed c (liftIndex hd i) (liftIndex hd j) = c i j := by
  simp [embed, liftIndex, padIndex, pad, i.1.isLt, i.2.1.isLt, i.2.2.isLt,
    j.1.isLt, j.2.1.isLt, j.2.2.isLt]

theorem embed_minor {n d : Nat} (hd : n ≤ d) {c : Matrix n} (h : HasRankTwoMinor c) :
    HasRankTwoMinor (embed (d := d) c) := by
  obtain ⟨i,j,k,l,hm⟩ := h
  exact ⟨liftIndex hd i, liftIndex hd j, liftIndex hd k, liftIndex hd l, by simpa only [embed_at] using hm⟩

end Werner3CopyCertify

end
