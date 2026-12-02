module

public import QhbQubitCertify.BallIntersection

@[expose] public section

namespace QhbQubitCertify

/-- Clearing denominators in the comparison of two products of ratios. -/
theorem ratio_product_mono (a b c d e f : Nat)
    (h₁ : a * d ≤ b * c) (h₂ : e * d ≤ f * c) :
    a * e * (d * d) ≤ b * f * (c * c) := by
  have h := Nat.mul_le_mul h₁ h₂
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

/-- Adding the same nonnegative multiple preserves an increment-ratio order. -/
theorem increment_ratio_mono (a b x y k : Nat) (h : x * b ≤ a * y) :
    (a + k*x) * b ≤ a * (b + k*y) := by
  have hm := Nat.mul_le_mul_left k h
  simpa only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
    Nat.add_le_add_left hm (a*b)

/-- Length recursion reduces the product-ratio comparison to its two increment
inequalities. This is the algebraic step after establishing those inequalities. -/
theorem length_ratio_step (C V L C₁ V₁ L₁ k : Nat)
    (hc : C₁ * L ≤ C * L₁) (hv : V₁ * L ≤ V * L₁) :
    (C + k*C₁) * (V + k*V₁) * (L*L) ≤
      C * V * ((L + k*L₁) * (L + k*L₁)) := by
  exact ratio_product_mono _ _ _ _ _ _
    (increment_ratio_mono C L C₁ L₁ k hc)
    (increment_ratio_mono V L V₁ L₁ k hv)


/-- The larger local distance consumes at least half the differing support. -/
theorem local_radius_half (a b c s : Nat) (h : a+b+c=s) :
    s ≤ 2 * (c + max a b) := by
  have ha : a ≤ max a b := Nat.le_max_left a b
  have hb : b ≤ max a b := Nat.le_max_right a b
  omega

/-- The denominator-cleared inequality in (S18), obtained directly from the
local radius and the length bound. -/
theorem overlap_shell_comparison (m t s h p : Nat)
    (hm : 2*t ≤ m+1) (hh : s ≤ 2*h) :
    (t-p) * (s-h) ≤ h * (m-t+p+1) := by
  have hs : s-h ≤ h := by omega
  have ht : t-p ≤ m-t+p+1 := by omega
  simpa only [Nat.mul_comm] using Nat.mul_le_mul ht hs

/-- A cell of the distance-pair table after adjoining a common coordinate. -/
def commonCell (p q t w : Nat) : Nat :=
  (if p ≤ t ∧ q ≤ t then w else 0) +
    3 * (if p < t ∧ q < t then w else 0)

/-- The same distance-pair cell after adjoining a differing coordinate. -/
def differentCell (p q t w : Nat) : Nat :=
  (if p ≤ t ∧ q < t then w else 0) +
    (if p < t ∧ q ≤ t then w else 0) +
    2 * (if p < t ∧ q < t then w else 0)

/-- The doubly outer-shell cell. -/
def boundaryCell (p q t w : Nat) : Nat :=
  if p = t ∧ q = t then w else 0

/-- The exact one-coordinate classification behind (S31), for each distance
pair separately. No restriction on the radius or the cell weight is needed. -/
theorem commonCell_eq_different_add_boundary (p q t w : Nat) :
    commonCell p q t w = differentCell p q t w + boundaryCell p q t w := by
  unfold commonCell differentCell boundaryCell
  split <;> split <;> split <;> split <;> split <;> omega

theorem sumBelow_add (n : Nat) (f g : Nat → Nat) :
    sumBelow n (fun i => f i + g i) = sumBelow n f + sumBelow n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumBelow, ih]; omega

/-- Summed one-coordinate classification for an arbitrary distance-pair table. -/
theorem separation_difference_table (n t : Nat) (A : Nat → Nat → Nat) :
    sumBelow n (fun p => sumBelow n (fun q => commonCell p q t (A p q))) =
    sumBelow n (fun p => sumBelow n (fun q => differentCell p q t (A p q))) +
    sumBelow n (fun p => sumBelow n (fun q => boundaryCell p q t (A p q))) := by
  rw [← sumBelow_add]
  apply congrArg (sumBelow n)
  funext p
  rw [← sumBelow_add]
  apply congrArg (sumBelow n)
  funext q
  exact commonCell_eq_different_add_boundary p q t (A p q)


theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [choose, ih, Nat.add_comm]

theorem choose_mul (n k : Nat) :
    (k+1) * choose (n+1) (k+1) = (n+1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [choose]
  | succ n ih =>
    cases k with
    | zero => simp [choose, choose_one, Nat.add_comm, Nat.add_left_comm]
    | succ k =>
      have h1 := ih k
      have h2 := ih (k+1)
      change (k+2) * choose (n+1) (k+2) = (n+1) * choose n (k+1) at h2
      have hp : choose (n+1) (k+1) = choose n k + choose n (k+1) := rfl
      change (k+2) * (choose (n+1) (k+1) + choose (n+1) (k+2)) =
        (n+2) * (choose n k + choose n (k+1))
      simp only [Nat.add_mul, Nat.mul_add] at h1 h2 ⊢
      omega

theorem choose_adjacent (n k : Nat) (hk : k ≤ n) :
    (k+1)*choose (n+1) (k+1) = (n+1-k)*choose (n+1) k := by
  rw [choose_mul]
  cases k with
  | zero => simp [choose]
  | succ k =>
    have h2 := choose_mul n k
    have hp : choose (n+1) (k+1) = choose n k + choose n (k+1) := rfl
    have hd : n+1-(k+1)+(k+1) = n+1 := by omega
    have hsum : (n+1-(k+1))*choose (n+1) (k+1) + (k+1)*choose (n+1) (k+1) =
        (n+1)*choose n k + (n+1)*choose n (k+1) := by
      rw [← Nat.add_mul, hd, hp, Nat.mul_add]
    omega


theorem shell_adjacent (n k : Nat) (hk : k ≤ n) :
    (k+1) * shell (n+1) (k+1) = 3 * (n+1-k) * shell (n+1) k := by
  have h := congrArg (fun x => x * (3^k*3)) (choose_adjacent n k hk)
  simpa only [shell, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h


/-- The adjacent-shell ratio comparison, with all denominators cleared. -/
theorem adjacent_shell_ratio (N M r t : Nat) (hr : r < N) (ht : t < M)
    (h : (r+1)*(M-t) ≤ (t+1)*(N-r)) :
    shell N r * shell M (t+1) ≤ shell M t * shell N (r+1) := by
  cases N with
  | zero => omega
  | succ n =>
    cases M with
    | zero => omega
    | succ m =>
      have hN := shell_adjacent n r (by omega)
      have hM := shell_adjacent m t (by omega)
      have hleft :
          (3 * (n+1-r) * (m+1-t)) * (shell (n+1) r * shell (m+1) (t+1)) =
          ((r+1)*(m+1-t)) * (shell (n+1) (r+1)*shell (m+1) (t+1)) := by
        calc
          _ = (3 * (n+1-r) * shell (n+1) r) * ((m+1-t)*shell (m+1) (t+1)) := by ac_rfl
          _ = _ := by rw [← hN]; ac_rfl
      have hright :
          (3 * (n+1-r) * (m+1-t)) * (shell (m+1) t * shell (n+1) (r+1)) =
          ((t+1)*(n+1-r)) * (shell (n+1) (r+1)*shell (m+1) (t+1)) := by
        calc
          _ = (3 * (m+1-t) * shell (m+1) t) * ((n+1-r)*shell (n+1) (r+1)) := by ac_rfl
          _ = _ := by rw [← hM]; ac_rfl
      have hprod := Nat.mul_le_mul_right (shell (n+1) (r+1)*shell (m+1) (t+1)) h
      apply Nat.le_of_mul_le_mul_left (c := 3 * (n+1-r) * (m+1-t))
      · rw [hleft, hright]
        exact hprod
      · have hn : 0 < n+1-r := by omega
        have hm : 0 < m+1-t := by omega
        exact Nat.mul_pos (Nat.mul_pos (by omega) hn) hm


theorem subtract_product_mono (a b c d : Nat) (hb : b ≤ a) (hd : d ≤ c)
    (h : a*d ≤ b*c) : (a-b)*c ≤ a*(c-d) := by
  have hbc := Nat.mul_le_mul_right c hb
  have had := Nat.mul_le_mul_left a hd
  simp only [Nat.sub_mul, Nat.mul_sub_left_distrib]
  omega

/-- The paper's adjacent-shell comparison (S17), in cross-multiplied form.
Indices are guarded so each displayed shell is an actual nonnegative index. -/
theorem overlap_adjacent_shells (m t s h p : Nat)
    (hm : 2*t ≤ m+1) (hs : s ≤ m) (hh : s ≤ 2*h) (hh' : h ≤ s)
    (hp : p < t-h) :
    shell (m-s) (t-h-p-1) * shell m (t-p) ≤
      shell m (t-p-1) * shell (m-s) (t-h-p) := by
  have hr : t-h-p-1 < m-s := by omega
  have ht : t-p-1 < m := by omega
  have h0 := overlap_shell_comparison m t s h p hm hh
  have hb : h ≤ t-p := by omega
  have hd : s-h ≤ m-t+p+1 := by omega
  have h1 := subtract_product_mono (t-p) h (m-t+p+1) (s-h) hb hd h0
  have ha : t-h-p-1+1 = (t-p)-h := by omega
  have hb' : m-(t-p-1) = m-t+p+1 := by omega
  have hc : t-p-1+1 = t-p := by omega
  have hd' : m-s-(t-h-p-1) = (m-t+p+1)-(s-h) := by omega
  have hmetric : (t-h-p-1+1) * (m-(t-p-1)) ≤
      (t-p-1+1) * (m-s-(t-h-p-1)) := by
    rw [ha, hb', hc, hd']
    exact h1
  have hres := adjacent_shell_ratio (m-s) m (t-h-p-1) (t-p-1) hr ht hmetric
  have hc' : t-h-p-1+1 = t-h-p := by omega
  simpa only [hc, hc'] using hres


theorem choose_pos_of_le (n k : Nat) (h : k ≤ n) : 0 < choose n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    simp [choose]
  | succ n ih =>
    cases k with
    | zero => simp [choose]
    | succ k =>
      have hp := ih k (by omega)
      change 0 < choose n k + choose n (k+1)
      omega

theorem shell_pos_of_le (n k : Nat) (h : k ≤ n) : 0 < shell n k := by
  unfold shell
  exact Nat.mul_pos (Nat.pow_pos (by omega)) (choose_pos_of_le n k h)

theorem sumBelow_shift_local (n : Nat) (f : Nat → Nat) :
    sumBelow (n+1) f = f 0 + sumBelow n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    simp only [sumBelow] at ih ⊢
    rw [ih]
    simp only [Nat.add_assoc]

theorem sumBelow_reverse (n : Nat) (f : Nat → Nat) :
    sumBelow (n+1) (fun p => f (n-p)) = sumBelow (n+1) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumBelow_shift_local]
    have heq : (fun p => f (n+1-(p+1))) = (fun p => f (n-p)) := by
      funext p
      congr 1
      omega
    rw [heq, ih]
    change f (n+1) + sumBelow (n+1) f = sumBelow (n+1) f + f (n+1)
    omega

theorem sumBelow_mul_right (n : Nat) (f : Nat → Nat) (c : Nat) :
    sumBelow n (fun i => f i*c) = sumBelow n f * c := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih => simp [sumBelow, ih, Nat.add_mul]

/-- A pointwise cross-product comparison is preserved by finite summation. -/
theorem sumBelow_cross (n : Nat) (a b : Nat → Nat) (A B : Nat)
    (h : ∀ i, i < n → a i * B ≤ b i * A) :
    sumBelow n a * B ≤ sumBelow n b * A := by
  rw [← sumBelow_mul_right, ← sumBelow_mul_right]
  exact sumBelow_mono h

/-- Adjacent cross-product inequalities telescope along positive denominator
weights. -/
theorem adjacent_cross_telescope (a b : Nat → Nat) (n : Nat)
    (hb : ∀ i, i < n → 0 < b i)
    (ha : ∀ i, i < n → a (i+1) * b i ≤ b (i+1) * a i) :
    a n * b 0 ≤ b n * a 0 := by
  induction n with
  | zero => simp [Nat.mul_comm]
  | succ n ih =>
    have hi := ih (fun i hi => hb i (by omega)) (fun i hi => ha i (by omega))
    have hs := ha n (by omega)
    have hp := hb n (by omega)
    have hmul1 := Nat.mul_le_mul_right (b 0) hs
    have hmul2 := Nat.mul_le_mul_left (b (n+1)) hi
    apply Nat.le_of_mul_le_mul_left (c := b n) (hc := hp)
    calc
      b n * (a (n+1) * b 0) ≤ b (n+1) * (a n * b 0) := by
        simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hmul1
      _ ≤ b n * (b (n+1) * a 0) := by
        simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hmul2


theorem sumBelow_bound (f : Nat → Nat) {n m : Nat} (h : n ≤ m) :
    sumBelow n f ≤ sumBelow m f := by
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst n
    exact Nat.le_refl _
  | succ m ih =>
    by_cases hn : n = m+1
    · subst n; exact Nat.le_refl _
    · have hnm : n ≤ m := by omega
      have ht := ih hnm
      simp only [sumBelow]
      omega

/-- S17 compares every shell with the leading shell by telescoping. -/
theorem overlap_shell_tail (m t s h p : Nat)
    (hm : 2*t ≤ m+1) (hs : s ≤ m) (hh : s ≤ 2*h) (hh' : h ≤ s)
    (hp : p ≤ t-h) :
    shell (m-s) (t-h-p) * shell m t ≤
      shell m (t-p) * shell (m-s) (t-h) := by
  let a := fun i => shell (m-s) (t-h-i)
  let b := fun i => shell m (t-i)
  have hb : ∀ i, i < p → 0 < b i := by
    intro i hi
    apply shell_pos_of_le
    omega
  have ha : ∀ i, i < p → a (i+1) * b i ≤ b (i+1) * a i := by
    intro i hi
    have hi' : i < t-h := by omega
    have he := overlap_adjacent_shells m t s h i hm hs hh hh' hi'
    have h1 : t-h-(i+1) = t-h-i-1 := by omega
    have h2 : t-(i+1) = t-i-1 := by omega
    change shell (m-s) (t-h-(i+1)) * shell m (t-i) ≤
      shell m (t-(i+1)) * shell (m-s) (t-h-i)
    rw [h1, h2]
    exact he
  have ht := adjacent_cross_telescope a b p hb ha
  simpa only [a, b, Nat.sub_zero] using ht

/-- The shell-to-ball comparison in the proof of S14. -/
theorem overlap_ball_shell (m t s h : Nat)
    (hm : 2*t ≤ m+1) (hs : s ≤ m) (hh : s ≤ 2*h) (hh' : h ≤ s)
    (ht : h ≤ t) :
    volume (m-s) (t-h) * shell m t ≤
      shell (m-s) (t-h) * volume m t := by
  let a := fun i => shell (m-s) (t-h-i)
  let b := fun i => shell m (t-i)
  have hc : sumBelow (t-h+1) a * shell m t ≤
      sumBelow (t-h+1) b * shell (m-s) (t-h) := by
    apply sumBelow_cross
    intro i hi
    exact overlap_shell_tail m t s h i hm hs hh hh' (by omega)
  have hsum : sumBelow (t-h+1) b ≤ volume m t := by
    unfold volume
    rw [← sumBelow_reverse t (shell m)]
    exact sumBelow_bound b (by omega)
  have hsumm := Nat.mul_le_mul_right (shell (m-s) (t-h)) hsum
  have heq : sumBelow (t-h+1) a = volume (m-s) (t-h) := by
    exact sumBelow_reverse (t-h) (shell (m-s))
  rw [heq] at hc
  have hresult := Nat.le_trans hc hsumm
  simpa only [Nat.mul_comm] using hresult

theorem sumBelow_cut (f : Nat → Nat) (n t : Nat) (ht : t ≤ n) :
    (sumBelow (n+1) fun k => if k ≤ t then f k else 0) = sumBelow (t+1) f := by
  induction n with
  | zero => simp [show t = 0 by omega, sumBelow]
  | succ n ih =>
    by_cases h : t ≤ n
    · rw [sumBelow, ite_eq_right (by omega), Nat.add_zero, ih h]
    · have eq : t = n+1 := by omega
      subst t
      apply Nat.le_antisymm <;> apply sumBelow_mono <;> intro k hk <;> simp [show k ≤ n+1 by omega]

def outsideVolume (N t h : Nat) := if h ≤ t then volume N (t-h) else 0

def localTerm (N s t c b : Nat) :=
  choose s c * 2^c * choose (s-c) b * outsideVolume N t (max (b+c) (s-b))

private theorem sum_congr_nat (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    sumBelow n f = sumBelow n g := by
  exact Nat.le_antisymm (sumBelow_mono fun i hi => Nat.le_of_eq (h i hi))
    (sumBelow_mono fun i hi => Nat.le_of_eq (h i hi).symm)

theorem intersection_types (m s t : Nat) (hm : s+t ≤ m) :
    intersection m s t =
      sumBelow (s+1) (fun c => sumBelow (s-c+1) fun b => localTerm (m-s) s t c b) := by
  rw [intersection, ite_eq_left (show s ≤ m by omega)]
  apply sum_congr_nat
  intro c _
  apply sum_congr_nat
  intro b _
  let h := max (b+c) (s-b)
  let D := choose s c * 2^c * choose (s-c) b
  change _ = D * outsideVolume (m-s) t h
  by_cases hh : h ≤ t
  · rw [outsideVolume, ite_eq_left hh, Nat.mul_comm D, volume, ← sumBelow_cut (shell (m-s)) (m-s) (t-h) (by omega),
      ← sumBelow_mul_right]
    apply sum_congr_nat
    intro k _
    have hiff : (b+c+k ≤ t ∧ s-b+k ≤ t) ↔ k ≤ t-h := by dsimp [h] at *; omega
    by_cases hk : k ≤ t-h <;>
      simp [hiff, hk, typeMultiplicity, shell, D, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  · rw [outsideVolume, ite_eq_right hh, Nat.mul_zero]
    apply sumBelow_zero
    intro k _
    exact ite_eq_right (by dsimp [h] at hh; omega)

private theorem outside_radius_ratio (m s h t : Nat) (hm : 2*(t+1) ≤ m+1)
    (hs : s ≤ m) (hh : s ≤ 2*h) (hh' : h ≤ s) :
    outsideVolume (m-s) t h * volume m (t+1) ≤ outsideVolume (m-s) (t+1) h * volume m t := by
  by_cases ht : h ≤ t
  · have hshell := overlap_ball_shell m (t+1) s h hm hs hh hh' (by omega)
    have eq : t+1-h = t-h+1 := by omega
    rw [eq] at hshell
    simp only [outsideVolume, ite_eq_left ht, ite_eq_left (show h ≤ t+1 by omega), eq]
    change (volume (m-s) (t-h) + shell (m-s) (t-h+1)) * shell m (t+1) ≤
      shell (m-s) (t-h+1) * (volume m t + shell m (t+1)) at hshell
    change volume (m-s) (t-h) * (volume m t + shell m (t+1)) ≤
      (volume (m-s) (t-h) + shell (m-s) (t-h+1)) * volume m t
    simp only [Nat.add_mul, Nat.mul_add] at hshell ⊢
    omega
  · simp [outsideVolume, ht]

/-- The normalized two-ball overlap increases with radius in the length range used in S30. -/
theorem intersection_radius_ratio (m s t : Nat) (hm : 2*(t+1) ≤ m+1) (hs : s+(t+1) ≤ m) :
    intersection m s t * volume m (t+1) ≤ intersection m s (t+1) * volume m t := by
  rw [intersection_types m s t (by omega), intersection_types m s (t+1) hs]
  apply sumBelow_cross
  intro c hc
  apply sumBelow_cross
  intro b hb
  simp only [localTerm, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  apply outside_radius_ratio <;> omega

/-- Adjoining a quaternary coordinate adds three copies of the preceding ball. -/
theorem volume_extend (n t : Nat) :
    volume (n+1) (t+1) = volume n (t+1) + 3*volume n t := by
  have sh (j : Nat) : shell (n+1) (j+1) = shell n (j+1) + 3*shell n j := by
    simp [shell, choose, Nat.pow_succ, Nat.mul_add]
    grind only
  induction t with
  | zero => simp [volume, sumBelow, shell, choose, Nat.mul_add, Nat.add_comm, Nat.add_left_comm]
  | succ t ih =>
    change volume (n+1) (t+1) + shell (n+1) (t+1+1) =
      (volume n (t+1) + shell n (t+1+1)) + 3*(volume n t + shell n (t+1))
    rw [sh (t+1), ih, Nat.mul_add]
    omega

private theorem outside_extend (N t h : Nat) :
    outsideVolume (N+1) (t+1) h = outsideVolume N (t+1) h + 3*outsideVolume N t h := by
  by_cases hh : h ≤ t
  · simp [outsideVolume, hh, show h ≤ t+1 by omega, show t+1-h = t-h+1 by omega, volume_extend]
  · by_cases he : h = t+1
    · subst h
      simp [outsideVolume, volume, sumBelow, shell, choose, hh]
    · simp [outsideVolume, hh, show ¬ h ≤ t+1 by omega]

theorem intersection_extend (m s t : Nat) (hs : s+(t+1) ≤ m) :
    intersection (m+1) s (t+1) = intersection m s (t+1) + 3*intersection m s t := by
  rw [intersection_types _ _ _ (by omega), intersection_types _ _ _ hs,
    intersection_types _ _ _ (by omega)]
  simp only [show m+1-s = m-s+1 by omega, localTerm, outside_extend, Nat.mul_add,
    Nat.mul_left_comm _ 3, sumBelow_add]
  simp only [Nat.mul_comm 3, sumBelow_mul_right]

end QhbQubitCertify

end
