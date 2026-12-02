module

public import QhbQubitCertify.Classification
public import QhbQubitCertify.LoadBounds

@[expose] public section

namespace QhbQubitCertify

private theorem sum_eq_on (n : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < n → f i = g i) : sumBelow n f = sumBelow n g :=
  Nat.le_antisymm (sumBelow_mono fun i hi => Nat.le_of_eq (h i hi))
    (sumBelow_mono fun i hi => Nat.le_of_eq (h i hi).symm)

private theorem split_sum (a b : Nat) (f : Nat → Nat) :
    sumBelow (a+b) f = sumBelow a f + sumBelow b (fun i => f (a+i)) := by
  induction b with
  | zero => simp [sumBelow]
  | succ b ih =>
    change sumBelow (a+b) f + f (a+b) = _
    rw [ih, sumBelow, Nat.add_assoc]

private theorem choose_left (m i : Nat) (hi : 2*(i+1) ≤ m+1) :
    choose m i ≤ choose m (i+1) := by
  cases m with
  | zero => omega
  | succ m =>
    have h := choose_adjacent m i (by omega)
    apply Nat.le_of_mul_le_mul_left (c := i+1) (hc := by omega)
    rw [h]
    exact Nat.mul_le_mul_right _ (by omega)

private theorem choose_right (m i : Nat) (hi : m ≤ 2*i+1) (him : i < m) :
    choose m (i+1) ≤ choose m i := by
  cases m with
  | zero => omega
  | succ m =>
    have h := choose_adjacent m i (by omega)
    apply Nat.le_of_mul_le_mul_left (c := i+1) (hc := by omega)
    rw [h]
    exact Nat.mul_le_mul_right _ (by omega)

theorem choose_le_middle (m i : Nat) (hi : i ≤ m) : choose m i ≤ choose m (m/2) := by
  by_cases h : i ≤ m/2
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    have left (k : Nat) (hk : i+k ≤ m/2) : choose m i ≤ choose m (i+k) := by
      induction k with
      | zero => exact Nat.le_refl _
      | succ k ih => exact Nat.le_trans (ih (by omega)) (choose_left m (i+k) (by omega))
    exact hd ▸ left d (by omega)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show m/2 ≤ i by omega)
    clear h
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => exact Nat.le_trans (choose_right m (m/2+d) (by omega) (by omega))
                      (ih (by omega))

private def leftBall (f : Nat → Nat) (p k b : Nat) : Nat :=
  if p ≤ k+b then f (k+b-p) else 0

private theorem left_tail (f : Nat → Nat) (p k : Nat) :
    sumBelow p (leftBall f p k) ≤ sumBelow k f := by
  induction p generalizing k with
  | zero => simp [sumBelow]
  | succ p ih =>
    cases k with
    | zero =>
      apply Nat.le_of_eq
      apply sumBelow_zero
      intro i hi
      exact ite_eq_right (by omega)
    | succ k =>
      have eq : leftBall f (p+1) (k+1) = leftBall f p k := by
        funext i
        simp only [leftBall, Nat.succ_add, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
      simp only [sumBelow, eq]
      have hh : leftBall f p k p = f k := by simp [leftBall]
      rw [hh]
      exact Nat.add_le_add_right (ih k) _

/-- After bounding binomial coefficients by the central coefficient, the two
halves of an imbalance row are reflected copies, with one or two central terms. -/
private theorem row_volumes (p e k : Nat) (he : e ≤ 1) (f : Nat → Nat) :
    (sumBelow (2*p+e+1) fun b =>
      if max b (2*p+e-b) ≤ p+e+k then f (p+e+k-max b (2*p+e-b)) else 0) ≤
      (e+1)*f k + 2*sumBelow k f := by
  let v (b : Nat) := if max b (2*p+e-b) ≤ p+e+k
    then f (p+e+k-max b (2*p+e-b)) else 0
  change sumBelow (2*p+e+1) v ≤ _
  rw [show 2*p+e+1 = p+(e+1)+p by omega, split_sum, split_sum]
  have hleft : sumBelow p v ≤ sumBelow k f := by
    rw [sum_eq_on p v (leftBall f p k) (by
      intro b hb
      simp only [v, leftBall, Nat.max_eq_right (show b ≤ 2*p+e-b by omega)]
      split <;> split <;> first | rfl | congr 1 <;> omega | omega)]
    apply left_tail
  have center : sumBelow (e+1) (fun i => v (p+i)) = (e+1)*f k := by
    have point (i : Nat) (hi : i ≤ e) : v (p+i) = f k := by
      have mx : max (p+i) (2*p+e-(p+i)) = p+e := by omega
      simp [v, mx]
    rcases (show e=0 ∨ e=1 by omega) with rfl | rfl <;>
      simp only [sumBelow, point 0 (by omega), Nat.zero_add,
        Nat.reduceAdd, Nat.succ_mul, Nat.zero_mul] <;>
      first | rfl | rw [point 1 (by omega)]
  have hright : sumBelow p (fun i => v (p+(e+1)+i)) = sumBelow p v := by
    cases p with
    | zero => rfl
    | succ p =>
      rw [← sumBelow_reverse p v]
      apply sum_eq_on
      intro i hi
      simp only [v, Nat.max_eq_left (show 2*(p+1)+e-(p+1+(e+1)+i) ≤ p+1+(e+1)+i by omega),
        Nat.max_eq_right (show p-i ≤ 2*(p+1)+e-(p-i) by omega)]
      rw [show 2*(p+1)+e-(p-i) = p+1+(e+1)+i by omega]
  rw [center, hright]
  omega

/-- Denominator-cleared bounds for a complete row of S41 or S43. The parity
bit selects the number of central terms. -/
theorem overlap_row_load (n s t c N p e k a g : Nat)
    (hspace : s+t ≤ n) (hN : n-s = N+1) (hs : s = c+2*p+e)
    (ht : t = c+p+e+k) (he : e ≤ 1) (hk : k ≤ N)
    (ratio : (a+g)*k ≤ a*(3*(N-k+1))) :
    g^2 * overlapTypeRow n s t c ≤
      (if e = 0 then (g+4*a)*(g+2*a) else 2*(g+4*a)*(g+a)) *
      (choose s c * 2^c * choose (s-c) p * shell N k) := by
  let D := choose s c * 2^c * choose (s-c) p
  let v (b : Nat) := if max b (2*p+e-b) ≤ p+e+k
    then volume (N+1) (p+e+k-max b (2*p+e-b)) else 0
  have size : s-c = 2*p+e := by omega
  have hr : overlapTypeRow n s t c ≤ D * sumBelow (2*p+e+1) v := by
    rw [overlapTypeRow_volume _ _ _ _ hspace, hN, size, ← sumBelow_mul]
    apply sumBelow_mono
    intro b hb
    have center := choose_le_middle (s-c) b (by omega)
    rw [show (s-c)/2=p by omega] at center
    have weight := Nat.mul_le_mul_left (choose s c * 2^c) center
    have mx : max (b+c) (s-b) = c+max b (2*p+e-b) := by omega
    unfold overlapLocalVolume
    rw [mx]
    by_cases h : max b (2*p+e-b) ≤ p+e+k
    · rw [ite_eq_left (by omega)]
      simp only [v, h, ite_true]
      rw [show t-(c+max b (2*p+e-b)) = p+e+k-max b (2*p+e-b) by omega]
      exact Nat.mul_le_mul_right _ weight
    · simp [v, h, show ¬c+max b (2*p+e-b) ≤ t by omega]
  have ht' := row_volumes p e k he (volume (N+1))
  have bound := Nat.le_trans hr (Nat.mul_le_mul_left D ht')
  have bs := imbalance_volume_bounds N k a g hk ratio
  have summed : g^2 * ((e+1)*volume (N+1) k + 2*sumBelow k (volume (N+1))) ≤
      (if e = 0 then (g+4*a)*(g+2*a) else 2*(g+4*a)*(g+a))*shell N k := by
    rcases (show e=0 ∨ e=1 by omega) with rfl | rfl
    · simpa using bs.1
    · simpa only [sumBelow, Nat.mul_add, Nat.add_comm, Nat.reduceAdd, Nat.reduceEqDiff,
        ite_false] using bs.2
  calc
    _ ≤ g^2 * (D * ((e+1)*volume (N+1) k + 2*sumBelow k (volume (N+1)))) :=
      Nat.mul_le_mul_left _ bound
    _ = D*(g^2 * _) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left D summed
    _ = _ := by dsimp [D]; ac_rfl

end QhbQubitCertify

end
