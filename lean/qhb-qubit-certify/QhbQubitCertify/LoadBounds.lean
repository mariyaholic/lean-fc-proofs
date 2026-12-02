module

public import QhbQubitCertify.Monotonicity

@[expose] public section

namespace QhbQubitCertify

/-- Adjacent-shell comparison at all indices below a prescribed radius.
The fraction bounding the downward ratio is a / (a + g). -/
theorem shell_ratio_below (N k a g i : Nat) (hk : k ≤ N) (hi : i < k)
    (ratio : (a+g)*k ≤ a*(3*(N-k+1))) :
    (a+g)*shell N i ≤ a*shell N (i+1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  have h := shell_adjacent m i (by omega)
  have h₁ : (a+g)*(i+1) ≤ a*(3*(m+1-i)) := by
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega))
      (Nat.le_trans ratio (Nat.mul_le_mul_left _ (by omega)))
  apply Nat.le_of_mul_le_mul_left (c := i+1) (hc := by omega)
  calc
    _ = ((a+g)*(i+1))*shell (m+1) i := by ac_rfl
    _ ≤ (a*(3*(m+1-i)))*shell (m+1) i := Nat.mul_le_mul_right _ h₁
    _ = a*((i+1)*shell (m+1) (i+1)) := by rw [h]; ac_rfl
    _ = _ := by ac_rfl

private theorem sum_below_ratio (f : Nat → Nat) (a g k : Nat)
    (ratio : ∀ i, i < k → (a+g)*f i ≤ a*f (i+1)) :
    g * sumBelow k f ≤ a*f k := by
  induction k with
  | zero => simp [sumBelow]
  | succ k ih =>
    have h := ih fun i hi => ratio i (by omega)
    have h' := ratio k (by omega)
    simp only [sumBelow, Nat.mul_add, Nat.add_mul] at h' ⊢
    omega

/-- S12 with j = 0, obtained by summing the adjacent-shell bounds. -/
theorem extended_ball_le_shell (N k a g : Nat)
    (ratio : ∀ i, i < k → (a+g)*shell N i ≤ a*shell N (i+1)) :
    g * volume (N+1) k ≤ (g+4*a)*shell N k := by
  have h := sum_below_ratio _ a g k ratio
  cases k with
  | zero => simp [volume, sumBelow, shell, choose]
  | succ k =>
    rw [volume_extend]
    change g * ((sumBelow (k+1) (shell N) + shell N (k+1)) +
      3*sumBelow (k+1) (shell N)) ≤ _
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm g 3, Nat.mul_assoc]
    omega

/-- Finite sums of the outside balls in S41 and S43. The first estimate
counts the central term once and the second counts it twice. -/
theorem imbalance_volume_bounds (N k a g : Nat) (hk : k ≤ N)
    (ratio : (a+g)*k ≤ a*(3*(N-k+1))) :
    g^2 * (volume (N+1) k + 2*sumBelow k (volume (N+1))) ≤
      (g+4*a)*(g+2*a)*shell N k ∧
    g^2 * (2*sumBelow (k+1) (volume (N+1))) ≤
      2*(g+4*a)*(g+a)*shell N k := by
  have adj (i : Nat) := shell_ratio_below N k a g i hk
  have ext (i : Nat) (hi : i ≤ k) := extended_ball_le_shell N i a g
    (fun j hj => adj j (by omega) ratio)
  have lower := sumBelow_cross k (volume (N+1)) (shell N) (g+4*a) g
    (fun i hi => by simpa only [Nat.mul_comm] using ext i (by omega))
  have tail := sum_below_ratio (shell N) a g k (fun i hi => adj i hi ratio)
  have tail' : g^2 * sumBelow k (volume (N+1)) ≤ (g+4*a)*a*shell N k := by
    calc
      _ = g * (sumBelow k (volume (N+1))*g) := by rw [Nat.pow_two]; ac_rfl
      _ ≤ g * (sumBelow k (shell N)*(g+4*a)) := Nat.mul_le_mul_left _ lower
      _ = (g+4*a) * (g*sumBelow k (shell N)) := by ac_rfl
      _ ≤ (g+4*a)*(a*shell N k) := Nat.mul_le_mul_left _ tail
      _ = _ := by ac_rfl
  have top := Nat.mul_le_mul_left g (ext k (by omega))
  rw [← Nat.mul_assoc, ← Nat.pow_two] at top
  change _ ∧ g^2 * (2*(sumBelow k (volume (N+1)) + volume (N+1) k)) ≤ _
  grind only

end QhbQubitCertify

end
