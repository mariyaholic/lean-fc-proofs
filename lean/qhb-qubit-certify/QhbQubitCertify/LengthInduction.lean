module

public import QhbQubitCertify.LloydBounds
public import QhbQubitCertify.Monotonicity

@[expose] public section

namespace QhbQubitCertify

/-- Summing adjacent shell ratios bounds the relative growth of the ball. -/
theorem volume_radius_bound (n k : Nat) (hk : k < n) :
    volume n k * (3*(n-k)) ≤ volume n (k+1) * (k+1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have point (i : Nat) (hi : i < k+1) :
      shell (m+1) i * (3*(m+1-k)) ≤ shell (m+1) (i+1) * (k+1) := by
    calc
      _ ≤ shell (m+1) i * (3*(m+1-i)) := Nat.mul_le_mul_left _ (by omega)
      _ = shell (m+1) (i+1) * (i+1) := by
        rw [Nat.mul_comm _ (i+1), shell_adjacent m i (by omega), Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have bound := sumBelow_cross (k+1) _ _ _ _ point
  apply Nat.le_trans bound
  apply Nat.mul_le_mul_right
  unfold volume
  rw [sumBelow_shift_local (k+1) (shell (m+1))]
  omega

/-- At fixed separation, the Lloyd values obey the same length recursion as the volumes. -/
theorem lloyd_extend (n s k : Nat) (hs : s ≤ n) :
    lloyd (n+1) s (k+1) = lloyd n s (k+1) + 3 * lloyd n s k := by
  have inc (j : Nat) := congrFun (Fourier.kraw_extend n s hs).1 (j+1)
  induction k with
  | zero =>
    have h := inc 0
    simp only [lloyd, sumBelow, Int.zero_add, kraw_degree_zero, Fourier.step, Fourier.shift] at h ⊢
    simp only [Nat.zero_add] at h
    omega
  | succ k ih =>
    change lloyd (n+1) s (k+1) + _ = lloyd n s (k+1) + _ + 3*(lloyd n s k + _)
    rw [ih, inc (k+1)]
    simp only [Fourier.step, Fourier.shift]
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega

private theorem cross_trans (a b c d e f : Nat) (hd : 0 < d)
    (h₁ : a*d ≤ b*c) (h₂ : c*f ≤ d*e) : a*f ≤ b*e := by
  apply Nat.le_of_mul_le_mul_left (c := d) (hc := hd)
  calc
    _ = (a*d)*f := by ac_rfl
    _ ≤ (b*c)*f := Nat.mul_le_mul_right _ h₁
    _ = b*(c*f) := by ac_rfl
    _ ≤ b*(d*e) := Nat.mul_le_mul_left _ h₂
    _ = _ := by ac_rfl

/-- Extending the length preserves the overlap inequality throughout the
range where adjacent Krawtchouk values satisfy the growth estimate. -/
theorem overlap_extend (n s t : Nat) (ht : 0 < t) (hs : 0 < s)
    (hst : s ≤ 2*t) (hn : 6*t ≤ n+1)
    (bound : (volume n t : Int) * intersection n s t ≤ lloyd n s t ^ 2) :
    (volume (n+1) t : Int) * intersection (n+1) s t ≤ lloyd (n+1) s t ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let V := volume (m+1) (k+1)
  let U := volume (m+1) k
  let C := intersection (m+1) (i+1) (k+1)
  let B := intersection (m+1) (i+1) k
  let L := (lloyd (m+1) (i+1) (k+1)).toNat
  let M := (lloyd (m+1) (i+1) k).toNat
  have range : 32*(k+1)+20*i ≤ 12*m+4 := by omega
  have grow := kraw_growth m i (k+1) (by omega) (by omega) range k (by omega)
  have shift := lloyd_shift m i (k+1) (by omega)
  have prev := lloyd_shift m i k (by omega)
  have hL : (L : Int) = lloyd (m+1) (i+1) (k+1) := Int.toNat_of_nonneg (by omega)
  have hM : (M : Int) = lloyd (m+1) (i+1) k := Int.toNat_of_nonneg (by omega)
  have pos : 0 < L := by omega
  have pV : 0 < V := volume_pos _ _
  have ratio := kraw_upper_ratio m i (k+1) (by omega) (by omega) range k (by omega)
  have hratio : (k+1)*L ≤ (3*(m-k))*M := by
    apply Int.ofNat_le.mp
    simpa only [Int.natCast_mul, Int.natCast_add, Int.natCast_sub (show k ≤ m by omega),
      Int.cast_ofNat_Int, hL, hM, shift, prev] using ratio
  have vol := volume_radius_bound (m+1) k (by omega)
  have vol' : U*(3*(m-k)) ≤ V*(k+1) := Nat.le_trans (Nat.mul_le_mul_left U (by omega)) vol
  have hv := cross_trans U V (k+1) (3*(m-k)) M L (by omega) vol' hratio
  have hc := cross_trans B C U V M L pV (intersection_radius_ratio _ _ _ (by omega) (by omega)) hv
  have step := length_ratio_step C V L B U M 3 hc hv
  have base : C*V ≤ L*L := by
    apply Int.ofNat_le.mp
    simpa only [Int.natCast_mul, hL, Int.pow_succ, Int.pow_zero, Int.one_mul, V, C,
      Int.mul_comm] using bound
  have result : (C+3*B)*(V+3*U) ≤ (L+3*M)*(L+3*M) := by
    apply Nat.le_of_mul_le_mul_right (c := L*L) _ (Nat.mul_pos pos pos)
    exact Nat.le_trans step (by
      simpa only [Nat.mul_comm] using (Nat.mul_le_mul_right ((L+3*M)*(L+3*M)) base))
  rw [volume_extend, intersection_extend _ _ _ (by omega), lloyd_extend _ _ _ (by omega)]
  have cast := Int.ofNat_le.mpr result
  simpa only [Int.natCast_mul, Int.natCast_add, Int.cast_ofNat_Int, hL, hM,
    Int.pow_succ, Int.pow_zero, Int.one_mul, V, U, C, B, Int.mul_comm] using cast

/-- The overlap test at one length certifies the same separation at every
larger length, beginning at the Rains boundary. -/
theorem overlap_of_boundary (b n s t : Nat) (hb : 6*t ≤ b+1) (hn : b ≤ n)
    (ht : 0 < t) (hs : 0 < s) (hst : s ≤ 2*t)
    (base : (volume b t : Int) * intersection b s t ≤ lloyd b s t ^ 2) :
    (volume n t : Int) * intersection n s t ≤ lloyd n s t ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => exact base
  | succ k ih => exact overlap_extend (b+k) s t ht hs hst (by omega) ih

end QhbQubitCertify

end
