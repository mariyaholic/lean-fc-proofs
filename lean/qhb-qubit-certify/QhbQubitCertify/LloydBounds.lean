module

public import QhbQubitCertify.Radial
public import Std

@[expose] public section

namespace QhbQubitCertify
theorem recurrence_step (j a b p r q : Int) (hj : 0 < j) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hq : 5*q ≤ r) (ha : 25*j+b ≤ 5*a)
    (hrec : j*p+b*q=a*r) : 5*r ≤ p := by
  have h1 := Int.mul_nonneg hb (show 0 ≤ r-5*q by omega)
  have h2 := Int.mul_nonneg (show 0 ≤ 5*a-25*j-b by omega) hr
  have h3 : 0 ≤ 5*j*p-25*j*r := by
    simp only [Int.mul_sub, Int.sub_mul] at h1 h2 ⊢
    simp only [Int.mul_left_comm, Int.mul_comm] at h1 h2 hrec ⊢
    simp only [← Int.mul_assoc] at h1 h2 hrec ⊢
    omega
  by_cases h : 5*r ≤ p
  · exact h
  · have hneg : p-5*r < 0 := by omega
    have hmul := Int.mul_neg_of_pos_of_neg (show 0 < 5*j by omega) hneg
    have h3' : 0 ≤ (5*j)*(p-5*r) := by
      calc
        0 ≤ 5*j*p-25*j*r := h3
        _ = (5*j)*(p-5*r) := by simp only [Int.mul_sub]; ac_rfl
    omega

private theorem lloyd_choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [choose, ih, Nat.add_comm]

theorem kraw_degree_zero (n s : Nat) : krawtchouk n s 0 = 1 := by
  simp [krawtchouk, sumBelow, choose]

theorem kraw_degree_one (n s : Nat) :
    krawtchouk n s 1 = 3*(Int.ofNat (n-s))-Int.ofNat s := by
  simp [krawtchouk, sumBelow, choose, lloyd_choose_one, Int.sub_eq_add_neg]

/-- The coefficient comparison used in the induction in S35. -/
theorem recurrence_coefficient_bound (t y j : Int)
    (_ht : 2 ≤ t) (hy : 0 ≤ y ∧ y ≤ 2*t-3) (hj : 1 ≤ j ∧ j ≤ t-1) :
    25*j + 3*((6*t-4)-j+2) ≤ 5*(3*(6*t-4)-2*j+2-4*y) := by
  omega

/-- Growth and positivity for any sequence satisfying the degree recurrence and
its coefficient bound. The recurrence remains an explicit hypothesis. -/
theorem degree_sequence_growth (p a b : Nat → Int) (n : Nat)
    (hzero : 0 < p 0) (hone : 5*p 0 ≤ p 1)
    (hrec : ∀ j, j+1 < n →
      0 ≤ b j ∧ 25*(Int.ofNat (j+2))+b j ≤ 5*a j ∧
      (Int.ofNat (j+2))*p (j+2)+b j*p j = a j*p (j+1)) :
    ∀ j, j < n → 0 < p j ∧ 5*p j ≤ p (j+1) := by
  intro j
  induction j with
  | zero => intro _; exact ⟨hzero, hone⟩
  | succ j ih =>
    intro hj
    have ⟨hp, hprev⟩ := ih (by omega)
    have hpos : 0 < p (j+1) := by omega
    have ⟨hb, ha, hrec'⟩ := hrec j (by omega)
    have hk : 0 < Int.ofNat (j+2) := Int.natCast_pos.mpr (by omega)
    have hnext := recurrence_step (Int.ofNat (j+2)) (a j) (b j)
      (p (j+2)) (p (j+1)) (p j) hk hb (by omega) hprev ha hrec'
    exact ⟨hpos, hnext⟩

private def DegreeRec (n a : Int) (p : Nat → Int) : Prop :=
  ∀ j : Nat, ((j : Int)+1)*p (j+1) + 3*(n-j+1)*Fourier.shift p j = (a-2*j)*p j

private theorem degreeRec_step (n a b : Int) (p : Nat → Int) (hb : b = 3 ∨ b = -1)
    (h : DegreeRec n a p) : DegreeRec (n+1) (a+b) (Fourier.step b p) := by
  intro j
  cases j with
  | zero =>
    have h0 := h 0
    simp [Fourier.step, Fourier.shift] at h0 ⊢
    grind only
  | succ j =>
    have hj := h j
    have hj' := h (j+1)
    simp only [Fourier.step, Fourier.shift, Int.natCast_add, Int.cast_ofNat_Int] at hj hj' ⊢
    rcases hb with rfl | rfl <;> grind only

/-- Coefficient recurrence for the quaternary Krawtchouk generating polynomial. -/
theorem kraw_degree_recurrence (n s j : Nat) (hs : s ≤ n) :
    ((j : Int)+1)*krawtchouk n s (j+1) +
        3*((n : Int)-j+1)*Fourier.shift (krawtchouk n s) j =
      (3*(n : Int)-4*s-2*j)*krawtchouk n s j := by
  suffices h : DegreeRec n (3*(n : Int)-4*s) (krawtchouk n s) from h j
  clear j
  induction n generalizing s with
  | zero =>
    have := Nat.eq_zero_of_le_zero hs
    subst s
    intro j
    have hz (i : Nat) : krawtchouk 0 0 (i+1) = 0 := by simp [krawtchouk_at_zero, shell, choose]
    cases j with
    | zero => simp [hz, Fourier.shift]
    | succ j =>
      cases j <;> simp [hz, Fourier.shift]
  | succ n ih =>
    by_cases h : s ≤ n
    · rw [(Fourier.kraw_extend n s h).1]
      have step := degreeRec_step _ _ 3 _ (Or.inl rfl) (ih s h)
      rw [show 3*(↑(n+1) : Int)-4*s = 3*(n : Int)-4*s+3 by omega]
      exact step
    · have eq : s = n+1 := by omega
      subst s
      rw [(Fourier.kraw_extend n n (Nat.le_refl _)).2]
      have step := degreeRec_step _ _ (-1) _ (Or.inr rfl) (ih n (Nat.le_refl _))
      rw [show 3*(↑(n+1) : Int)-4*↑(n+1) = 3*(n : Int)-4*n+(-1) by omega]
      exact step

/-- Integer growth of adjacent Krawtchouk values in the range of S35. -/
theorem kraw_growth (n s t : Nat) (hs : s ≤ n) (ht : t ≤ n)
    (bound : 32*t + 20*s ≤ 12*n + 4) (j : Nat) (hj : j < t) :
    0 < krawtchouk n s j ∧ 5*krawtchouk n s j ≤ krawtchouk n s (j+1) := by
  apply degree_sequence_growth (krawtchouk n s)
    (fun i => 3*(n : Int)-4*s-2*(i+1)) (fun i => 3*((n : Int)-i)) t
  · simp [kraw_degree_zero]
  · simp [kraw_degree_zero, kraw_degree_one, Int.ofNat_eq_natCast, Int.ofNat_sub hs]
    omega
  · intro i hi
    have hrec := kraw_degree_recurrence n s (i+1) hs
    simp only [Fourier.shift, Int.natCast_add, Int.cast_ofNat_Int] at hrec
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.cast_ofNat_Int]
    refine ⟨by omega, by omega, ?_⟩
    simpa only [Int.natCast_add, Int.cast_ofNat_Int, show (n : Int)-(i+1)+1 = n-i by omega,
      show (i : Int)+1+1 = i+2 by omega] using hrec
  · exact hj

/-- Summing the difference of two adjacent coefficients gives the Lloyd shift S19. -/
theorem lloyd_shift (n s t : Nat) (hs : s ≤ n) :
    lloyd (n+1) (s+1) t = krawtchouk n s t := by
  unfold lloyd
  rw [(Fourier.kraw_extend n s hs).2]
  induction t with
  | zero => simp [sumBelow, Fourier.step, Fourier.shift]
  | succ t ih =>
    rw [sumBelow, ih]
    simp [Fourier.step, Fourier.shift]
    omega

/-- Compare adjacent degrees with their ratio at separation zero. -/
theorem kraw_upper_ratio (n s t : Nat) (hs : s ≤ n) (ht : t ≤ n)
    (bound : 32*t + 20*s ≤ 12*n+4) (j : Nat) (hj : j < t) :
    ((j : Int)+1)*krawtchouk n s (j+1) ≤ 3*((n : Int)-j)*krawtchouk n s j := by
  induction j with
  | zero =>
    simp [kraw_degree_one, kraw_degree_zero, Int.ofNat_eq_natCast, Int.ofNat_sub hs]
    omega
  | succ j ih =>
    have prev := ih (by omega)
    have pos := (kraw_growth n s t hs ht bound (j+1) hj).1
    have hrec := kraw_degree_recurrence n s (j+1) hs
    simp only [Fourier.shift, Int.natCast_add, Int.cast_ofNat_Int] at hrec ⊢
    have nonneg := Int.mul_nonneg (show 0 ≤ (s : Int) by omega) (Int.le_of_lt pos)
    have shift : (n : Int) - (j+1) + 1 = n-j := by omega
    rw [shift] at hrec
    grind only

end QhbQubitCertify

end
