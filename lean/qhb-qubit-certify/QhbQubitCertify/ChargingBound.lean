module

public import QhbQubitCertify.Charging
public import QhbQubitCertify.LloydBounds

@[expose] public section

namespace QhbQubitCertify

/-- Sum of node and ordinary-edge loads, with an extra edge incident only
on the first node. All coefficients are scaled by a common positive factor;
`H` includes the factor two used for edge loads. -/
theorem chain_charge_one_sided (n A B H T : Nat) (D N E : Nat → Nat) (X : Nat)
    (hn : ∀ i, i < n+1 → N i ≤ A * D i)
    (he : ∀ i, i < n → 2 * E i ≤ B * (D i + D (i+1)))
    (hx : 2 * X ≤ H * D 0)
    (hfirst : 2*A + B + H ≤ 2*T)
    (hother : 2*A + 2*B ≤ 2*T) :
    2 * (sumBelow (n+1) N + sumBelow n E + X) ≤
      2*T * sumBelow (n+1) D := by
  have hnodes : sumBelow (n+1) N ≤ A * sumBelow (n+1) D := by
    rw [← sumBelow_mul]
    exact sumBelow_mono hn
  have hedges := chain_edge_sum n B D E he
  have hleft : sumBelow n D ≤ D 0 + sumBelow n (fun i => D (i+1)) := by
    rw [← sumBelow_shift]
    simp [sumBelow]
  have hb := Nat.mul_le_mul_left B (Nat.add_le_add_right hleft (sumBelow n (fun i => D (i+1))))
  have hfirst' := Nat.mul_le_mul_right (D 0) hfirst
  have hother' := Nat.mul_le_mul_right (sumBelow n (fun i => D (i+1))) hother
  rw [sumBelow_shift n D] at hnodes ⊢
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at *
  omega

/-- The arithmetic-geometric mean inequality for two natural weights. -/
theorem four_mul_le_add_sq (a b : Nat) : 4*a*b ≤ (a+b)^2 := by
  have h (x d : Nat) : 4*x*(x+d) ≤ (x+(x+d))^2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul]
    simp only [Nat.mul_left_comm, Nat.mul_comm]
    simp only [← Nat.mul_assoc]
    omega
  rcases Nat.le_total a b with hab | hba
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact h a d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc] using h b d

/-- A squared edge estimate yields the linear charge after AM–GM. -/
theorem ordinary_edge_charge_of_square (Q B edge left right : Nat)
    (h : Q^2 * edge^2 ≤ B^2 * (left * right)) :
    2*(Q*edge) ≤ B*(left+right) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  have hm := Nat.mul_le_mul_left 4 h
  have ha := Nat.mul_le_mul_left (B^2) (four_mul_le_add_sq left right)
  calc
    (2 * (Q * edge))^2 = 4 * (Q^2 * edge^2) := by simp [Nat.mul_pow]
    _ ≤ 4 * (B^2 * (left * right)) := hm
    _ = B^2 * (4*left*right) := by ac_rfl
    _ ≤ B^2 * (left+right)^2 := ha
    _ = (B*(left+right))^2 := by simp [Nat.mul_pow]

/-- Denominator-cleared charging bound. `N` and `E` are the complete node
and ordinary-edge contributions, and `X` is the one-sided contribution. -/
theorem chain_charge_scaled (n A B H T Q : Nat) (D N E : Nat → Nat) (X : Nat)
    (hn : ∀ i, i < n+1 → Q * N i ≤ A * D i)
    (he : ∀ i, i < n → 2 * (Q * E i) ≤ B * (D i + D (i+1)))
    (hx : 2 * (Q * X) ≤ H * D 0)
    (hfirst : 2*A + B + H ≤ 2*T)
    (hother : 2*A + 2*B ≤ 2*T) :
    Q * (sumBelow (n+1) N + sumBelow n E + X) ≤
      T * sumBelow (n+1) D := by
  have h := chain_charge_one_sided n A B H T D (fun i => Q*N i)
    (fun i => Q*E i) (Q*X) hn he hx hfirst hother
  simp only [sumBelow_mul, ← Nat.mul_add, Nat.mul_assoc] at h
  omega

/-- The charging step for the intersection inequality at length `6*t-1`.
The two equalities are the node-edge classification, and the remaining
hypotheses are its denominator-cleared local load estimates. -/
theorem overlap_bound_of_charging (t s n A B H : Nat)
    (D N E : Nat → Nat) (X : Nat)
    (hc : intersection (6*t-1) s t = sumBelow (n+1) N + sumBelow n E + X)
    (hi : shellIntersection (6*t-2) s t = sumBelow (n+1) D)
    (hn : ∀ i, i < n+1 → 8*t*(16*t-5*s-1) * N i ≤ A * D i)
    (he : ∀ i, i < n → 2 * (8*t*(16*t-5*s-1) * E i) ≤ B * (D i + D (i+1)))
    (hx : 2 * (8*t*(16*t-5*s-1) * X) ≤ H * D 0)
    (hfirst : 2*A + B + H ≤ 2*(18*t-5*s-1)^2)
    (hother : 2*A + 2*B ≤ 2*(18*t-5*s-1)^2) :
    8*t*(16*t-5*s-1) * intersection (6*t-1) s t ≤
      (18*t-5*s-1)^2 * shellIntersection (6*t-2) s t := by
  rw [hc, hi]
  exact chain_charge_scaled n A B H _ _ D N E X hn he hx hfirst hother

/-- In the S35 range, the preceding Krawtchouk coefficient is at most
one quarter of the dimension-shifted value. -/
theorem dimension_shift_ratio (n s t : Nat) (hs : s ≤ n)
    (ht : t+1 ≤ n) (bound : 32*(t+1)+20*s ≤ 12*n+4) :
    0 < krawtchouk (n+1) (s+1) (t+1) ∧
      4*krawtchouk n s t ≤ krawtchouk (n+1) (s+1) (t+1) := by
  have hg := kraw_growth n s (t+1) hs ht bound t (by omega)
  have he := congrFun (Fourier.kraw_extend n s hs).2 (t+1)
  simp only [Fourier.step, Fourier.shift] at he
  constructor <;> omega

/-- The derivative identity S34 follows from the degree recurrence and
both dimension-shift recurrences. -/
theorem kraw_derivative_shift (n s j : Nat) (hs : s ≤ n) :
    ((j : Int)+2)*krawtchouk (n+2) (s+1) (j+2) +
      4*((s : Int)+1)*krawtchouk n s j =
        (3*((n : Int)+2)-4*((s : Int)+1))*krawtchouk (n+1) (s+1) (j+1) := by
  have hr := kraw_degree_recurrence n s (j+1) hs
  have h₁ := congrFun (Fourier.kraw_extend n s hs).2 (j+2)
  have h₂ := congrFun (Fourier.kraw_extend n s hs).2 (j+1)
  have h₃ := congrFun (Fourier.kraw_extend (n+1) (s+1) (by omega)).1 (j+2)
  simp only [Fourier.step, Fourier.shift, Int.natCast_add, Int.cast_ofNat_Int] at hr h₁ h₂ h₃
  grind only

/-- The positive, denominator-cleared form of the decrement bound S36. -/
theorem kraw_derivative_bound (n s j : Nat) (hs : s ≤ n)
    (hj : j+1 ≤ n) (bound : 32*(j+1)+20*s ≤ 12*n+4)
    (hcoeff : 5*((s : Int)+1) < 3*((n : Int)+2)) :
    0 < krawtchouk (n+1) (s+1) (j+1) ∧
    0 < krawtchouk (n+2) (s+1) (j+2) ∧
    (3*((n : Int)+2)-5*((s : Int)+1))*krawtchouk (n+1) (s+1) (j+1) ≤
      ((j : Int)+2)*krawtchouk (n+2) (s+1) (j+2) := by
  have ⟨hm, hq⟩ := dimension_shift_ratio n s j hs hj bound
  have hd := kraw_derivative_shift n s j hs
  have hp := Int.mul_le_mul_of_nonneg_left hq (show 0 ≤ (s : Int)+1 by omega)
  have hb : (3*((n : Int)+2)-5*((s : Int)+1))*krawtchouk (n+1) (s+1) (j+1) ≤
      ((j : Int)+2)*krawtchouk (n+2) (s+1) (j+2) := by
    grind only
  have hpos := Int.mul_pos (show 0 < 3*((n : Int)+2)-5*((s : Int)+1) by omega) hm
  have hpos' : 0 < ((j : Int)+2)*krawtchouk (n+2) (s+1) (j+2) := by omega
  have hl : 0 < krawtchouk (n+2) (s+1) (j+2) :=
    Int.pos_of_mul_pos_right hpos' (by omega)
  exact ⟨hm, hl, hb⟩

/-- At the shortest length, the Lloyd decrement satisfies S36 with all
denominators cleared. -/
theorem boundary_lloyd_decrement (t s : Nat) (ht : 2 ≤ t)
    (hs : 2 ≤ s) (hupper : s+1 ≤ 2*t) :
    0 < lloyd (6*t-2) s (t-1) ∧ 0 < lloyd (6*t-1) s t ∧
    ((18*t-5*s-1 : Nat) : Int) * lloyd (6*t-2) s (t-1) ≤
      (t : Int) * lloyd (6*t-1) s t := by
  have hc : 5*((s-2 : Nat) : Int)+5 < 3*((6*t-4 : Nat) : Int)+6 := by
    simp only [Int.natCast_sub (show 2 ≤ s by omega),
      Int.natCast_sub (show 4 ≤ 6*t by omega), Int.natCast_mul, Int.cast_ofNat_Int]
    omega
  have hd := kraw_derivative_bound (6*t-4) (s-2) (t-2) (by omega) (by omega) (by omega) (by omega)
  have hn₁ : 6*t-4+1 = 6*t-3 := by omega
  have hn₂ : 6*t-4+2 = 6*t-2 := by omega
  have hs₁ : s-2+1 = s-1 := by omega
  have ht₁ : t-2+1 = t-1 := by omega
  have ht₂ : t-2+2 = t := by omega
  rw [hn₁, hn₂, hs₁, ht₁, ht₂] at hd
  have hm := lloyd_shift (6*t-3) (s-1) (t-1) (by omega)
  have hl := lloyd_shift (6*t-2) (s-1) t (by omega)
  have hn₃ : 6*t-3+1 = 6*t-2 := by omega
  have hn₄ : 6*t-2+1 = 6*t-1 := by omega
  have hs₂ : s-1+1 = s := by omega
  rw [hn₃, hs₂] at hm
  rw [hn₄, hs₂] at hl
  simp only [← hm, ← hl] at hd
  simp only [Int.natCast_sub (show 4 ≤ 6*t by omega),
    Int.natCast_sub (show 2 ≤ s by omega), Int.natCast_sub (show 2 ≤ t by omega),
    Int.natCast_mul, Int.cast_ofNat_Int] at hd
  have hnum : ((18*t-5*s-1 : Nat) : Int) = 18*(t : Int)-5*(s : Int)-1 := by
    simp only [Int.natCast_sub (show 1 ≤ 18*t-5*s by omega),
      Int.natCast_sub (show 5*s ≤ 18*t by omega), Int.natCast_mul, Int.cast_ofNat_Int]
  rw [hnum]
  have hcoeff : 3*(6*(t : Int)-4+2)-5*((s : Int)-2+1) = 18*t-5*s-1 := by omega
  have htcoeff : (t : Int)-2+2 = t := by omega
  rw [hcoeff, htcoeff] at hd
  exact hd

/-- The charging target and the spectral decrement bound imply the local
ratio comparison, with every denominator cleared. -/
theorem decrement_from_charging (C I L M P t : Int)
    (hc : 0 ≤ C) (hL : 0 < L) (ht : 0 < t)
    (hP : 4*t ≤ P) (hpm : P*M ≤ t*L)
    (hcharge : 8*t*(P-2*t)*C ≤ P^2*I) :
    C*(8*L*M-16*M^2) ≤ I*L^2 := by
  have hPpos : 0 < P := by omega
  have h₁ := Int.mul_le_mul_of_nonneg_right hP (show 0 ≤ L by omega)
  have h₂ := Int.mul_nonneg (show 0 ≤ t*L-P*M by omega)
    (show 0 ≤ P*L-2*t*L-2*P*M by grind only)
  have hpoly : P^2*(8*L*M-16*M^2) ≤ (8*t*(P-2*t))*L^2 := by
    grind only
  have hl := Int.mul_le_mul_of_nonneg_right hcharge (Int.sq_nonneg L)
  have hp := Int.mul_le_mul_of_nonneg_left hpoly hc
  apply Int.le_of_mul_le_mul_left (a := P^2) ?_ (Int.pow_pos hPpos)
  calc
    P^2 * (C*(8*L*M-16*M^2)) = C*(P^2*(8*L*M-16*M^2)) := by ac_rfl
    _ ≤ C*((8*t*(P-2*t))*L^2) := hp
    _ = (8*t*(P-2*t)*C)*L^2 := by ac_rfl
    _ ≤ (P^2*I)*L^2 := hl
    _ = P^2*(I*L^2) := by ac_rfl

end QhbQubitCertify

end
