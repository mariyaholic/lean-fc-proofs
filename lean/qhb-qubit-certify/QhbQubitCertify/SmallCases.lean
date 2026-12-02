module

public import QhbQubitCertify.BallIntersection
public import QhbQubitCertify.LinearProgramming

@[expose] public section

namespace QhbQubitCertify

/-- Starting values in S8 at the shortest length for one corrected error. -/
theorem radius_one_start :
    (volume 5 1, intersection 5 1 1, lloyd 5 1 1) = (16, 4, 12) ∧
    (volume 5 1, intersection 5 2 1, lloyd 5 2 1) = (16, 2, 8) := by decide +kernel

/-- The two exceptional instances of S74–S77, including their thresholds. -/
theorem support_five_exceptions :
    (intersection 17 5 3, shellIntersection 16 5 3) = (80, 60) ∧
    (intersection 23 5 4, shellIntersection 22 5 4) = (4890, 3220) ∧
    4*33 < 3*49 ∧ 489*304 < 322*529 := by decide +kernel

def lpCoefficients (n t j : Nat) : Int := lloyd n j t ^ 2

/-- Integer tests for the Li–Xing polynomial on the entire weight range. -/
def lpTest (n t : Nat) : Bool :=
  (List.range (n+1)).all fun s =>
    if s ≤ 2*t then decide ((volume n t : Int) * lpValue n (lpCoefficients n t) s ≤
      (2^n : Int)^2 * lpCoefficients n t s)
    else decide (lpValue n (lpCoefficients n t) s ≤ 0)

open Lean.Grind Std in
theorem hamming_of_lpTest {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R] {n K d t : Nat}
    (E : WeightEnumerators R n K d) (hd : 2*t < d) (test : lpTest n t = true) :
    K * volume n t ≤ 2^n := by
  have points := List.all_eq_true.mp test
  have coeff (j : Nat) : 0 ≤ lpCoefficients n t j := Int.sq_nonneg _
  apply liXing_bound E (lpCoefficients n t)
  · simp only [lpCoefficients, lloyd_at_zero]
    exact Int.pow_pos (by have := volume_pos n t; omega)
  · exact fun i _ => coeff i
  · intro i hi _
    have h := points i (List.mem_range.mpr (by omega))
    by_cases h' : i ≤ 2*t
    · simpa [h'] using h
    · simp [h'] at h
      have hn := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg (volume n t)) h
      exact Int.le_trans hn (Int.mul_nonneg (Int.sq_nonneg _) (coeff i))
  · intro i hi hi'
    have h := points i (List.mem_range.mpr (by omega))
    simpa [show ¬ i ≤ 2*t by omega] using h

end QhbQubitCertify

end
