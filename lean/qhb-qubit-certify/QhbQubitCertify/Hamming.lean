module

public import QhbQubitCertify.Basic
public import QhbQubitCertify.BallIntersection
public import QhbQubitCertify.Certificates
public import QhbQubitCertify.Charging
public import QhbQubitCertify.CoordinateTypes
public import QhbQubitCertify.Fourier
public import QhbQubitCertify.LinearProgramming
public import QhbQubitCertify.LloydBounds
public import QhbQubitCertify.LowSupport
public import QhbQubitCertify.Monotonicity
public import QhbQubitCertify.PolyCert
public import QhbQubitCertify.Radial
public import QhbQubitCertify.ReflectCerts
public import QhbQubitCertify.Reflection
public import QhbQubitCertify.Refutations
public import QhbQubitCertify.SmallCases

@[expose] public section

namespace QhbQubitCertify

private theorem exists_weight (n s : Nat) (hs : s ≤ n) :
    ∃ z : Fourier.Word n, Fourier.weight z = s := by
  induction n generalizing s with
  | zero => exact ⟨(), by simp [Fourier.weight]; omega⟩
  | succ n ih =>
    cases s with
    | zero =>
      obtain ⟨z, hz⟩ := ih 0 (Nat.zero_le _)
      exact ⟨(z, .zero), by simp [Fourier.weight, hz]⟩
    | succ s =>
      obtain ⟨z, hz⟩ := ih s (by omega)
      exact ⟨(z, .a), by simp [Fourier.weight, hz]⟩

/-- The squared Lloyd coefficients transform to the exact two-ball count. -/
theorem lpValue_eq_intersection (n t s : Nat) (hs : s ≤ n) :
    lpValue n (lpCoefficients n t) s = (4 : Int)^n * intersection n s t := by
  obtain ⟨w, rfl⟩ := exists_weight n s hs
  rw [← Fourier.correlation_eq_intersection w t]
  exact Fourier.liXing_intersection n t w

theorem intersection_at_zero (n t : Nat) (ht : t ≤ n) : intersection n 0 t = volume n t := by
  simpa [intersection, sumBelow, typeMultiplicity, choose, shell, volume, Nat.mul_comm] using sumBelow_cut (shell n) n t ht

open Lean.Grind Std

/-- The Li–Xing implication with the coincident-center and disjoint cases discharged. -/
theorem hamming_of_overlap {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R] {n K d t : Nat} (E : WeightEnumerators R n K d)
    (hd : 2*t < d) (ht : t ≤ n)
    (overlap : ∀ s, 0 < s → s ≤ n → s ≤ 2*t →
      (volume n t : Int) * intersection n s t ≤ lloyd n s t ^ 2) :
    K * volume n t ≤ 2^n := by
  apply hamming_of_lpTest E hd
  apply List.all_eq_true.mpr
  intro s hs
  have hn := List.mem_range.mp hs
  simp only [lpValue_eq_intersection n t s (by omega)]
  by_cases h : s ≤ 2*t
  · simp only [h, ite_true, lpCoefficients]
    have bound : (volume n t : Int) * intersection n s t ≤ lloyd n s t ^ 2 := by
      cases s with
      | zero => rw [intersection_at_zero n t ht, lloyd_at_zero, Semiring.pow_two]; exact Int.le_refl _
      | succ s => exact overlap _ (by omega) (by omega) h
    have power : (2^n : Int)^2 = 4^n := by rw [← Int.pow_mul, Nat.mul_comm, Int.pow_mul]; rfl
    rw [power, Int.mul_left_comm]
    exact decide_eq_true (Int.mul_le_mul_of_nonneg_left bound (Int.pow_nonneg (show (0 : Int) ≤ 4 by decide)))
  · simp [h, intersection_disjoint n s t (by omega)]

private theorem sum_origin (n : Nat) (f : Nat → Nat) (h : ∀ k, f (k+1) = 0) :
    sumBelow (n+1) f = f 0 := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih => rw [sumBelow, h, Nat.add_zero, ih]

private theorem radius_one_inner (n s c b : Nat) (hs : 0 < s) :
    (sumBelow (n-s+1) fun k =>
      if b+c+k ≤ 1 ∧ s-b+k ≤ 1 then typeMultiplicity n s c b k else 0) =
      if b+c ≤ 1 ∧ s-b ≤ 1 then choose s c * 2^c * choose (s-c) b else 0 := by
  rw [sum_origin]
  · simp [typeMultiplicity, choose]
  · intro k
    exact ite_eq_right (by omega)

private theorem radius_one_overlaps (n : Nat) (hn : 2 ≤ n) :
    intersection n 1 1 = 4 ∧ intersection n 2 1 = 2 := by
  constructor <;>
    simp only [intersection, ite_eq_left (show 1 ≤ n by omega), ite_eq_left hn,
      radius_one_inner n 1 _ _ (by decide), radius_one_inner n 2 _ _ (by decide)] <;>
    decide

/-- The radius-one overlap estimate at every length from five onward. -/
theorem radius_one_overlap (n s : Nat) (hn : 5 ≤ n) (hs : 0 < s) (hs' : s ≤ 2) :
    (volume n 1 : Int) * intersection n s 1 ≤ lloyd n s 1 ^ 2 := by
  have vol : volume n 1 = 1 + 3*n := by simp [volume, sumBelow, shell, choose_one, choose]
  have l : lloyd n s 1 = 1 + 3*(n : Int) - 4*s := by
    simp [lloyd, sumBelow, kraw_degree_zero, kraw_degree_one, Int.ofNat_sub (show s ≤ n by omega)]
    omega
  obtain ⟨h1,h2⟩ := radius_one_overlaps n (by omega)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hm : 0 ≤ (m : Int) * m := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  rcases (show s = 1 ∨ s = 2 by omega) with rfl | rfl <;>
    simp [vol, l, h1, h2, Int.pow_succ, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add] <;>
    grind only

/-- Self-dual radial polynomials supported through weight two at lengths zero through four. -/
private def shortCoefficients (n j : Nat) : Int :=
  let rows : List (List Int) := [[1], [3,1], [2,1,0], [9,4,1,0], [6,3,1,0,0]]
  (rows[n]?.getD [])[j]?.getD 0

theorem dimension_le_one_of_short {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R] {n K d : Nat} (E : WeightEnumerators R n K d)
    (hn : n ≤ 4) (hd : 2 < d) : K ≤ 1 := by
  let f := shortCoefficients n
  have checked : 0 < f 0 ∧ ((List.range (n+1)).all fun j => decide
      (0 ≤ f j ∧ lpValue n f j = (2^n : Int) * f j ∧ (2 < j → f j = 0))) = true := by
    rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 by omega) with h | h | h | h | h <;>
      subst n <;> decide +kernel
  have coeff (j : Nat) (hj : j ≤ n) := _root_.of_decide_eq_true
    (List.all_eq_true.mp checked.2 j (List.mem_range.mpr (by omega : j < n+1)))
  have bound : K * 2^n ≤ 2^n := by
    apply liXing_bound E f checked.1 (fun i hi => (coeff i hi).1)
    · intro i hi _
      rw [(coeff i hi).2.1, Int.natCast_pow, Int.cast_ofNat_Int, Semiring.pow_two, Int.mul_assoc]
      exact Int.le_refl _
    · intro i hi hdi
      rw [(coeff i hi).2.1, (coeff i hi).2.2 (by omega), Int.mul_zero]
      exact Int.le_refl _
  exact Nat.le_of_mul_le_mul_right (by simpa using bound : K * 2^n ≤ 1 * 2^n)
    (Nat.pow_pos (by decide))

/-- Every nontrivial enumerator of distance at least three satisfies the one-error bound. -/
theorem qubit_quantum_hamming_bound_radius_one {R : Type} [CommRing R] [LE R] [LT R]
    [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] {n K d : Nat}
    (E : WeightEnumerators R n K d) (hK : 1 < K) (hd : 2 < d) :
    K * volume n 1 ≤ 2^n := by
  by_cases hn : n ≤ 4
  · have := dimension_le_one_of_short E hn hd
    omega
  · exact hamming_of_overlap E hd (by omega) fun s hs _ hs' =>
      radius_one_overlap n s (by omega) hs hs'

theorem qubit_quantum_hamming_bound_radius_zero {R : Type} [CommRing R] [LE R] [LT R]
    [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] {n K d : Nat}
    (E : WeightEnumerators R n K d) (hd : 0 < d) : K * volume n 0 ≤ 2^n := by
  exact hamming_of_overlap E hd (Nat.zero_le _) fun _ hs _ h => by omega

private def overlapTest (n t : Nat) : Bool :=
  (List.range (2*t)).all fun i =>
    decide ((volume n t : Int) * intersection n (i+1) t ≤ lloyd n (i+1) t ^ 2)

/-- Complete overlap checks at the exceptional boundary lengths in the supplement. -/
theorem qubit_quantum_hamming_bound_exceptional {R : Type} [CommRing R] [LE R] [LT R]
    [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] {n K d t : Nat}
    (E : WeightEnumerators R n K d) (hd : 2*t < d)
    (parameters : (n = 17 ∧ t = 3) ∨ (n = 23 ∧ t = 4)) : K * volume n t ≤ 2^n := by
  have checked : overlapTest n t = true := by
    rcases parameters with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  apply hamming_of_overlap E hd (by omega)
  intro s hs _ hst
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  exact _root_.of_decide_eq_true (List.all_eq_true.mp checked i (List.mem_range.mpr (by omega)))

end QhbQubitCertify

end
