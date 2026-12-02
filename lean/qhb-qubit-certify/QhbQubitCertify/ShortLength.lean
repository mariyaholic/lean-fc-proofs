module

public import QhbQubitCertify.Refutations

@[expose] public section

namespace QhbQubitCertify
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

/-- The unscaled shadow transform associated with an enumerator. -/
def shadowTransform {R : Type} [CommRing R] [LE R] {n K d : Nat}
    (E : WeightEnumerators R n K d) (j : Nat) : R :=
  sumBelow (n+1) (fun i => (((-1 : Int)^i * krawtchouk n i j : Int) : R) * E.A i)

/-- The short feasible pair fails the shadow nonnegativity required of a quantum code. -/
theorem shortLP_shadow_negative : shadowTransform shortLPEnumerators 2 = -2880 := by
  decide +kernel

/-- Ordinary enumerator conditions do not entail the shadow inequality. -/
theorem shadow_nonnegativity_refutation :
    ∃ E : WeightEnumerators Int 10 2 5, shadowTransform E 2 < 0 :=
  ⟨shortLPEnumerators, by rw [shortLP_shadow_negative]; decide⟩

end QhbQubitCertify

namespace QhbQubitCertify

/-- Even the Singleton numerical bound leaves the Rains threshold false for this pair. -/
theorem singleton_does_not_imply_rains :
    Nonempty (WeightEnumerators Int 10 2 5) ∧ 1 < 2 ∧ 2*2 < 5 ∧
      2 ≤ 2^(10 - 2*5 + 2) ∧ 10 < 6*2-1 :=
  ⟨⟨shortLPEnumerators⟩, by decide, by decide, by decide, by decide⟩

end QhbQubitCertify

namespace QhbQubitCertify
open Lean.Grind Std

private def smallPolynomial (t n j : Nat) : Int :=
  let rows2 : List (List Int) :=
    [[1], [3,1], [3,0,1], [9,4,1,0], [8,1,0,1,0], [30,14,5,1,0],
     [20,10,4,1,0], [105,50,20,6,1], [70,35,15,5,1]]
  let rows3 : List (List Int) :=
    [[1], [3,1], [3,0,1], [9,4,1,0], [8,1,0,1,0], [18,3,3,0,0,1],
     [18,0,3,0,0,0,1], [168,62,29,10,0,0,1], [70,35,15,5,1,0,0],
     [378,182,77,27,7,1,0], [252,126,56,21,6,1,0],
     [1386,672,294,112,35,8,1], [924,462,210,84,28,7,1]]
  let rows4 := rows3 ++
    [[5148,2508,1122,450,156,44,9,1,0], [3432,1716,792,330,120,36,8,1,0],
     [19305,9438,4290,1782,660,210,54,10,1], [12870,6435,3003,1287,495,165,45,9,1]]
  ((if t = 2 then rows2 else if t = 3 then rows3 else rows4)[n]?.getD [])[j]?.getD 0

private theorem short_dimension_bound {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R] {n K d t : Nat} (E : WeightEnumerators R n K d)
    (hd : 2*t < d) (checked : 0 < smallPolynomial t n 0 ∧
      ((List.range (n+1)).all fun j => decide
        (0 ≤ smallPolynomial t n j ∧
         lpValue n (smallPolynomial t n) j = (2^n : Int) * smallPolynomial t n j ∧
         (2*t < j → smallPolynomial t n j = 0))) = true) : K ≤ 1 := by
  let f := smallPolynomial t n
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

/-- Enumerator data with distance at least five and length at most eight has dimension at most one. -/
theorem dimension_le_one_radius_two {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R] {n K d : Nat} (E : WeightEnumerators R n K d)
    (hn : n ≤ 8) (hd : 4 < d) : K ≤ 1 := by
  apply short_dimension_bound E (t := 2) hd
  rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 by omega) with
    h | h | h | h | h | h | h | h | h <;> subst n <;> decide +kernel

/-- Enumerator data with distance at least seven and length at most twelve has dimension at most one. -/
theorem dimension_le_one_radius_three {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R] {n K d : Nat} (E : WeightEnumerators R n K d)
    (hn : n ≤ 12) (hd : 6 < d) : K ≤ 1 := by
  apply short_dimension_bound E (t := 3) hd
  rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨
      n=9 ∨ n=10 ∨ n=11 ∨ n=12 by omega) with
    h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst n <;> decide +kernel

/-- The standard polynomial handles the remaining short lengths for radius two. -/
theorem hamming_radius_two_short {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R] {n K d : Nat} (E : WeightEnumerators R n K d)
    (hK : 1 < K) (hn : n < 11) (hd : 4 < d) : K * volume n 2 ≤ 2^n := by
  by_cases hs : n ≤ 8
  · have := dimension_le_one_radius_two E hs hd
    omega
  · apply hamming_of_lpTest E (t := 2) hd
    rcases (show n=9 ∨ n=10 by omega) with h | h <;> subst n <;> decide +kernel

/-- The standard polynomial handles lengths fourteen through sixteen at radius three. -/
theorem hamming_radius_three_middle {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R] {n K d : Nat} (E : WeightEnumerators R n K d)
    (hn : 14 ≤ n) (hn' : n ≤ 16) (hd : 6 < d) : K * volume n 3 ≤ 2^n := by
  apply hamming_of_lpTest E (t := 3) hd
  rcases (show n=14 ∨ n=15 ∨ n=16 by omega) with h | h | h <;> subst n <;> decide +kernel

end QhbQubitCertify

namespace QhbQubitCertify
open Lean.Grind Std

private def thirteenCoefficients (i : Nat) : Int :=
  ([47124800190, 22268710728, 9365528788, 3357912537, 965442348,
    219811480, 68657526, 48034629, 23526466, 0, 0, 10784329, 0, 0] : List Int)[i]?.getD 0

/-- A linear-programming certificate excludes dimension greater than one at length thirteen. -/
theorem dimension_le_one_thirteen {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R] {K d : Nat} (E : WeightEnumerators R 13 K d)
    (hd : 6 < d) : K ≤ 1 := by
  have checked : ((List.range 14).all fun i => decide
      (0 ≤ thirteenCoefficients i ∧
       (i < 7 → (4097 : Int) * lpValue 13 thirteenCoefficients i ≤
         (2^13 : Int)^2 * thirteenCoefficients i) ∧
       (7 ≤ i → lpValue 13 thirteenCoefficients i ≤ 0))) = true := by decide +kernel
  have coeff (i : Nat) (hi : i ≤ 13) := _root_.of_decide_eq_true
    (List.all_eq_true.mp checked i (List.mem_range.mpr (by omega : i < 14)))
  have bound : K * 4097 ≤ 2^13 := by
    apply liXing_bound E thirteenCoefficients (V := 4097) (by decide) (fun i hi => (coeff i hi).1)
    · intro i hi _
      by_cases h : i < 7
      · exact (coeff i hi).2.1 h
      · have hv := (coeff i hi).2.2 (by omega)
        exact Int.le_trans (Int.mul_nonpos_of_nonneg_of_nonpos (by decide) hv)
          (Int.mul_nonneg (by decide) (coeff i hi).1)
    · intro i hi hdi
      exact (coeff i hi).2.2 (by omega)
  omega

/-- All lengths below the Rains threshold satisfy the radius-three bound for enumerator data. -/
theorem hamming_radius_three_short {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R] {n K d : Nat} (E : WeightEnumerators R n K d)
    (hK : 1 < K) (hn : n < 17) (hd : 6 < d) : K * volume n 3 ≤ 2^n := by
  by_cases hs : n ≤ 12
  · have := dimension_le_one_radius_three E hs hd
    omega
  · by_cases hn13 : n = 13
    · subst n
      have := dimension_le_one_thirteen E hd
      omega
    · exact hamming_radius_three_middle E (by omega) (by omega) hd

end QhbQubitCertify

namespace QhbQubitCertify
open Lean.Grind Std

/-- Enumerator data with distance at least nine and length at most sixteen has dimension at most one. -/
theorem dimension_le_one_radius_four {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R] {n K d : Nat} (E : WeightEnumerators R n K d)
    (hn : n ≤ 16) (hd : 8 < d) : K ≤ 1 := by
  apply short_dimension_bound E (t := 4) hd
  rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨
      n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 ∨ n=16 by omega) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst n <;> decide +kernel

end QhbQubitCertify

namespace QhbQubitCertify
open Lean.Grind Std

private def radiusFourCoefficients (n i : Nat) : Int :=
  let rows : List (List Int) :=
    [[7224963343722016710616836180, 3300177374504280551549920275,
      1375986945726070790968735110, 511506626460390883303921290,
      164509545790192793719968441, 44592937453370738821273390,
      10681813450691145583780425, 3045281152633267087758195,
      1208575346783650250463970, 352433573096407380642141, 0, 0,
      23484489096049825503855, 0, 127597364810958930342091,
      299648788471746552122385, 0, 926541074155936110500215],
     [116814297681183648226032, 56179842792925044207300, 24925787448281709504030,
      9990248064722589955434, 3511863210601169565544, 1041288087466094651865,
      253568888029130963300, 59178332493214637235, 22987196509662412488,
      11940154599911061642, 3697773443460553098, 0, 0, 310712904359516647,
      0, 263772864603990881, 0, 0, 39966940184800415286],
     [1429702258413195000, 744420598671095577, 363612922259599012,
      164077976656699560, 66902047307241300, 23829694423565030,
      7015504924583883, 1552874984963676, 234451256659620, 57471415636635,
      45857277176130, 19526313747724, 0, 0, 3335802426785, 0, 0,
      8067543311709, 0, 0]]
  (rows[n-17]?.getD [])[i]?.getD 0

/-- Alternative LP polynomials exclude dimension greater than one at lengths 17, 18, and 19. -/
theorem dimension_le_one_radius_four_middle {R : Type} [CommRing R] [LE R] [LT R]
    [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] {n K d : Nat}
    (E : WeightEnumerators R n K d) (hn : 17 ≤ n) (hn' : n ≤ 19) (hd : 8 < d) : K ≤ 1 := by
  let f := radiusFourCoefficients n
  let V := 2^(n-1)+1
  have checked : 0 < f 0 ∧ ((List.range (n+1)).all fun i => decide
      (0 ≤ f i ∧
       (i < 9 → (V : Int) * lpValue n f i ≤ (2^n : Int)^2 * f i) ∧
       (9 ≤ i → lpValue n f i ≤ 0))) = true := by
    rcases (show n=17 ∨ n=18 ∨ n=19 by omega) with h | h | h <;>
      subst n <;> decide +kernel
  have coeff (i : Nat) (hi : i ≤ n) := _root_.of_decide_eq_true
    (List.all_eq_true.mp checked.2 i (List.mem_range.mpr (by omega : i < n+1)))
  have bound : K * V ≤ 2^n := by
    apply liXing_bound E f checked.1 (fun i hi => (coeff i hi).1)
    · intro i hi _
      by_cases h : i < 9
      · exact (coeff i hi).2.1 h
      · exact Int.le_trans (Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) ((coeff i hi).2.2 (by omega)))
          (Int.mul_nonneg (Int.sq_nonneg _) (coeff i hi).1)
    · intro i hi hdi
      exact (coeff i hi).2.2 (by omega)
  rcases (show n=17 ∨ n=18 ∨ n=19 by omega) with h | h | h <;> subst n <;> simp [V] at bound <;> omega

/-- All lengths below the Rains threshold satisfy the radius-four bound for enumerator data. -/
theorem hamming_radius_four_short {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R] {n K d : Nat} (E : WeightEnumerators R n K d)
    (hK : 1 < K) (hn : n < 23) (hd : 8 < d) : K * volume n 4 ≤ 2^n := by
  by_cases hs : n ≤ 16
  · have := dimension_le_one_radius_four E hs hd
    omega
  · by_cases hm : n ≤ 19
    · have := dimension_le_one_radius_four_middle E (by omega) hm hd
      omega
    · apply hamming_of_lpTest E (t := 4) hd
      rcases (show n=20 ∨ n=21 ∨ n=22 by omega) with h | h | h <;> subst n <;> decide +kernel

end QhbQubitCertify

end
