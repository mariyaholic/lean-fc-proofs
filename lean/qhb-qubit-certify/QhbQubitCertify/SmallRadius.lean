module

public import QhbQubitCertify.Hamming
public import QhbQubitCertify.ShortLength
public import QhbQubitCertify.LengthInduction

@[expose] public section

namespace QhbQubitCertify
open Lean.Grind Std

private def boundaryOverlapTest (n t : Nat) : Bool :=
  (List.range (2*t)).all fun i =>
    decide ((volume n t : Int) * intersection n (i+1) t ≤ lloyd n (i+1) t ^ 2)

/-- The finite overlap checks at the three small-radius length boundaries. -/
theorem small_radius_boundary (t s : Nat) (ht : t = 2 ∨ t = 3 ∨ t = 4)
    (hs : 0 < s) (hst : s ≤ 2*t) :
    (volume (6*t-1) t : Int) * intersection (6*t-1) s t ≤ lloyd (6*t-1) s t ^ 2 := by
  have checked : boundaryOverlapTest (6*t-1) t = true := by
    rcases ht with rfl | rfl | rfl <;> decide +kernel
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  exact _root_.of_decide_eq_true
    (List.all_eq_true.mp checked i (List.mem_range.mpr (by omega)))

/-- The qubit quantum Hamming bound for correction radii at most four. -/
theorem qubit_quantum_hamming_bound_t_le_4 {R : Type} [CommRing R] [LE R] [LT R]
    [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] {n K d t : Nat}
    (E : WeightEnumerators R n K d) (hK : 1 < K) (hd : 2*t < d) (ht : t ≤ 4) :
    K * volume n t ≤ 2^n := by
  have cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact qubit_quantum_hamming_bound_radius_zero E (by omega)
  · exact qubit_quantum_hamming_bound_radius_one E hK (by omega)
  · by_cases hn : n < 11
    · exact hamming_radius_two_short E hK hn (by omega)
    · apply hamming_of_overlap E hd (by omega)
      intro s hs _ hst
      exact overlap_of_boundary 11 n s 2 (by omega) (by omega) (by omega) hs hst
        (small_radius_boundary 2 s (by omega) hs hst)
  · by_cases hn : n < 17
    · exact hamming_radius_three_short E hK hn (by omega)
    · apply hamming_of_overlap E hd (by omega)
      intro s hs _ hst
      exact overlap_of_boundary 17 n s 3 (by omega) (by omega) (by omega) hs hst
        (small_radius_boundary 3 s (by omega) hs hst)
  · by_cases hn : n < 23
    · exact hamming_radius_four_short E hK hn (by omega)
    · apply hamming_of_overlap E hd (by omega)
      intro s hs _ hst
      exact overlap_of_boundary 23 n s 4 (by omega) (by omega) (by omega) hs hst
        (small_radius_boundary 4 s (by omega) hs hst)

end QhbQubitCertify

end
