module

public import QhbQubitCertify.BoundaryChains
public import QhbQubitCertify.BoundaryTerminal
public import QhbQubitCertify.LowSupportBound
public import QhbQubitCertify.SeparationInduction
public import QhbQubitCertify.Shadow
public import QhbQubitCertify.SmallRadius
public import QhbQubitCertify.SmallRadiusLoads

@[expose] public section

namespace QhbQubitCertify
open Lean.Grind Std

/-- At the shortest admissible length, the shell charge controls the loss
of ball overlap at every separation from two through 2t−1 (S37). -/
theorem boundary_charge (t s : Nat) (ht : 5 ≤ t) (hs : 2 ≤ s) (hst : s < 2*t) :
    Load.targetDen t s * intersection (6*t-1) s t ≤
      Load.targetNum t s * shellIntersection (6*t-2) s t := by
  let r := 2*t-s
  have hr : s+r=2*t := by dsimp [r]; omega
  rcases lowSupport_partition t s r hs (by omega) hr with h | h | h | ⟨h,_⟩ | h
  · subst s
    simpa only [Load.targetDen, Load.targetNum, Nat.reduceMul, Nat.sub_sub] using
      boundary_charge_two t (by omega)
  · subst s
    simpa only [Load.targetDen, Load.targetNum, Nat.reduceMul, Nat.sub_sub] using
      boundary_charge_three t (by omega)
  · subst s
    simpa only [Load.targetDen, Load.targetNum, Nat.reduceMul, Nat.sub_sub] using
      boundary_charge_five t ht
  · exact boundary_charge_terminal t s (by omega) (by omega)
  · exact boundary_charge_interior t s r hr h

/-- The overlap inequality at length 6t−1 follows by induction in the separation. -/
theorem boundary_overlap (t s : Nat) (ht : 5 ≤ t) (hst : s ≤ 2*t) :
    (volume (6*t-1) t : Int) * intersection (6*t-1) s t ≤ lloyd (6*t-1) s t ^ 2 := by
  induction s with
  | zero => exact Int.le_of_eq (overlap_zero _ _ (by omega))
  | succ s ih =>
    by_cases small : s < 2
    · rcases (show s=0 ∨ s=1 by omega) with rfl | rfl
      · exact overlap_low_or_disjoint _ _ _ (by omega) (Or.inl (by decide))
      · have start := overlap_two (6*t-3) (t-2) (by omega)
        rwa [show 6*t-3+2=6*t-1 by omega, show t-2+2=t by omega] at start
    · exact boundary_overlap_step t s (by omega) (by omega) (by omega)
        (boundary_charge t s ht (by omega) (by omega)) (ih (by omega))

/-- For every correction radius and separation at lengths allowed by Rains'
bound, the squared Lloyd polynomial dominates volume times ball overlap. -/
theorem all_t_overlap (n s t : Nat) (hlen : 6*t ≤ n+1) :
    (volume n t : Int) * intersection n s t ≤ lloyd n s t ^ 2 := by
  by_cases easy : s ≤ 1 ∨ 2*t < s
  · exact overlap_low_or_disjoint n s t hlen easy
  have hs : 0 < s := by omega
  have hst : s ≤ 2*t := by omega
  by_cases one : t=1
  · subst t
    exact radius_one_overlap n s (by omega) hs hst
  apply overlap_of_boundary (6*t-1) n s t (by omega) (by omega) (by omega) hs hst
  by_cases ht : 5 ≤ t
  · exact boundary_overlap t s ht hst
  · exact small_radius_boundary t s (by omega) hs hst

/-- The binary quantum Hamming bound from the enumerator identities and
Rains' length bound for nontrivial codes, at every correction radius. -/
theorem qubit_quantum_hamming_bound {R : Type} [CommRing R] [LE R] [LT R]
    [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] {n K d t : Nat}
    (E : WeightEnumerators R n K d) (hK : 1 < K) (hd : 2*t < d)
    (rains : RainsLengthBound n K d) : K * volume n t ≤ 2^n := by
  have hlen := rains t hK hd
  exact hamming_of_overlap E hd (by omega) fun s _ _ _ => all_t_overlap n s t hlen

end QhbQubitCertify

end
