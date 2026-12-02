module

public import QhbQubitCertify.SmallCases

@[expose] public section

namespace QhbQubitCertify

/-- A pure three-qubit product state has both enumerators (1,3,3,1).
Even with d ≤ n the enumerator distance condition permits d = 3 at K = 1. -/
def productStateEnumerators : WeightEnumerators Int 3 1 3 where
  A i := choose 3 i
  B i := choose 3 i
  atZero := rfl
  nonneg _ _ := Int.natCast_nonneg _
  dominates _ _ := Int.le_refl _
  distance _ _ _ := rfl
  macWilliams j hj := by
    have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases h with h | h | h | h <;> subst j <;> decide +kernel

theorem rank_one_refutation :
    Nonempty (WeightEnumerators Int 3 1 3) ∧ 3 = 2*1+1 ∧ ¬ 1 * volume 3 1 ≤ 2^3 :=
  ⟨⟨productStateEnumerators⟩, rfl, by decide +kernel⟩

/-- The full one-qubit space detects no arbitrary one-qubit error. -/
def fullQubitEnumerators : WeightEnumerators Int 1 2 1 where
  A i := if i = 0 then 1 else 0
  B i := shell 1 i
  atZero := rfl
  nonneg i _ := by split <;> decide
  dominates i hi := by
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with h | h <;> subst i <;> decide +kernel
  distance i _ hi := by have : i = 0 := by omega
                        subst i
                        rfl
  macWilliams j hj := by
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with h | h <;> subst j <;> decide +kernel

theorem distance_threshold_refutation :
    Nonempty (WeightEnumerators Int 1 2 1) ∧ 1 < 2*1+1 ∧ ¬ 2 * volume 1 1 ≤ 2^1 :=
  ⟨⟨fullQubitEnumerators⟩, by decide +kernel, by decide +kernel⟩

theorem short_length_overlap_refutation :
    (lloyd 3 2 1)^2 < (volume 3 1 : Int) * intersection 3 2 1 := by decide +kernel

/-- Feasible LP data at length ten and distance five. Rains' shadow bound
for physical codes needs more information than these two enumerators. -/
def shortLPEnumerators : WeightEnumerators Int 10 2 5 where
  A j := ([1,0,0,0,0,0,210,0,135,160,6] : List Int)[j]?.getD 0
  B j := ([1,0,0,0,0,252,210,360,855,220,150] : List Int)[j]?.getD 0
  atZero := rfl
  nonneg _ _ := by decide +revert +kernel
  dominates _ _ := by decide +revert +kernel
  distance _ _ _ := by decide +revert +kernel
  macWilliams _ _ := by decide +revert +kernel

theorem rains_length_refutation :
    Nonempty (WeightEnumerators Int 10 2 5) ∧ 1 < 2 ∧ 2*2 < 5 ∧ 10 < 6*2-1 :=
  ⟨⟨shortLPEnumerators⟩, by decide, by decide, by decide⟩

end QhbQubitCertify

end
