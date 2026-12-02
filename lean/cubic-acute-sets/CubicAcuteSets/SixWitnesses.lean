module

public import CubicAcuteSets.FiveWitnesses

@[expose] public section

namespace CubicAcuteSets

def sixMasks (i : Fin 3) : List Nat :=
  match i.val with
  | 0 => [0, 7, 25, 30, 42, 45, 51, 52]
  | 1 => [1, 6, 24, 31, 42, 45, 51, 52]
  | _ => [3, 12, 21, 26, 38, 41, 48, 63]

def sixWitness (i : Fin 3) : List (Point 6) := (sixMasks i).map (ofMask 6)

theorem sixWitness_acute (i : Fin 3) : IsAcute (sixWitness i) := by
  have hc : ∀ j : Fin 3, isAcuteMaskB 6 (sixMasks j) = true := by decide
  exact ((isAcuteMaskB_iff 6 (sixMasks i)).mp (hc i)).2

theorem sixWitness_length (i : Fin 3) : (sixWitness i).length = 8 := by
  have hc : ∀ j : Fin 3, (sixMasks j).length = 8 := by decide
  simpa [sixWitness] using hc i

theorem sixSignature_injective : ∀ i j : Fin 3,
    weightSignature (sixWitness i) = weightSignature (sixWitness j) → i = j := by decide

theorem sixWitness_inequivalent (i j : Fin 3) (hij : i ≠ j) :
    ¬ CoordEquiv (sixWitness i) (sixWitness j) := by
  intro heq
  exact hij (sixSignature_injective i j (coordEquiv_weightSignature heq))

/-- Three maximum acute sets distinguishable under coordinate permutations. -/
theorem a384529_6_ge_3_witnesses :
    (∀ i : Fin 3, IsAcute (sixWitness i) ∧ (sixWitness i).length = 8) ∧
    (∀ i j : Fin 3, i ≠ j → ¬ CoordEquiv (sixWitness i) (sixWitness j)) ∧
    AcuteUpperBound 6 8 := by
  refine ⟨?_, ?_, acuteUpperBound_6⟩
  · intro i
    exact ⟨sixWitness_acute i, sixWitness_length i⟩
  · exact sixWitness_inequivalent

end CubicAcuteSets

end
