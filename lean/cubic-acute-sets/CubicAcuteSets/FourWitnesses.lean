module

public import CubicAcuteSets.Isomorphism

@[expose] public section

namespace CubicAcuteSets

/-- Total Hamming weight is invariant under coordinate permutations. -/
def totalWeight {n : Nat} (S : List (Point n)) : Nat := (S.map wt).sum

theorem coordEquiv_totalWeight {n : Nat} {S T : List (Point n)} (h : CoordEquiv S T) :
    totalWeight S = totalWeight T := by
  rcases h with ⟨π, hp⟩
  have hs := (hp.map wt).sum_nat
  simpa [totalWeight, List.map_map, Function.comp_def, wt_permPoint] using hs

def fourMasks : Nat → List Nat
  | 0 => [1, 2, 4, 8, 15]
  | 1 => [0, 3, 5, 9, 14]
  | 2 => [1, 2, 7, 11, 12]
  | 3 => [1, 6, 10, 12, 15]
  | _ => [0, 7, 11, 13, 14]

def fourWitness (i : Nat) : List (Point 4) := (fourMasks i).map (ofMask 4)

theorem fourWitness_weight (i : Nat) (hi : i < 5) : totalWeight (fourWitness i) = 8 + i := by
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide

theorem fourWitness_acute (i : Nat) (hi : i < 5) : IsAcute (fourWitness i) := by
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    apply (isAcuteMaskB_iff 4 _).mp (by decide) |>.2

theorem fourWitness_length (i : Nat) (hi : i < 5) : (fourWitness i).length = 5 := by
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem fourWitness_inequivalent (i j : Nat) (hi : i < 5) (hj : j < 5) (hne : i ≠ j) :
    ¬ CoordEquiv (fourWitness i) (fourWitness j) := by
  intro h
  have hw := coordEquiv_totalWeight h
  rw [fourWitness_weight i hi, fourWitness_weight j hj] at hw
  exact hne (by omega)

/-- Five size-5 acute sets distinguishable under coordinate permutations. -/
theorem a384529_4_ge_5_witnesses :
    (∀ i < 5, IsAcute (fourWitness i) ∧ (fourWitness i).length = 5) ∧
    (∀ i < 5, ∀ j < 5, i ≠ j → ¬ CoordEquiv (fourWitness i) (fourWitness j)) ∧
    AcuteUpperBound 4 5 := by
  refine ⟨?_, ?_, acuteUpperBound_4⟩
  · intro i hi
    exact ⟨fourWitness_acute i hi, fourWitness_length i hi⟩
  · intro i hi j hj hne
    exact fourWitness_inequivalent i j hi hj hne

end CubicAcuteSets

end
