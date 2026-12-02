module

public import CubicAcuteSets.FourWitnesses

@[expose] public section

namespace CubicAcuteSets

/-- The sum of powers of individual Hamming weights is invariant under coordinate permutations. -/
def weightSignature {n : Nat} (S : List (Point n)) : Nat := (S.map (fun p => 7 ^ wt p)).sum

theorem coordEquiv_weightSignature {n : Nat} {S T : List (Point n)} (h : CoordEquiv S T) :
    weightSignature S = weightSignature T := by
  rcases h with ⟨π, hp⟩
  have hs := (hp.map (fun p => 7 ^ wt p)).sum_nat
  simpa [weightSignature, List.map_map, Function.comp_def, wt_permPoint] using hs

/-- An ordered-pair invariant of Hamming weights and distances. -/
def weightDistance {n : Nat} (S : List (Point n)) : Nat :=
  (S.map (fun p => wt p ^ 3 * (S.map (fun q => dist p q)).sum)).sum

theorem weightDistance_perm {n : Nat} {S T : List (Point n)} (hp : S.Perm T) :
    weightDistance S = weightDistance T := by
  have hin (p : Point n) : (S.map (fun q => dist p q)).sum = (T.map (fun q => dist p q)).sum :=
    (hp.map (fun q => dist p q)).sum_nat
  unfold weightDistance
  have hf : (fun p => wt p ^ 3 * (S.map (fun q => dist p q)).sum) =
      (fun p => wt p ^ 3 * (T.map (fun q => dist p q)).sum) := by
    funext p
    rw [hin p]
  rw [hf]
  exact (hp.map (fun p => wt p ^ 3 * (T.map (fun q => dist p q)).sum)).sum_nat

theorem coordEquiv_weightDistance {n : Nat} {S T : List (Point n)} (h : CoordEquiv S T) :
    weightDistance S = weightDistance T := by
  rcases h with ⟨π, hp⟩
  have hs := weightDistance_perm hp
  simpa [weightDistance, List.map_map, Function.comp_def, wt_permPoint, dist_permPoint] using hs

def fiveMasks (i : Fin 18) : List Nat :=
  match i.val with
  | 0 => [0, 3, 5, 9, 17, 30]
  | 1 => [0, 3, 5, 14, 22, 25]
  | 2 => [0, 3, 13, 21, 25, 30]
  | 3 => [0, 7, 11, 19, 29, 30]
  | 4 => [0, 15, 23, 27, 29, 30]
  | 5 => [1, 2, 4, 8, 16, 31]
  | 6 => [1, 2, 4, 15, 23, 24]
  | 7 => [1, 2, 7, 11, 19, 28]
  | 8 => [1, 2, 7, 12, 20, 27]
  | 9 => [1, 2, 12, 20, 24, 31]
  | 10 => [1, 2, 15, 23, 27, 28]
  | 11 => [1, 6, 10, 15, 19, 28]
  | 12 => [1, 6, 10, 18, 28, 31]
  | 13 => [1, 6, 11, 13, 23, 24]
  | 14 => [1, 6, 15, 23, 26, 28]
  | 15 => [1, 14, 22, 26, 28, 31]
  | 16 => [3, 5, 6, 15, 23, 24]
  | _ => [3, 5, 14, 22, 24, 31]

def fiveWitness (i : Fin 18) : List (Point 5) := (fiveMasks i).map (ofMask 5)

def fiveSignature (i : Fin 18) : Nat × Nat :=
  (weightSignature (fiveWitness i), weightDistance (fiveWitness i))

theorem fiveWitness_acute (i : Fin 18) : IsAcute (fiveWitness i) := by
  have hc : ∀ j : Fin 18, isAcuteMaskB 5 (fiveMasks j) = true := by decide
  exact ((isAcuteMaskB_iff 5 (fiveMasks i)).mp (hc i)).2

theorem fiveWitness_length (i : Fin 18) : (fiveWitness i).length = 6 := by
  have hc : ∀ j : Fin 18, (fiveMasks j).length = 6 := by decide
  simpa [fiveWitness] using hc i

theorem fiveSignature_injective : ∀ i j : Fin 18, fiveSignature i = fiveSignature j → i = j := by decide

theorem fiveWitness_inequivalent (i j : Fin 18) (hij : i ≠ j) :
    ¬ CoordEquiv (fiveWitness i) (fiveWitness j) := by
  intro heq
  apply hij
  apply fiveSignature_injective
  unfold fiveSignature
  rw [coordEquiv_weightSignature heq, coordEquiv_weightDistance heq]

/-- Eighteen maximum acute sets distinguishable under coordinate permutations. -/
theorem a384529_5_ge_18_witnesses :
    (∀ i : Fin 18, IsAcute (fiveWitness i) ∧ (fiveWitness i).length = 6) ∧
    (∀ i j : Fin 18, i ≠ j → ¬ CoordEquiv (fiveWitness i) (fiveWitness j)) ∧
    AcuteUpperBound 5 6 := by
  refine ⟨?_, ?_, acuteUpperBound_5⟩
  · intro i
    exact ⟨fiveWitness_acute i, fiveWitness_length i⟩
  · exact fiveWitness_inequivalent

end CubicAcuteSets

end
