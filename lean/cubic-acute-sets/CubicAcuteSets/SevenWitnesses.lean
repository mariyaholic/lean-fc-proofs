module

public import CubicAcuteSets.FiveWitnesses

@[expose] public section

namespace CubicAcuteSets

def sevenMasks (i : Fin 64) : List Nat :=
  match i.val with
  | 0 => [0, 3, 13, 49, 62, 85, 90, 102, 105]
  | 1 => [0, 7, 25, 30, 42, 45, 51, 75, 116]
  | 2 => [0, 7, 25, 30, 42, 45, 52, 76, 115]
  | 3 => [0, 13, 14, 51, 60, 87, 88, 100, 107]
  | 4 => [0, 15, 51, 60, 85, 86, 88, 100, 107]
  | 5 => [0, 15, 51, 60, 87, 89, 90, 100, 107]
  | 6 => [0, 15, 51, 61, 62, 87, 88, 100, 107]
  | 7 => [0, 63, 71, 89, 94, 106, 109, 115, 116]
  | 8 => [0, 63, 75, 76, 82, 85, 97, 102, 120]
  | 9 => [1, 2, 12, 48, 63, 84, 91, 103, 104]
  | 10 => [1, 2, 15, 51, 60, 87, 88, 100, 107]
  | 11 => [1, 12, 15, 50, 61, 86, 89, 101, 106]
  | 12 => [1, 14, 50, 61, 84, 87, 89, 101, 106]
  | 13 => [1, 62, 70, 88, 95, 107, 108, 114, 117]
  | 14 => [2, 5, 27, 28, 40, 47, 54, 78, 113]
  | 15 => [2, 13, 49, 60, 63, 85, 90, 102, 105]
  | 16 => [2, 13, 49, 62, 85, 88, 91, 102, 105]
  | 17 => [3, 4, 26, 29, 41, 46, 48, 72, 119]
  | 18 => [3, 4, 26, 29, 41, 46, 55, 79, 112]
  | 19 => [3, 12, 48, 61, 62, 84, 91, 103, 104]
  | 20 => [3, 12, 48, 63, 84, 89, 90, 103, 104]
  | 21 => [3, 12, 48, 63, 85, 86, 91, 103, 104]
  | 22 => [3, 13, 14, 48, 63, 84, 91, 103, 104]
  | 23 => [4, 7, 9, 53, 58, 81, 94, 98, 109]
  | 24 => [4, 11, 55, 56, 83, 93, 94, 96, 111]
  | 25 => [5, 6, 8, 52, 59, 80, 95, 99, 108]
  | 26 => [5, 6, 11, 55, 56, 83, 92, 96, 111]
  | 27 => [6, 9, 53, 58, 81, 92, 95, 98, 109]
  | 28 => [6, 24, 31, 43, 44, 50, 53, 65, 126]
  | 29 => [6, 57, 74, 77, 83, 84, 96, 103, 126]
  | 30 => [7, 8, 52, 59, 80, 93, 94, 99, 108]
  | 31 => [7, 25, 30, 42, 45, 51, 52, 64, 127]
  | 32 => [7, 56, 75, 76, 82, 85, 97, 102, 127]
  | 33 => [8, 55, 67, 68, 90, 93, 105, 110, 112]
  | 34 => [10, 13, 19, 20, 32, 39, 62, 70, 121]
  | 35 => [11, 12, 18, 21, 33, 38, 56, 64, 127]
  | 36 => [11, 12, 18, 21, 33, 38, 63, 71, 120]
  | 37 => [11, 12, 18, 21, 38, 56, 63, 94, 97]
  | 38 => [11, 52, 64, 71, 89, 94, 106, 109, 115]
  | 39 => [12, 51, 64, 71, 89, 94, 106, 109, 116]
  | 40 => [14, 49, 66, 69, 91, 92, 104, 111, 118]
  | 41 => [15, 48, 67, 68, 90, 93, 105, 110, 119]
  | 42 => [16, 29, 30, 35, 44, 71, 72, 116, 123]
  | 43 => [16, 31, 35, 44, 69, 70, 72, 116, 123]
  | 44 => [17, 28, 31, 34, 45, 70, 73, 117, 122]
  | 45 => [17, 30, 34, 45, 68, 71, 73, 117, 122]
  | 46 => [19, 28, 32, 47, 69, 70, 75, 119, 120]
  | 47 => [19, 29, 30, 32, 47, 68, 75, 119, 120]
  | 48 => [20, 23, 25, 37, 42, 65, 78, 114, 125]
  | 49 => [20, 25, 26, 39, 40, 67, 76, 112, 127]
  | 50 => [20, 27, 39, 40, 65, 66, 76, 112, 127]
  | 51 => [20, 27, 39, 40, 67, 76, 112, 125, 126]
  | 52 => [20, 27, 39, 40, 67, 77, 78, 112, 127]
  | 53 => [21, 22, 24, 36, 43, 64, 79, 115, 124]
  | 54 => [21, 22, 27, 39, 40, 67, 76, 112, 127]
  | 55 => [21, 24, 27, 38, 41, 66, 77, 113, 126]
  | 56 => [21, 26, 38, 41, 64, 67, 77, 113, 126]
  | 57 => [21, 26, 38, 41, 66, 77, 113, 124, 127]
  | 58 => [22, 25, 37, 42, 65, 76, 79, 114, 125]
  | 59 => [23, 24, 36, 43, 64, 77, 78, 115, 124]
  | 60 => [23, 24, 36, 43, 64, 79, 115, 125, 126]
  | 61 => [23, 24, 36, 43, 65, 66, 79, 115, 124]
  | 62 => [23, 25, 26, 36, 43, 64, 79, 115, 124]
  | _ => [30, 33, 75, 76, 82, 85, 102, 120, 127]

def sevenWitness (i : Fin 64) : List (Point 7) := (sevenMasks i).map (ofMask 7)

def sevenSignature (i : Fin 64) : Nat × Nat :=
  (weightSignature (sevenWitness i), weightDistance (sevenWitness i))

theorem sevenWitness_acute (i : Fin 64) : IsAcute (sevenWitness i) := by
  have hc : ∀ j : Fin 64, isAcuteMaskB 7 (sevenMasks j) = true := by decide
  exact ((isAcuteMaskB_iff 7 (sevenMasks i)).mp (hc i)).2

theorem sevenWitness_length (i : Fin 64) : (sevenWitness i).length = 9 := by
  have hc : ∀ j : Fin 64, (sevenMasks j).length = 9 := by decide
  simpa [sevenWitness] using hc i

theorem sevenSignature_injective : ∀ i j : Fin 64, sevenSignature i = sevenSignature j → i = j := by decide

theorem sevenWitness_inequivalent (i j : Fin 64) (hij : i ≠ j) :
    ¬ CoordEquiv (sevenWitness i) (sevenWitness j) := by
  intro heq
  apply hij
  apply sevenSignature_injective
  unfold sevenSignature
  rw [coordEquiv_weightSignature heq, coordEquiv_weightDistance heq]

/-- Sixty-four maximum acute sets, pairwise inequivalent under coordinate permutations. -/
theorem a384529_7_ge_64_witnesses :
    (∀ i : Fin 64, IsAcute (sevenWitness i) ∧ (sevenWitness i).length = 9) ∧
    (∀ i j : Fin 64, i ≠ j → ¬ CoordEquiv (sevenWitness i) (sevenWitness j)) ∧
    AcuteUpperBound 7 9 := by
  refine ⟨?_, ?_, acuteUpperBound_7⟩
  · intro i
    exact ⟨sevenWitness_acute i, sevenWitness_length i⟩
  · exact sevenWitness_inequivalent

end CubicAcuteSets

end
