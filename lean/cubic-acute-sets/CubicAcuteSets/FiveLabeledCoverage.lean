module

public import CubicAcuteSets.FiveLabeledChunks

@[expose] public section

namespace CubicAcuteSets

def translatedSorted5 (xs : List Nat) (v : Nat) : List Nat :=
  sortByKey id (xs.map (fun x => v ^^^ x))

def rootLabelCoverage (xs : List Nat) : Bool :=
  (List.range 32).all fun v => decide (translatedSorted5 xs v ∈ fiveLabeled)

theorem rootLabelCoverage_0 : rootLabelCoverage [0, 3, 5, 9, 17, 30] = true := by decide
theorem rootLabelCoverage_1 : rootLabelCoverage [0, 3, 5, 14, 22, 25] = true := by decide
theorem rootLabelCoverage_2 : rootLabelCoverage [0, 3, 6, 10, 18, 29] = true := by decide
theorem rootLabelCoverage_3 : rootLabelCoverage [0, 3, 6, 13, 21, 26] = true := by decide
theorem rootLabelCoverage_4 : rootLabelCoverage [0, 3, 9, 14, 21, 26] = true := by decide
theorem rootLabelCoverage_5 : rootLabelCoverage [0, 3, 10, 13, 22, 25] = true := by decide
theorem rootLabelCoverage_6 : rootLabelCoverage [0, 3, 13, 17, 22, 26] = true := by decide
theorem rootLabelCoverage_7 : rootLabelCoverage [0, 3, 13, 21, 25, 30] = true := by decide
theorem rootLabelCoverage_8 : rootLabelCoverage [0, 3, 14, 18, 21, 25] = true := by decide
theorem rootLabelCoverage_9 : rootLabelCoverage [0, 3, 14, 22, 26, 29] = true := by decide
theorem rootLabelCoverage_10 : rootLabelCoverage [0, 5, 6, 11, 19, 28] = true := by decide
theorem rootLabelCoverage_11 : rootLabelCoverage [0, 5, 6, 12, 20, 27] = true := by decide
theorem rootLabelCoverage_12 : rootLabelCoverage [0, 5, 9, 14, 19, 28] = true := by decide
theorem rootLabelCoverage_13 : rootLabelCoverage [0, 5, 11, 12, 22, 25] = true := by decide
theorem rootLabelCoverage_14 : rootLabelCoverage [0, 5, 11, 17, 22, 28] = true := by decide
theorem rootLabelCoverage_15 : rootLabelCoverage [0, 5, 11, 19, 25, 30] = true := by decide
theorem rootLabelCoverage_16 : rootLabelCoverage [0, 5, 14, 19, 20, 25] = true := by decide
theorem rootLabelCoverage_17 : rootLabelCoverage [0, 5, 14, 22, 27, 28] = true := by decide
theorem rootLabelCoverage_18 : rootLabelCoverage [0, 6, 10, 13, 19, 28] = true := by decide
theorem rootLabelCoverage_19 : rootLabelCoverage [0, 6, 11, 12, 21, 26] = true := by decide
theorem rootLabelCoverage_20 : rootLabelCoverage [0, 6, 11, 18, 21, 28] = true := by decide
theorem rootLabelCoverage_21 : rootLabelCoverage [0, 6, 11, 19, 26, 29] = true := by decide
theorem rootLabelCoverage_22 : rootLabelCoverage [0, 6, 13, 19, 20, 26] = true := by decide
theorem rootLabelCoverage_23 : rootLabelCoverage [0, 6, 13, 21, 27, 28] = true := by decide
theorem rootLabelCoverage_24 : rootLabelCoverage [0, 7, 9, 10, 19, 28] = true := by decide
theorem rootLabelCoverage_25 : rootLabelCoverage [0, 7, 9, 12, 21, 26] = true := by decide
theorem rootLabelCoverage_26 : rootLabelCoverage [0, 7, 9, 17, 26, 28] = true := by decide
theorem rootLabelCoverage_27 : rootLabelCoverage [0, 7, 9, 19, 21, 30] = true := by decide
theorem rootLabelCoverage_28 : rootLabelCoverage [0, 7, 10, 12, 22, 25] = true := by decide
theorem rootLabelCoverage_29 : rootLabelCoverage [0, 7, 10, 18, 25, 28] = true := by decide
theorem rootLabelCoverage_30 : rootLabelCoverage [0, 7, 10, 19, 22, 29] = true := by decide
theorem rootLabelCoverage_31 : rootLabelCoverage [0, 7, 11, 13, 17, 30] = true := by decide
theorem rootLabelCoverage_32 : rootLabelCoverage [0, 7, 11, 14, 18, 29] = true := by decide
theorem rootLabelCoverage_33 : rootLabelCoverage [0, 7, 11, 17, 18, 28] = true := by decide
theorem rootLabelCoverage_34 : rootLabelCoverage [0, 7, 11, 19, 29, 30] = true := by decide
theorem rootLabelCoverage_35 : rootLabelCoverage [0, 7, 12, 20, 25, 26] = true := by decide
theorem rootLabelCoverage_36 : rootLabelCoverage [0, 7, 12, 21, 22, 27] = true := by decide
theorem rootLabelCoverage_37 : rootLabelCoverage [0, 7, 13, 14, 20, 27] = true := by decide
theorem rootLabelCoverage_38 : rootLabelCoverage [0, 7, 13, 17, 20, 26] = true := by decide
theorem rootLabelCoverage_39 : rootLabelCoverage [0, 7, 13, 21, 27, 30] = true := by decide
theorem rootLabelCoverage_40 : rootLabelCoverage [0, 7, 14, 18, 20, 25] = true := by decide
theorem rootLabelCoverage_41 : rootLabelCoverage [0, 7, 14, 22, 27, 29] = true := by decide
theorem rootLabelCoverage_42 : rootLabelCoverage [0, 9, 10, 12, 23, 24] = true := by decide
theorem rootLabelCoverage_43 : rootLabelCoverage [0, 9, 14, 19, 21, 24] = true := by decide
theorem rootLabelCoverage_44 : rootLabelCoverage [0, 9, 14, 23, 26, 28] = true := by decide
theorem rootLabelCoverage_45 : rootLabelCoverage [0, 10, 13, 19, 22, 24] = true := by decide
theorem rootLabelCoverage_46 : rootLabelCoverage [0, 10, 13, 23, 25, 28] = true := by decide
theorem rootLabelCoverage_47 : rootLabelCoverage [0, 11, 12, 21, 22, 24] = true := by decide
theorem rootLabelCoverage_48 : rootLabelCoverage [0, 11, 12, 23, 25, 26] = true := by decide
theorem rootLabelCoverage_49 : rootLabelCoverage [0, 11, 13, 14, 23, 24] = true := by decide
theorem rootLabelCoverage_50 : rootLabelCoverage [0, 11, 13, 17, 22, 24] = true := by decide
theorem rootLabelCoverage_51 : rootLabelCoverage [0, 11, 13, 23, 25, 30] = true := by decide
theorem rootLabelCoverage_52 : rootLabelCoverage [0, 11, 14, 18, 21, 24] = true := by decide
theorem rootLabelCoverage_53 : rootLabelCoverage [0, 11, 14, 23, 26, 29] = true := by decide
theorem rootLabelCoverage_54 : rootLabelCoverage [0, 13, 14, 19, 20, 24] = true := by decide
theorem rootLabelCoverage_55 : rootLabelCoverage [0, 13, 14, 23, 27, 28] = true := by decide
theorem rootLabelCoverage_56 : rootLabelCoverage [0, 15, 17, 18, 20, 24] = true := by decide
theorem rootLabelCoverage_57 : rootLabelCoverage [0, 15, 17, 22, 26, 28] = true := by decide
theorem rootLabelCoverage_58 : rootLabelCoverage [0, 15, 18, 21, 25, 28] = true := by decide
theorem rootLabelCoverage_59 : rootLabelCoverage [0, 15, 19, 20, 25, 26] = true := by decide
theorem rootLabelCoverage_60 : rootLabelCoverage [0, 15, 19, 21, 22, 24] = true := by decide
theorem rootLabelCoverage_61 : rootLabelCoverage [0, 15, 19, 21, 25, 30] = true := by decide
theorem rootLabelCoverage_62 : rootLabelCoverage [0, 15, 19, 22, 26, 29] = true := by decide
theorem rootLabelCoverage_63 : rootLabelCoverage [0, 15, 21, 22, 27, 28] = true := by decide
theorem rootLabelCoverage_64 : rootLabelCoverage [0, 15, 23, 25, 26, 28] = true := by decide
theorem rootLabelCoverage_65 : rootLabelCoverage [0, 15, 23, 27, 29, 30] = true := by decide

theorem all_rootedLabels_covered (xs : List Nat) (hx : xs ∈ rootedLabels5) : rootLabelCoverage xs = true := by
  simp only [rootedLabels5, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootLabelCoverage_0
  · exact rootLabelCoverage_1
  · exact rootLabelCoverage_2
  · exact rootLabelCoverage_3
  · exact rootLabelCoverage_4
  · exact rootLabelCoverage_5
  · exact rootLabelCoverage_6
  · exact rootLabelCoverage_7
  · exact rootLabelCoverage_8
  · exact rootLabelCoverage_9
  · exact rootLabelCoverage_10
  · exact rootLabelCoverage_11
  · exact rootLabelCoverage_12
  · exact rootLabelCoverage_13
  · exact rootLabelCoverage_14
  · exact rootLabelCoverage_15
  · exact rootLabelCoverage_16
  · exact rootLabelCoverage_17
  · exact rootLabelCoverage_18
  · exact rootLabelCoverage_19
  · exact rootLabelCoverage_20
  · exact rootLabelCoverage_21
  · exact rootLabelCoverage_22
  · exact rootLabelCoverage_23
  · exact rootLabelCoverage_24
  · exact rootLabelCoverage_25
  · exact rootLabelCoverage_26
  · exact rootLabelCoverage_27
  · exact rootLabelCoverage_28
  · exact rootLabelCoverage_29
  · exact rootLabelCoverage_30
  · exact rootLabelCoverage_31
  · exact rootLabelCoverage_32
  · exact rootLabelCoverage_33
  · exact rootLabelCoverage_34
  · exact rootLabelCoverage_35
  · exact rootLabelCoverage_36
  · exact rootLabelCoverage_37
  · exact rootLabelCoverage_38
  · exact rootLabelCoverage_39
  · exact rootLabelCoverage_40
  · exact rootLabelCoverage_41
  · exact rootLabelCoverage_42
  · exact rootLabelCoverage_43
  · exact rootLabelCoverage_44
  · exact rootLabelCoverage_45
  · exact rootLabelCoverage_46
  · exact rootLabelCoverage_47
  · exact rootLabelCoverage_48
  · exact rootLabelCoverage_49
  · exact rootLabelCoverage_50
  · exact rootLabelCoverage_51
  · exact rootLabelCoverage_52
  · exact rootLabelCoverage_53
  · exact rootLabelCoverage_54
  · exact rootLabelCoverage_55
  · exact rootLabelCoverage_56
  · exact rootLabelCoverage_57
  · exact rootLabelCoverage_58
  · exact rootLabelCoverage_59
  · exact rootLabelCoverage_60
  · exact rootLabelCoverage_61
  · exact rootLabelCoverage_62
  · exact rootLabelCoverage_63
  · exact rootLabelCoverage_64
  · exact rootLabelCoverage_65



end CubicAcuteSets

end
