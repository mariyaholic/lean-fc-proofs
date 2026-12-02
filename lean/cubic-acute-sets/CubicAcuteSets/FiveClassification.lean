module

public import CubicAcuteSets.FiveTranslatedFamilies

@[expose] public section

namespace CubicAcuteSets

theorem coordEquiv_translate {n : Nat} {S T : List (Point n)}
    (h : CoordEquiv S T) (a : Point n) :
    ∃ b : Point n, CoordEquiv (S.map (xorPoint a)) (T.map (xorPoint b)) := by
  rcases h with ⟨π, hp⟩
  refine ⟨permPoint π a, ⟨π, ?_⟩⟩
  have hm : (S.map (xorPoint a)).map (permPoint π) =
      (S.map (permPoint π)).map (xorPoint (permPoint π a)) := by
    simp [List.map_map, Function.comp_def, permPoint_xorPoint]
  rw [hm]
  exact hp.map (xorPoint (permPoint π a))

theorem pointListPerm_coordEquiv {n : Nat} {S T : List (Point n)} (h : S.Perm T) : CoordEquiv S T := by
  refine ⟨coordId n, ?_⟩
  have hf : permPoint (coordId n) = id := by
    funext p i
    rfl
  rw [hf, List.map_id]
  exact h

theorem dimension_five_coord_classification (S : List (Point 5))
    (hS : IsAcute S) (hlen : S.length = 6) :
    ∃ i : Fin 18, CoordEquiv S (fiveWitness i) := by
  have hnonempty : ∃ a : Point 5, a ∈ S := by
    cases S with
    | nil => simp at hlen
    | cons a rest => exact ⟨a, by simp⟩
  rcases hnonempty with ⟨a, ha⟩
  let T := S.map (xorPoint a)
  have hT : IsAcute T := isAcute_map_xorPoint a hS
  have hlenT : T.length = 6 := by simpa [T] using hlen
  have hzero : zeroPoint 5 ∈ T := List.mem_map.mpr ⟨a, ha, xorPoint_self a⟩
  rcases dimension_five_rooted_labeled_classification T hT hlenT hzero with ⟨xs, hxs, hp⟩
  rcases rootedLabel_matches_family xs hxs with ⟨j, hj, hc⟩
  have hrestore : T.map (xorPoint a) = S := by
    simp [T, List.map_map, Function.comp_def, xorPoint_invol]
  have hp' := hp.map (xorPoint a)
  rw [hrestore] at hp'
  have hs : CoordEquiv S ((xs.map (ofMask 5)).map (xorPoint a)) := pointListPerm_coordEquiv hp'
  rcases coordEquiv_translate hc a with ⟨b, htrans⟩
  have hv : toMask b < 32 := by simpa using toMask_lt b
  rcases translatedFamily_matches j (toMask b) hj hv with ⟨i, hfinal⟩
  rw [ofMask_toMask] at hfinal
  exact ⟨i, coordEquiv_trans hs (coordEquiv_trans htrans hfinal)⟩

/-- Eighteen inequivalent maximum coordinate classes cover all maximum sets. -/
theorem dimension_five_eighteen_coordinate_classes :
    AcuteUpperBound 5 6 ∧
    (∀ i : Fin 18, IsAcute (fiveWitness i) ∧ (fiveWitness i).length = 6) ∧
    (∀ i j : Fin 18, i ≠ j → ¬ CoordEquiv (fiveWitness i) (fiveWitness j)) ∧
    (∀ S : List (Point 5), IsAcute S → S.length = 6 →
      ∃ i : Fin 18, CoordEquiv S (fiveWitness i)) := by
  exact ⟨acuteUpperBound_5, a384529_5_ge_18_witnesses.1,
    a384529_5_ge_18_witnesses.2.1, dimension_five_coord_classification⟩

end CubicAcuteSets

end
