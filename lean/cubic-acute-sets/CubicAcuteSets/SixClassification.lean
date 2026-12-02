module

public import CubicAcuteSets.SixTranslatedCertificates
public import CubicAcuteSets.SixFullExtraction

@[expose] public section

namespace CubicAcuteSets

theorem acute_six_set_hyperEquiv_to_first_witness {S : List (Point 6)}
    (hS : IsAcute S) (hlen : S.length = 8) : HyperEquiv S (sixWitness 0) := by
  rcases exists_root6_classified_completion hS hlen with
    ⟨r, S', tail, chosen, hr, hS', hlen', hHyper, hTailLen, hTailNodup,
      hTailPool, hTailChosen, hChosenSub, hChosenInChoose, hChosenAcute, hRep, hPointPerm⟩
  have hRootPerm : (root6Base r ++ tail).Perm (root6Base r ++ chosen) :=
    (List.Perm.refl (root6Base r)).append hTailChosen
  have hChosenRep : ((root6Base r ++ chosen).map (ofMask 6)).Perm (sixWitness 0) := by
    simpa [sixWitness, sixMasks] using hRep.map (ofMask 6)
  have hNormalizedPerm : S'.Perm (sixWitness 0) :=
    hPointPerm.symm.trans (hRootPerm.map (ofMask 6) |>.trans hChosenRep)
  have hNormalizedHyper : HyperEquiv S' (sixWitness 0) := by
    refine ⟨coordId 6, zeroPoint 6, ?_⟩
    have hid : (fun x => xorPoint (zeroPoint 6) (permPoint (coordId 6) x)) = id := by
      funext x i
      simp [coordId, zeroPoint, xorPoint, permPoint]
    simpa [hid] using hNormalizedPerm
  exact hyperEquiv_trans hHyper hNormalizedHyper

theorem hyperEquiv_first_six_witness_coordClass {S : List (Point 6)}
    (h : HyperEquiv S (sixWitness 0)) :
    ∃ i : Fin 3, CoordEquiv S (sixWitness i) := by
  rcases hyperEquiv_symm h with ⟨π, a, hmap⟩
  let b : Point 6 := permPoint (coordInverse π) a
  have hpi : permPoint π b = a := by
    funext i
    simp [b, permPoint, coordInverse, π.left_inv]
  have hfun : (fun x => xorPoint a (permPoint π x)) =
      (fun x => permPoint π (xorPoint b x)) := by
    funext x
    rw [permPoint_xorPoint, hpi]
  have hmapEq : (sixWitness 0).map (fun x => xorPoint a (permPoint π x)) =
      ((sixWitness 0).map (xorPoint b)).map (permPoint π) := by
    simp only [List.map_map, Function.comp_def]
    congr 1
  have hCoord : CoordEquiv ((sixWitness 0).map (xorPoint b)) S := by
    unfold CoordEquiv
    refine ⟨π, ?_⟩
    rw [← hmapEq]
    exact hmap
  have hv : toMask b < 64 := by
    simpa using toMask_lt b
  rcases translatedSixFamily_matchesScratch (toMask b) hv with ⟨i, hTranslated⟩
  have hTranslated' : CoordEquiv
      ((sixWitness 0).map (xorPoint (ofMask 6 (toMask b)))) S := by
    simpa [ofMask_toMask] using hCoord
  exact ⟨i, coordEquiv_trans (coordEquiv_symm hTranslated') hTranslated⟩

/-- Every maximum acute eight-set in the six-cube lies in one of the three certified S₆ classes. -/
theorem acute_six_set_coordClass_complete {S : List (Point 6)}
    (hS : IsAcute S) (hlen : S.length = 8) :
    ∃ i : Fin 3, CoordEquiv S (sixWitness i) := by
  exact hyperEquiv_first_six_witness_coordClass
    (acute_six_set_hyperEquiv_to_first_witness hS hlen)

theorem a384529_6_exact_classification :
    (∀ i : Fin 3, IsAcute (sixWitness i) ∧ (sixWitness i).length = 8) ∧
    (∀ S : List (Point 6), IsAcute S → S.length = 8 →
      ∃ i : Fin 3, CoordEquiv S (sixWitness i)) ∧
    (∀ i j : Fin 3, i ≠ j → ¬ CoordEquiv (sixWitness i) (sixWitness j)) ∧
    AcuteUpperBound 6 8 := by
  rcases a384529_6_ge_3_witnesses with ⟨hWitnesses, hDistinct, hBound⟩
  exact ⟨hWitnesses, (fun S hS hlen => acute_six_set_coordClass_complete hS hlen),
    hDistinct, hBound⟩

end CubicAcuteSets

end
