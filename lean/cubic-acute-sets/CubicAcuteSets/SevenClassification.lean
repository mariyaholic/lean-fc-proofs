module

public import CubicAcuteSets.SevenOrbitCertificates
public import CubicAcuteSets.SevenRootExtraction
public import CubicAcuteSets.SevenActionSoundness
public import CubicAcuteSets.SevenWitnesses

@[expose] public section

namespace CubicAcuteSets

theorem sevenRootHyperCerts_reps_below_two :
    sevenRootHyperCerts.all (fun c => decide (c.rep < 2)) = true := by decide

theorem sevenRootHyperCert_rep_lt_two {c : SevenRootHyperCert}
    (hc : c ∈ sevenRootHyperCerts) : c.rep < 2 := by
  have hall := (List.all_eq_true.mp sevenRootHyperCerts_reps_below_two) c hc
  exact decide_eq_true_eq.mp hall

theorem sevenRootRepresentativeMasks_lt_128 (rep : Nat) :
    ∀ x ∈ sevenRootRepresentativeMasks rep, x < 128 := by
  have hall : (sevenRootRepresentativeMasks rep).all (fun x => decide (x < 128)) = true := by
    unfold sevenRootRepresentativeMasks
    split <;> decide
  intro x hx
  exact decide_eq_true_eq.mp ((List.all_eq_true.mp hall) x hx)

theorem sevenRootRepresentativePoints_eq_witness (rep : Nat) (hrep : rep < 2) :
    (sevenRootRepresentativeMasks rep).map (ofMask 7) =
      sevenWitness (Fin.ofNat 64 rep) := by
  have hcases : rep = 0 ∨ rep = 1 := by omega
  rcases hcases with h0 | h1
  · subst rep
    simp [sevenRootRepresentativeMasks, sevenWitness]
  · subst rep
    simp [sevenRootRepresentativeMasks, sevenWitness]

private theorem root7Expected_length : root7Expected.length = 23 := by
  simpa [root7_completion_list_exact] using root7_acute_completion_count

private theorem sevenRootCompletionMasks_length : sevenRootCompletionMasks.length = 23 := by
  simp [sevenRootCompletionMasks, root7Expected_length]

private theorem sevenRootCompletionMasks_getD_of_mem
    {r : Root7} {tail : List Nat} (h : (r, tail) ∈ root7Expected) :
    ∃ i < 23, sevenRootCompletionMasks.getD i [] = root7Base r ++ tail := by
  have hmem : root7Base r ++ tail ∈ sevenRootCompletionMasks := by
    unfold sevenRootCompletionMasks
    apply List.mem_map.mpr
    exact ⟨(r, tail), h, rfl⟩
  rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, hget⟩
  have hsome : sevenRootCompletionMasks[i]? = some (root7Base r ++ tail) :=
    List.getElem?_eq_some_iff.mpr ⟨hi, hget⟩
  have hi23 : i < 23 := by
    rw [← sevenRootCompletionMasks_length]
    exact hi
  refine ⟨i, hi23, ?_⟩
  simp [List.getD_eq_getElem?_getD, hsome]

theorem root7Expected_hyper_witness {r : Root7} {tail : List Nat}
    (h : (r, tail) ∈ root7Expected) :
    ∃ i : Fin 64, i.val < 2 ∧
      HyperEquiv ((root7Base r ++ tail).map (ofMask 7)) (sevenWitness i) := by
  obtain ⟨idx, hidx, hgetD⟩ := sevenRootCompletionMasks_getD_of_mem h
  have hsourceMem : idx ∈ sevenRootHyperCerts.map (fun c => c.source) := by
    rw [sevenRootHyperCerts_source_coverage]
    exact List.mem_range.mpr hidx
  rcases List.mem_map.mp hsourceMem with ⟨c, hc, hci⟩
  have hrep : c.rep < 2 := sevenRootHyperCert_rep_lt_two hc
  let i : Fin 64 := ⟨c.rep, by omega⟩
  have hfin : Fin.ofNat 64 c.rep = i := by
    apply Fin.ext
    simp [i, Nat.mod_eq_of_lt (by omega : c.rep < 64)]
  have htarget : (sevenRootRepresentativeMasks c.rep).map (ofMask 7) = sevenWitness i := by
    rw [← hfin]
    exact sevenRootRepresentativePoints_eq_witness c.rep hrep
  have hcert := sevenRootHyperCerts_sound c hc
  rw [hci, hgetD, htarget] at hcert
  exact ⟨i, hrep, hcert⟩

private theorem ofMask_xor_masks7 (x y : Nat) (hx : x < 128) (hy : y < 128) :
    ofMask 7 (x ^^^ y) = xorPoint (ofMask 7 y) (ofMask 7 x) := by
  calc
    ofMask 7 (x ^^^ y) =
        ofMask 7 (toMask (xorPoint (ofMask 7 y) (ofMask 7 x))) := by
      congr 1
      rw [toMask_xorPoint, toMask_ofMask hy, toMask_ofMask hx, Nat.xor_comm]
    _ = xorPoint (ofMask 7 y) (ofMask 7 x) := ofMask_toMask _

theorem sevenTranslationSourcePoints_eq (rep shift : Nat) (hshift : shift < 128) :
    (sevenTranslationSourceMasks rep shift).map (ofMask 7) =
      ((sevenRootRepresentativeMasks rep).map (ofMask 7)).map
        (xorPoint (ofMask 7 shift)) := by
  have hbound := sevenRootRepresentativeMasks_lt_128 rep
  simp only [sevenTranslationSourceMasks, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro x hx
  exact ofMask_xor_masks7 x shift (hbound x hx) hshift

theorem exists_sevenTranslationCert (rep shift : Nat)
    (hrep : rep < 2) (hshift : shift < 128) :
    ∃ c ∈ sevenTranslationCerts, c.rep = rep ∧ c.shift = shift := by
  have hpair : (rep, shift) ∈ sevenTranslationCerts.map (fun c => (c.rep, c.shift)) := by
    rw [sevenTranslationCerts_coverage]
    simp [hrep, hshift]
  rcases List.mem_map.mp hpair with ⟨c, hc, heq⟩
  exact ⟨c, hc, congrArg Prod.fst heq, congrArg Prod.snd heq⟩

theorem sevenTranslationCoord_of_shift (rep shift : Nat)
    (hrep : rep < 2) (hshift : shift < 128) :
    ∃ i : Fin 64,
      CoordEquiv
        (((sevenRootRepresentativeMasks rep).map (ofMask 7)).map
          (xorPoint (ofMask 7 shift)))
        (sevenWitness i) := by
  obtain ⟨c, hc, hcrep, hcshift⟩ := exists_sevenTranslationCert rep shift hrep hshift
  have hcert := sevenTranslationCerts_sound c hc
  rw [hcrep, hcshift, sevenTranslationSourcePoints_eq rep shift hshift] at hcert
  exact ⟨Fin.ofNat 64 c.witness, by simpa [sevenWitness] using hcert⟩

private theorem hyperEquiv_coord_xor_decomp7 {S T : List (Point 7)}
    (h : HyperEquiv S T) :
    ∃ (a : Point 7), CoordEquiv S (T.map (xorPoint a)) := by
  rcases h with ⟨π, a, hperm⟩
  refine ⟨a, ⟨π, ?_⟩⟩
  have hm := hperm.map (xorPoint a)
  have heq :
      (S.map (fun x => xorPoint a (permPoint π x))).map (xorPoint a) =
        S.map (permPoint π) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    funext i
    simp [xorPoint]
  rw [heq] at hm
  exact hm

/-- Every acute maximum nine-set in dimension seven belongs to one of the
    64 coordinate-permutation classes represented in `sevenWitness`. -/
theorem acute_nine_coord_witness (S : List (Point 7))
    (hS : IsAcute S) (hlen : S.length = 9) :
    ∃ i : Fin 64, CoordEquiv S (sevenWitness i) := by
  rcases exists_root7_classified_completion hS hlen with
    ⟨r, S', tail, chosen, hr, hS', hlen', hHyper, htailLen, htailNodup,
      htailPool, hTailChosen, hChosenSub, hChosenInPairwise, hChosenAcute,
      hExpected, hpointPerm⟩
  rcases root7Expected_hyper_witness hExpected with ⟨j, hj, hRootRep⟩
  have hRootMaskPerm : (root7Base r ++ tail).Perm (root7Base r ++ chosen) :=
    (List.Perm.refl (root7Base r)).append hTailChosen
  have hRootPointPerm :
      ((root7Base r ++ tail).map (ofMask 7)).Perm
        ((root7Base r ++ chosen).map (ofMask 7)) := hRootMaskPerm.map (ofMask 7)
  have hChosenPointPerm :
      ((root7Base r ++ chosen).map (ofMask 7)).Perm S' :=
    hRootPointPerm.symm.trans hpointPerm
  have hCoordIdMap :
      (((root7Base r ++ chosen).map (ofMask 7)).map (permPoint (coordId 7))) =
        (root7Base r ++ chosen).map (ofMask 7) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    funext i
    simp [permPoint, coordId]
  have hChosenCoord : CoordEquiv ((root7Base r ++ chosen).map (ofMask 7)) S' := by
    refine ⟨coordId 7, ?_⟩
    rw [hCoordIdMap]
    exact hChosenPointPerm
  have hChosenToS' : HyperEquiv ((root7Base r ++ chosen).map (ofMask 7)) S' :=
    coordEquiv_implies_hyperEquiv hChosenCoord
  have hSRootRep : HyperEquiv S (sevenWitness j) :=
    hyperEquiv_trans hHyper (hyperEquiv_trans (hyperEquiv_symm hChosenToS') hRootRep)
  obtain ⟨a, hCoord⟩ := hyperEquiv_coord_xor_decomp7 hSRootRep
  let shift := toMask a
  have hshift : shift < 128 := by simpa [shift] using toMask_lt a
  have hA : ofMask 7 shift = a := by
    simpa [shift] using ofMask_toMask a
  obtain ⟨k, hTranslated⟩ := sevenTranslationCoord_of_shift j.val shift hj hshift
  have hRepPoints : (sevenRootRepresentativeMasks j.val).map (ofMask 7) = sevenWitness j := by
    simpa using sevenRootRepresentativePoints_eq_witness j.val hj
  have hTranslatedSource :
      ((sevenRootRepresentativeMasks j.val).map (ofMask 7)).map
          (xorPoint (ofMask 7 shift)) = (sevenWitness j).map (xorPoint a) := by
    rw [hRepPoints, hA]
  have hTranslated' : CoordEquiv (sevenWitness j |>.map (xorPoint a)) (sevenWitness k) := by
    rw [← hTranslatedSource]
    exact hTranslated
  exact ⟨k, coordEquiv_trans hCoord hTranslated'⟩

/-- The 64 listed coordinate classes are complete and pairwise distinct among
    maximum acute nine-sets in dimension seven. -/
theorem a384529_7_exact_classification :
    (∀ i : Fin 64, IsAcute (sevenWitness i) ∧ (sevenWitness i).length = 9) ∧
    (∀ i j : Fin 64, i ≠ j → ¬ CoordEquiv (sevenWitness i) (sevenWitness j)) ∧
    (∀ S : List (Point 7), IsAcute S → S.length = 9 →
      ∃ i : Fin 64, CoordEquiv S (sevenWitness i)) ∧
    AcuteUpperBound 7 9 := by
  rcases a384529_7_ge_64_witnesses with ⟨hwitness, hpairwise, hupper⟩
  exact ⟨hwitness, hpairwise,
    fun S hS hlen => acute_nine_coord_witness S hS hlen, hupper⟩

end CubicAcuteSets

end
