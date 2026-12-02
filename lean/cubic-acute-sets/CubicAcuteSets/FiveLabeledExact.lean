module

public import CubicAcuteSets.FiveLabeledCoverage
public import CubicAcuteSets.FiveLabeledDistinct

@[expose] public section

namespace CubicAcuteSets

theorem coverage_perm_insertByKey {α : Type} (key : α → Nat) (x : α) :
    ∀ ys : List α, (insertByKey key x ys).Perm (x :: ys)
  | [] => List.Perm.refl _
  | y :: ys => by
    simp only [insertByKey]
    split
    · exact List.Perm.refl _
    · have ih := coverage_perm_insertByKey key x ys
      exact List.Perm.trans (.cons y ih) (.swap x y ys)

theorem coverage_perm_sortByKey {α : Type} (key : α → Nat) :
    ∀ xs : List α, (sortByKey key xs).Perm xs
  | [] => List.Perm.refl _
  | x :: xs => by
    simp only [sortByKey]
    exact List.Perm.trans (coverage_perm_insertByKey key x (sortByKey key xs))
      (.cons x (coverage_perm_sortByKey key xs))

theorem rootedLabels5_bounded :
    rootedLabels5.all (fun xs => xs.all (fun x => decide (x < 32))) = true := by decide

theorem dimension_five_labeled_classification (S : List (Point 5))
    (hS : IsAcute S) (hlen : S.length = 6) :
    ∃ xs ∈ fiveLabeled, S.Perm (xs.map (ofMask 5)) := by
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
  have hrestore : T.map (xorPoint a) = S := by
    simp [T, List.map_map, Function.comp_def, xorPoint_invol]
  have hp' := hp.map (xorPoint a)
  rw [hrestore] at hp'
  have hboundCheck := (List.all_eq_true.mp rootedLabels5_bounded) xs hxs
  have hxlt : ∀ x ∈ xs, x < 2 ^ 5 := by
    intro x hx
    have h := (List.all_eq_true.mp hboundCheck) x hx
    simpa using h
  have hv : toMask a < 32 := by simpa using toMask_lt a
  have hc := (List.all_eq_true.mp (all_rootedLabels_covered xs hxs)) (toMask a) (List.mem_range.mpr hv)
  have hl : translatedSorted5 xs (toMask a) ∈ fiveLabeled := by
    simpa [rootLabelCoverage] using hc
  have hmap : ((xs.map (ofMask 5)).map (xorPoint a)) =
      ((xs.map (fun x => toMask a ^^^ x)).map (ofMask 5)) := by
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro x hx
    calc
      xorPoint a (ofMask 5 x) = ofMask 5 (toMask (xorPoint a (ofMask 5 x))) :=
        (ofMask_toMask _).symm
      _ = ofMask 5 (toMask a ^^^ x) := by rw [toMask_xorPoint, toMask_ofMask (hxlt x hx)]
  rw [hmap] at hp'
  have hsort := (coverage_perm_sortByKey id (xs.map (fun x => toMask a ^^^ x))).map (ofMask 5)
  change (translatedSorted5 xs (toMask a)).map (ofMask 5) |>.Perm
    ((xs.map (fun x => toMask a ^^^ x)).map (ofMask 5)) at hsort
  exact ⟨translatedSorted5 xs (toMask a), hl, hp'.trans hsort.symm⟩

/-- Exactly 352 labeled maximum sets, presented as distinct point-order classes. -/
theorem dimension_five_352_labeled_sets :
    AcuteUpperBound 5 6 ∧ fiveLabeled.length = 352 ∧
    (∀ xs ∈ fiveLabeled, IsAcute (xs.map (ofMask 5)) ∧ xs.length = 6) ∧
    (fiveLabeled.map (fun xs => xs.map (ofMask 5))).Pairwise (fun xs ys => ¬ xs.Perm ys) ∧
    (∀ S : List (Point 5), IsAcute S → S.length = 6 →
      ∃ xs ∈ fiveLabeled, S.Perm (xs.map (ofMask 5))) := by
  refine ⟨acuteUpperBound_5, fiveLabeled_count, ?_, fiveLabeled_points_nonperm,
    dimension_five_labeled_classification⟩
  intro xs hx
  have hv := fiveLabeled_valid xs hx
  exact ⟨((isAcuteMaskB_iff 5 xs).mp hv.1).2, hv.2⟩

end CubicAcuteSets

end
