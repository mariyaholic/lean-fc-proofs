module

public import CubicAcuteSets.FourExact

@[expose] public section

namespace CubicAcuteSets

theorem fourLabeled_valid_check :
    fourLabeled.all (fun xs => isAcuteMaskB 4 xs && decide (xs.length = 5)) = true := by decide

theorem fourLabeled_valid (xs : List Nat) (hx : xs ∈ fourLabeled) :
    isAcuteMaskB 4 xs = true ∧ xs.length = 5 := by
  have h := (List.all_eq_true.mp fourLabeled_valid_check) xs hx
  simpa using h

theorem fourLabeled_count : fourLabeled.length = 16 := by decide

theorem fourLabeled_mask_nonperm :
    fourLabeled.Pairwise (fun xs ys => ¬ xs.Perm ys) := by decide

theorem fourLabeled_restore_mask (xs : List Nat) (hx : xs ∈ fourLabeled) :
    (xs.map (ofMask 4)).map toMask = xs := by
  have hxlt : ∀ x ∈ xs, x < 2 ^ 4 := ((isAcuteMaskB_iff 4 xs).mp (fourLabeled_valid xs hx).1).1
  rw [List.map_map]
  have he : xs.map (fun x => toMask (ofMask 4 x)) = xs.map id := by
    apply List.map_congr_left
    intro x hxmem
    exact toMask_ofMask (hxlt x hxmem)
  simpa [Function.comp_def] using he

theorem fourLabeled_points_nonperm :
    (fourLabeled.map (fun xs => xs.map (ofMask 4))).Pairwise (fun xs ys => ¬ xs.Perm ys) := by
  apply List.pairwise_map.mpr
  apply fourLabeled_mask_nonperm.imp_of_mem
  intro xs ys hxs hys hnot hpoints
  have hm := hpoints.map toMask
  rw [fourLabeled_restore_mask xs hxs, fourLabeled_restore_mask ys hys] at hm
  exact hnot hm

/-- Sixteen mutually distinct labeled maximum sets and a complete classification. -/
theorem dimension_four_sixteen_labeled_sets :
    fourLabeled.length = 16 ∧
    (∀ xs ∈ fourLabeled, IsAcute (xs.map (ofMask 4)) ∧ xs.length = 5) ∧
    (fourLabeled.map (fun xs => xs.map (ofMask 4))).Pairwise (fun xs ys => ¬ xs.Perm ys) ∧
    (∀ S : List (Point 4), IsAcute S → S.length = 5 →
      ∃ xs ∈ fourLabeled, S.Perm (xs.map (ofMask 4))) := by
  refine ⟨fourLabeled_count, ?_, fourLabeled_points_nonperm, dimension_four_labeled_classification⟩
  intro xs hx
  have hv := fourLabeled_valid xs hx
  exact ⟨((isAcuteMaskB_iff 4 xs).mp hv.1).2, hv.2⟩


end CubicAcuteSets

end
