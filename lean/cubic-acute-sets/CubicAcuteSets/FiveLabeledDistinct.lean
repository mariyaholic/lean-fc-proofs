module

public import CubicAcuteSets.FiveLabeledChunks

@[expose] public section

namespace CubicAcuteSets

theorem fiveGroup0_sorted : fiveGroup0.all (fun xs => decide (xs.Pairwise (· ≤ ·))) = true := by decide
theorem fiveGroup1_sorted : fiveGroup1.all (fun xs => decide (xs.Pairwise (· ≤ ·))) = true := by decide
theorem fiveGroup2_sorted : fiveGroup2.all (fun xs => decide (xs.Pairwise (· ≤ ·))) = true := by decide
theorem fiveGroup3_sorted : fiveGroup3.all (fun xs => decide (xs.Pairwise (· ≤ ·))) = true := by decide
theorem fiveGroup4_sorted : fiveGroup4.all (fun xs => decide (xs.Pairwise (· ≤ ·))) = true := by decide
theorem fiveGroup5_sorted : fiveGroup5.all (fun xs => decide (xs.Pairwise (· ≤ ·))) = true := by decide
theorem fiveGroup6_sorted : fiveGroup6.all (fun xs => decide (xs.Pairwise (· ≤ ·))) = true := by decide
theorem fiveGroup7_sorted : fiveGroup7.all (fun xs => decide (xs.Pairwise (· ≤ ·))) = true := by decide

theorem fiveLabeled_sorted_check :
    fiveLabeled.all (fun xs => decide (xs.Pairwise (· ≤ ·))) = true := by
  simp only [fiveLabeled, List.all_append, Bool.and_eq_true, fiveGroup0_sorted, fiveGroup1_sorted, fiveGroup2_sorted, fiveGroup3_sorted, fiveGroup4_sorted, fiveGroup5_sorted, fiveGroup6_sorted, fiveGroup7_sorted, true_and]

theorem fiveLabeled_sorted (xs : List Nat) (hx : xs ∈ fiveLabeled) : xs.Pairwise (· ≤ ·) := by
  have h := (List.all_eq_true.mp fiveLabeled_sorted_check) xs hx
  simpa using h

theorem fiveLabeled_valid (xs : List Nat) (hx : xs ∈ fiveLabeled) :
    isAcuteMaskB 5 xs = true ∧ xs.length = 6 := by
  have h := (List.all_eq_true.mp fiveLabeled_valid_check) xs hx
  simpa using h

theorem fiveLabeled_restore_mask (xs : List Nat) (hx : xs ∈ fiveLabeled) :
    (xs.map (ofMask 5)).map toMask = xs := by
  have hxlt : ∀ x ∈ xs, x < 2 ^ 5 := ((isAcuteMaskB_iff 5 xs).mp (fiveLabeled_valid xs hx).1).1
  rw [List.map_map]
  have he : xs.map (fun x => toMask (ofMask 5 x)) = xs.map id := by
    apply List.map_congr_left
    intro x hxmem
    exact toMask_ofMask (hxlt x hxmem)
  simpa [Function.comp_def] using he

theorem fiveLabeled_points_nonperm :
    (fiveLabeled.map (fun xs => xs.map (ofMask 5))).Pairwise (fun xs ys => ¬ xs.Perm ys) := by
  apply List.pairwise_map.mpr
  apply fiveLabeled_nodup.imp_of_mem
  intro xs ys hxs hys hne hpoints
  have hm := hpoints.map toMask
  rw [fiveLabeled_restore_mask xs hxs, fiveLabeled_restore_mask ys hys] at hm
  have he : xs = ys := List.Perm.eq_of_pairwise
    (fun a b _ _ hab hba => Nat.le_antisymm hab hba)
    (fiveLabeled_sorted xs hxs) (fiveLabeled_sorted ys hys) hm
  exact hne he


end CubicAcuteSets

end
