module

public import CubicAcuteSets.SixLabeledCoverage

@[expose] public section

namespace CubicAcuteSets

theorem sixLabeledMaskTable_row_props (xs : List Nat)
    (hx : xs ∈ sixLabeledMaskTable) :
    xs.length = 8 ∧ xs.Nodup ∧ (∀ x ∈ xs, x < 64) ∧
      xs.Pairwise (fun a b => a < b) := by
  rcases List.mem_flatten.mp hx with ⟨chunk, hchunk, hx⟩
  have hchunks := (List.all_eq_true.mp sixLabeledChunks_checked) chunk hchunk
  have hrow := (List.all_eq_true.mp hchunks) xs hx
  unfold sixLabeledMaskSetOK at hrow
  simp only [Bool.and_eq_true] at hrow
  exact decide_eq_true_eq.mp hrow.1

theorem sixLabeledMaskTable_sorted (xs : List Nat)
    (hx : xs ∈ sixLabeledMaskTable) : xs.Pairwise (· ≤ ·) := by
  exact (sixLabeledMaskTable_row_props xs hx).2.2.2.imp
    (fun hab => Nat.le_of_lt hab)

theorem sixLabeledMaskTable_restore_mask (xs : List Nat)
    (hx : xs ∈ sixLabeledMaskTable) :
    (xs.map (ofMask 6)).map toMask = xs := by
  have hlt := (sixLabeledMaskTable_row_props xs hx).2.2.1
  rw [List.map_map]
  have he : xs.map (fun x => toMask (ofMask 6 x)) = xs.map id := by
    apply List.map_congr_left
    intro x hxmem
    exact toMask_ofMask (hlt x hxmem)
  simpa [Function.comp_def] using he

theorem sixLabeledPoints_pairwise_nonperm :
    (sixLabeledMaskTable.map (fun xs => xs.map (ofMask 6))).Pairwise
      (fun xs ys => ¬ xs.Perm ys) := by
  apply List.pairwise_map.mpr
  apply sixLabeledMaskTable_nodup.imp_of_mem
  intro xs ys hxs hys hne hpoints
  have hm := hpoints.map toMask
  rw [sixLabeledMaskTable_restore_mask xs hxs,
    sixLabeledMaskTable_restore_mask ys hys] at hm
  have he : xs = ys := List.Perm.eq_of_pairwise
    (fun a b _ _ hab hba => Nat.le_antisymm hab hba)
    (sixLabeledMaskTable_sorted xs hxs)
    (sixLabeledMaskTable_sorted ys hys) hm
  exact hne he

/- The table has 240 distinct unordered point sets, and every acute 8-set is
   represented by one of them up to list permutation. -/
theorem sixLabeled_240_distinct_sets_exact :
    sixLabeledMaskTable.length = 240 ∧
    sixLabeledMaskTable.Nodup ∧
    (∀ xs ∈ sixLabeledMaskTable,
      IsAcute (xs.map (ofMask 6)) ∧ xs.length = 8) ∧
    (sixLabeledMaskTable.map (fun xs => xs.map (ofMask 6))).Pairwise
      (fun xs ys => ¬ xs.Perm ys) ∧
    (∀ S : List (Point 6), IsAcute S → S.length = 8 →
      ∃ xs ∈ sixLabeledMaskTable, (S.map toMask).Perm xs) := by
  exact ⟨sixLabeledMaskTable_length, sixLabeledMaskTable_nodup,
    (fun xs hx => (sixLabeledMaskTable_member_ok xs hx).symm),
    sixLabeledPoints_pairwise_nonperm,
    fun S hS hlen => sixLabeled_maximum_coverage hS hlen⟩

end CubicAcuteSets

end
