module

public import CubicAcuteSets.FourWitnesses

@[expose] public section

namespace CubicAcuteSets

def fourLabeled : List (List Nat) :=
  [[0,3,5,9,14], [0,3,6,10,13], [0,5,6,11,12], [0,7,9,10,12],
   [0,7,11,13,14], [1,2,4,8,15], [1,2,7,11,12], [1,4,7,10,13],
   [1,6,8,11,13], [1,6,10,12,15], [2,4,7,9,14], [2,5,8,11,14],
   [2,5,9,12,15], [3,4,8,13,14], [3,4,9,10,15], [3,5,6,8,15]]

def successors (a : Nat) : List Nat := (List.range (15 - a)).map (fun i => a + 1 + i)

def sortedFiveStartingAt (a b c : Nat) : List (List Nat) :=
  (successors c).flatMap fun d =>
  (successors d).map fun e => [a,b,c,d,e]

def classifySortedAt (a b c : Nat) : Bool :=
  (sortedFiveStartingAt a b c).all fun xs => !isAcuteMaskB 4 xs || decide (xs ∈ fourLabeled)

theorem prefix_0 : ∀ b c : Fin 16, 0 < b.val → b.val < c.val → classifySortedAt 0 b.val c.val = true := by decide
theorem prefix_1 : ∀ b c : Fin 16, 1 < b.val → b.val < c.val → classifySortedAt 1 b.val c.val = true := by decide
theorem prefix_2 : ∀ b c : Fin 16, 2 < b.val → b.val < c.val → classifySortedAt 2 b.val c.val = true := by decide
theorem prefix_3 : ∀ b c : Fin 16, 3 < b.val → b.val < c.val → classifySortedAt 3 b.val c.val = true := by decide
theorem prefix_4 : ∀ b c : Fin 16, 4 < b.val → b.val < c.val → classifySortedAt 4 b.val c.val = true := by decide
theorem prefix_5 : ∀ b c : Fin 16, 5 < b.val → b.val < c.val → classifySortedAt 5 b.val c.val = true := by decide
theorem prefix_6 : ∀ b c : Fin 16, 6 < b.val → b.val < c.val → classifySortedAt 6 b.val c.val = true := by decide
theorem prefix_7 : ∀ b c : Fin 16, 7 < b.val → b.val < c.val → classifySortedAt 7 b.val c.val = true := by decide
theorem prefix_8 : ∀ b c : Fin 16, 8 < b.val → b.val < c.val → classifySortedAt 8 b.val c.val = true := by decide
theorem prefix_9 : ∀ b c : Fin 16, 9 < b.val → b.val < c.val → classifySortedAt 9 b.val c.val = true := by decide
theorem prefix_10 : ∀ b c : Fin 16, 10 < b.val → b.val < c.val → classifySortedAt 10 b.val c.val = true := by decide
theorem prefix_11 : ∀ b c : Fin 16, 11 < b.val → b.val < c.val → classifySortedAt 11 b.val c.val = true := by decide
theorem prefix_12 : ∀ b c : Fin 16, 12 < b.val → b.val < c.val → classifySortedAt 12 b.val c.val = true := by decide
theorem prefix_13 : ∀ b c : Fin 16, 13 < b.val → b.val < c.val → classifySortedAt 13 b.val c.val = true := by decide
theorem prefix_14 : ∀ b c : Fin 16, 14 < b.val → b.val < c.val → classifySortedAt 14 b.val c.val = true := by decide
theorem prefix_15 : ∀ b c : Fin 16, 15 < b.val → b.val < c.val → classifySortedAt 15 b.val c.val = true := by decide

theorem all_prefixes (a b c : Fin 16) (hab : a.val < b.val) (hbc : b.val < c.val) :
    classifySortedAt a.val b.val c.val = true := by
  have hcases : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 ∨ a.val = 7 ∨ a.val = 8 ∨ a.val = 9 ∨ a.val = 10 ∨ a.val = 11 ∨ a.val = 12 ∨ a.val = 13 ∨ a.val = 14 ∨ a.val = 15 := by have := a.isLt; omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hab ⊢ <;> first | exact prefix_0 b c hab hbc | exact prefix_1 b c hab hbc | exact prefix_2 b c hab hbc | exact prefix_3 b c hab hbc | exact prefix_4 b c hab hbc | exact prefix_5 b c hab hbc | exact prefix_6 b c hab hbc | exact prefix_7 b c hab hbc | exact prefix_8 b c hab hbc | exact prefix_9 b c hab hbc | exact prefix_10 b c hab hbc | exact prefix_11 b c hab hbc | exact prefix_12 b c hab hbc | exact prefix_13 b c hab hbc | exact prefix_14 b c hab hbc | exact prefix_15 b c hab hbc


theorem mem_successors_iff (x y : Nat) : y ∈ successors x ↔ x < y ∧ y < 16 := by
  simp only [successors, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨hxy, hy⟩
    exact ⟨y - x - 1, by omega, by omega⟩

theorem dimension_four_sorted_check (a b c d e : Fin 16)
    (hab : a.val < b.val) (hbc : b.val < c.val) (hcd : c.val < d.val) (hde : d.val < e.val)
    (hacute : isAcuteMaskB 4 [a.val,b.val,c.val,d.val,e.val] = true) :
    [a.val,b.val,c.val,d.val,e.val] ∈ fourLabeled := by
  have hd : d.val ∈ successors c.val := (mem_successors_iff c.val d.val).mpr ⟨hcd, d.isLt⟩
  have he : e.val ∈ successors d.val := (mem_successors_iff d.val e.val).mpr ⟨hde, e.isLt⟩
  have hm : [a.val,b.val,c.val,d.val,e.val] ∈ sortedFiveStartingAt a.val b.val c.val := by
    simp only [sortedFiveStartingAt, List.mem_flatMap, List.mem_map]
    exact ⟨d.val, hd, e.val, he, rfl⟩
  have hcheck := (List.all_eq_true.mp (all_prefixes a b c hab hbc)) _ hm
  simp [hacute] at hcheck
  exact hcheck


theorem sorted_five_classified (xs : List Nat) (hsorted : xs.Pairwise (· < ·))
    (hlen : xs.length = 5) (hlt : ∀ x ∈ xs, x < 16)
    (hacute : isAcuteMaskB 4 xs = true) : xs ∈ fourLabeled := by
  cases xs with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil => simp at hlen
    | cons b rest =>
      cases rest with
      | nil => simp at hlen
      | cons c rest =>
        cases rest with
        | nil => simp at hlen
        | cons d rest =>
          cases rest with
          | nil => simp at hlen
          | cons e rest =>
            cases rest with
            | nil =>
              have hbcde := (List.pairwise_cons.mp hsorted).2
              have hcde := (List.pairwise_cons.mp hbcde).2
              have hde := (List.pairwise_cons.mp hcde).2
              have hab : a < b := (List.pairwise_cons.mp hsorted).1 b (by simp)
              have hbc : b < c := (List.pairwise_cons.mp hbcde).1 c (by simp)
              have hcd : c < d := (List.pairwise_cons.mp hcde).1 d (by simp)
              have hde' : d < e := (List.pairwise_cons.mp hde).1 e (by simp)
              exact dimension_four_sorted_check
                ⟨a, hlt a (by simp)⟩ ⟨b, hlt b (by simp)⟩ ⟨c, hlt c (by simp)⟩
                ⟨d, hlt d (by simp)⟩ ⟨e, hlt e (by simp)⟩ hab hbc hcd hde' hacute
            | cons f rest => simp at hlen


theorem dimension_four_labeled_classification (S : List (Point 4))
    (hS : IsAcute S) (hlen : S.length = 5) :
    ∃ xs ∈ fourLabeled, S.Perm (xs.map (ofMask 4)) := by
  let masks := S.map toMask
  let le : Nat → Nat → Bool := fun x y => decide (x ≤ y)
  let sorted := masks.mergeSort le
  have hp : sorted.Perm masks := List.mergeSort_perm masks le
  have hn : masks.Nodup := by
    change (S.map toMask).Pairwise (· ≠ ·)
    apply hS.1.map toMask
    intro a b hab he
    apply hab
    have he' := congrArg (ofMask 4) he
    simpa [ofMask_toMask] using he'
  have hsnd : sorted.Nodup := hp.nodup_iff.mpr hn
  have htrans : ∀ a b c : Nat, le a b = true → le b c = true → le a c = true := by
    intro a b c hab hbc
    simp only [le, decide_eq_true_eq] at *
    omega
  have htotal : ∀ a b : Nat, (le a b || le b a) = true := by
    intro a b
    simp only [le, Bool.or_eq_true_iff, decide_eq_true_eq]
    omega
  have hle : sorted.Pairwise (fun a b => a ≤ b) := by
    have h := List.pairwise_mergeSort htrans htotal masks
    simpa [sorted, le] using h
  have hsort : sorted.Pairwise (· < ·) := by
    apply (hle.and hsnd).imp
    intro a b hab
    omega
  have hsz : sorted.length = 5 := by
    have h := hp.length_eq
    simp only [masks, List.length_map] at h
    omega
  have hlt : ∀ x ∈ sorted, x < 2 ^ 4 := by
    intro x hx
    have hm : x ∈ masks := hp.mem_iff.mp hx
    rcases List.mem_map.mp hm with ⟨p, hpS, rfl⟩
    exact toMask_lt p
  have hp' := hp.map (ofMask 4)
  have hrestore : masks.map (ofMask 4) = S := by
    simp [masks, List.map_map, Function.comp_def, ofMask_toMask]
  rw [hrestore] at hp'
  have hsAcute : IsAcute (sorted.map (ofMask 4)) :=
    isAcute_subset hS (hp'.nodup_iff.mpr hS.1) (fun p hm => hp'.mem_iff.mp hm)
  have hb : isAcuteMaskB 4 sorted = true := (isAcuteMaskB_iff 4 sorted).mpr ⟨hlt, hsAcute⟩
  have hm : sorted ∈ fourLabeled := sorted_five_classified sorted hsort hsz (by simpa using hlt) hb
  exact ⟨sorted, hm, hp'.symm⟩


def coordKey (k : Nat) : CoordPerm 4 :=
  permOfKey (fun i => k / (4 ^ i.val) % 4)

theorem example_candidate_matches :
    (([0, 3, 6, 10, 13].map (ofMask 4)).map (permPoint (coordKey 225))).Perm (fourWitness 1) := by decide

theorem candidate_matches_0 :
    (([0, 3, 5, 9, 14].map (ofMask 4)).map (permPoint (coordKey 228))).Perm (fourWitness 1) := by decide

theorem candidate_matches_1 :
    (([0, 3, 6, 10, 13].map (ofMask 4)).map (permPoint (coordKey 225))).Perm (fourWitness 1) := by decide

theorem candidate_matches_2 :
    (([0, 5, 6, 11, 12].map (ofMask 4)).map (permPoint (coordKey 201))).Perm (fourWitness 1) := by decide

theorem candidate_matches_3 :
    (([0, 7, 9, 10, 12].map (ofMask 4)).map (permPoint (coordKey 57))).Perm (fourWitness 1) := by decide

theorem candidate_matches_4 :
    (([0, 7, 11, 13, 14].map (ofMask 4)).map (permPoint (coordKey 228))).Perm (fourWitness 4) := by decide

theorem candidate_matches_5 :
    (([1, 2, 4, 8, 15].map (ofMask 4)).map (permPoint (coordKey 228))).Perm (fourWitness 0) := by decide

theorem candidate_matches_6 :
    (([1, 2, 7, 11, 12].map (ofMask 4)).map (permPoint (coordKey 228))).Perm (fourWitness 2) := by decide

theorem candidate_matches_7 :
    (([1, 4, 7, 10, 13].map (ofMask 4)).map (permPoint (coordKey 216))).Perm (fourWitness 2) := by decide

theorem candidate_matches_8 :
    (([1, 6, 8, 11, 13].map (ofMask 4)).map (permPoint (coordKey 120))).Perm (fourWitness 2) := by decide

theorem candidate_matches_9 :
    (([1, 6, 10, 12, 15].map (ofMask 4)).map (permPoint (coordKey 228))).Perm (fourWitness 3) := by decide

theorem candidate_matches_10 :
    (([2, 4, 7, 9, 14].map (ofMask 4)).map (permPoint (coordKey 210))).Perm (fourWitness 2) := by decide

theorem candidate_matches_11 :
    (([2, 5, 8, 11, 14].map (ofMask 4)).map (permPoint (coordKey 114))).Perm (fourWitness 2) := by decide

theorem candidate_matches_12 :
    (([2, 5, 9, 12, 15].map (ofMask 4)).map (permPoint (coordKey 225))).Perm (fourWitness 3) := by decide

theorem candidate_matches_13 :
    (([3, 4, 8, 13, 14].map (ofMask 4)).map (permPoint (coordKey 78))).Perm (fourWitness 2) := by decide

theorem candidate_matches_14 :
    (([3, 4, 9, 10, 15].map (ofMask 4)).map (permPoint (coordKey 201))).Perm (fourWitness 3) := by decide

theorem candidate_matches_15 :
    (([3, 5, 6, 8, 15].map (ofMask 4)).map (permPoint (coordKey 57))).Perm (fourWitness 3) := by decide

theorem fourLabeled_matches (xs : List Nat) (hx : xs ∈ fourLabeled) :
    ∃ i : Nat, i < 5 ∧ CoordEquiv (xs.map (ofMask 4)) (fourWitness i) := by
  simp only [fourLabeled, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨1, by decide, ⟨coordKey 228, candidate_matches_0⟩⟩ | exact ⟨1, by decide, ⟨coordKey 225, candidate_matches_1⟩⟩ | exact ⟨1, by decide, ⟨coordKey 201, candidate_matches_2⟩⟩ | exact ⟨1, by decide, ⟨coordKey 57, candidate_matches_3⟩⟩ | exact ⟨4, by decide, ⟨coordKey 228, candidate_matches_4⟩⟩ | exact ⟨0, by decide, ⟨coordKey 228, candidate_matches_5⟩⟩ | exact ⟨2, by decide, ⟨coordKey 228, candidate_matches_6⟩⟩ | exact ⟨2, by decide, ⟨coordKey 216, candidate_matches_7⟩⟩ | exact ⟨2, by decide, ⟨coordKey 120, candidate_matches_8⟩⟩ | exact ⟨3, by decide, ⟨coordKey 228, candidate_matches_9⟩⟩ | exact ⟨2, by decide, ⟨coordKey 210, candidate_matches_10⟩⟩ | exact ⟨2, by decide, ⟨coordKey 114, candidate_matches_11⟩⟩ | exact ⟨3, by decide, ⟨coordKey 225, candidate_matches_12⟩⟩ | exact ⟨2, by decide, ⟨coordKey 78, candidate_matches_13⟩⟩ | exact ⟨3, by decide, ⟨coordKey 201, candidate_matches_14⟩⟩ | exact ⟨3, by decide, ⟨coordKey 57, candidate_matches_15⟩⟩

theorem dimension_four_coord_classification (S : List (Point 4))
    (hS : IsAcute S) (hlen : S.length = 5) :
    ∃ i : Nat, i < 5 ∧ CoordEquiv S (fourWitness i) := by
  rcases dimension_four_labeled_classification S hS hlen with ⟨xs, hxs, hp⟩
  rcases fourLabeled_matches xs hxs with ⟨i, hi, hc⟩
  have hpC : CoordEquiv S (xs.map (ofMask 4)) := by
    refine ⟨coordId 4, ?_⟩
    have hf : permPoint (coordId 4) = id := by
      funext p i
      rfl
    rw [hf, List.map_id]
    exact hp
  exact ⟨i, hi, coordEquiv_trans hpC hc⟩

theorem dimension_four_five_coordinate_classes :
    AcuteUpperBound 4 5 ∧
    (∀ i < 5, IsAcute (fourWitness i) ∧ (fourWitness i).length = 5) ∧
    (∀ i < 5, ∀ j < 5, i ≠ j → ¬ CoordEquiv (fourWitness i) (fourWitness j)) ∧
    (∀ S : List (Point 4), IsAcute S → S.length = 5 →
      ∃ i : Nat, i < 5 ∧ CoordEquiv S (fourWitness i)) := by
  refine ⟨acuteUpperBound_4, a384529_4_ge_5_witnesses.1,
    a384529_4_ge_5_witnesses.2.1, ?_⟩
  exact dimension_four_coord_classification

end CubicAcuteSets

end
