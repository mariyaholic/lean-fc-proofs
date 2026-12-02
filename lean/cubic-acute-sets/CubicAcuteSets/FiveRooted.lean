module

public import CubicAcuteSets.FiveWitnesses

@[expose] public section

namespace CubicAcuteSets

def rootedLabels5 : List (List Nat) :=
  [[0, 3, 5, 9, 17, 30],
   [0, 3, 5, 14, 22, 25],
   [0, 3, 6, 10, 18, 29],
   [0, 3, 6, 13, 21, 26],
   [0, 3, 9, 14, 21, 26],
   [0, 3, 10, 13, 22, 25],
   [0, 3, 13, 17, 22, 26],
   [0, 3, 13, 21, 25, 30],
   [0, 3, 14, 18, 21, 25],
   [0, 3, 14, 22, 26, 29],
   [0, 5, 6, 11, 19, 28],
   [0, 5, 6, 12, 20, 27],
   [0, 5, 9, 14, 19, 28],
   [0, 5, 11, 12, 22, 25],
   [0, 5, 11, 17, 22, 28],
   [0, 5, 11, 19, 25, 30],
   [0, 5, 14, 19, 20, 25],
   [0, 5, 14, 22, 27, 28],
   [0, 6, 10, 13, 19, 28],
   [0, 6, 11, 12, 21, 26],
   [0, 6, 11, 18, 21, 28],
   [0, 6, 11, 19, 26, 29],
   [0, 6, 13, 19, 20, 26],
   [0, 6, 13, 21, 27, 28],
   [0, 7, 9, 10, 19, 28],
   [0, 7, 9, 12, 21, 26],
   [0, 7, 9, 17, 26, 28],
   [0, 7, 9, 19, 21, 30],
   [0, 7, 10, 12, 22, 25],
   [0, 7, 10, 18, 25, 28],
   [0, 7, 10, 19, 22, 29],
   [0, 7, 11, 13, 17, 30],
   [0, 7, 11, 14, 18, 29],
   [0, 7, 11, 17, 18, 28],
   [0, 7, 11, 19, 29, 30],
   [0, 7, 12, 20, 25, 26],
   [0, 7, 12, 21, 22, 27],
   [0, 7, 13, 14, 20, 27],
   [0, 7, 13, 17, 20, 26],
   [0, 7, 13, 21, 27, 30],
   [0, 7, 14, 18, 20, 25],
   [0, 7, 14, 22, 27, 29],
   [0, 9, 10, 12, 23, 24],
   [0, 9, 14, 19, 21, 24],
   [0, 9, 14, 23, 26, 28],
   [0, 10, 13, 19, 22, 24],
   [0, 10, 13, 23, 25, 28],
   [0, 11, 12, 21, 22, 24],
   [0, 11, 12, 23, 25, 26],
   [0, 11, 13, 14, 23, 24],
   [0, 11, 13, 17, 22, 24],
   [0, 11, 13, 23, 25, 30],
   [0, 11, 14, 18, 21, 24],
   [0, 11, 14, 23, 26, 29],
   [0, 13, 14, 19, 20, 24],
   [0, 13, 14, 23, 27, 28],
   [0, 15, 17, 18, 20, 24],
   [0, 15, 17, 22, 26, 28],
   [0, 15, 18, 21, 25, 28],
   [0, 15, 19, 20, 25, 26],
   [0, 15, 19, 21, 22, 24],
   [0, 15, 19, 21, 25, 30],
   [0, 15, 19, 22, 26, 29],
   [0, 15, 21, 22, 27, 28],
   [0, 15, 23, 25, 26, 28],
   [0, 15, 23, 27, 29, 30]]

def succ5 (a : Nat) : List Nat := (List.range (31 - a)).map (fun i => a + 1 + i)

def checkRoot5 (b : Nat) : Bool :=
  (succ5 b).all fun c =>
  (succ5 c).all fun d =>
    if isAcuteMaskB 5 [0,b,c,d] then
      (succ5 d).all fun e =>
      (succ5 e).all fun f =>
        !isAcuteMaskB 5 [0,b,c,d,e,f] || decide ([0,b,c,d,e,f] ∈ rootedLabels5)
    else true

theorem checkRoot5_b0 : checkRoot5 0 = true := by decide
theorem checkRoot5_b1 : checkRoot5 1 = true := by decide
theorem checkRoot5_b2 : checkRoot5 2 = true := by decide
theorem checkRoot5_b3 : checkRoot5 3 = true := by decide
theorem checkRoot5_b4 : checkRoot5 4 = true := by decide
theorem checkRoot5_b5 : checkRoot5 5 = true := by decide
theorem checkRoot5_b6 : checkRoot5 6 = true := by decide
theorem checkRoot5_b7 : checkRoot5 7 = true := by decide
theorem checkRoot5_b8 : checkRoot5 8 = true := by decide
theorem checkRoot5_b9 : checkRoot5 9 = true := by decide
theorem checkRoot5_b10 : checkRoot5 10 = true := by decide
theorem checkRoot5_b11 : checkRoot5 11 = true := by decide
theorem checkRoot5_b12 : checkRoot5 12 = true := by decide
theorem checkRoot5_b13 : checkRoot5 13 = true := by decide
theorem checkRoot5_b14 : checkRoot5 14 = true := by decide
theorem checkRoot5_b15 : checkRoot5 15 = true := by decide
theorem checkRoot5_b16 : checkRoot5 16 = true := by decide
theorem checkRoot5_b17 : checkRoot5 17 = true := by decide
theorem checkRoot5_b18 : checkRoot5 18 = true := by decide
theorem checkRoot5_b19 : checkRoot5 19 = true := by decide
theorem checkRoot5_b20 : checkRoot5 20 = true := by decide
theorem checkRoot5_b21 : checkRoot5 21 = true := by decide
theorem checkRoot5_b22 : checkRoot5 22 = true := by decide
theorem checkRoot5_b23 : checkRoot5 23 = true := by decide
theorem checkRoot5_b24 : checkRoot5 24 = true := by decide
theorem checkRoot5_b25 : checkRoot5 25 = true := by decide
theorem checkRoot5_b26 : checkRoot5 26 = true := by decide
theorem checkRoot5_b27 : checkRoot5 27 = true := by decide
theorem checkRoot5_b28 : checkRoot5 28 = true := by decide
theorem checkRoot5_b29 : checkRoot5 29 = true := by decide
theorem checkRoot5_b30 : checkRoot5 30 = true := by decide
theorem checkRoot5_b31 : checkRoot5 31 = true := by decide


theorem allRoot5Checks (b : Fin 32) : checkRoot5 b.val = true := by
  have hcases : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5 ∨ b.val = 6 ∨ b.val = 7 ∨ b.val = 8 ∨ b.val = 9 ∨ b.val = 10 ∨ b.val = 11 ∨ b.val = 12 ∨ b.val = 13 ∨ b.val = 14 ∨ b.val = 15 ∨ b.val = 16 ∨ b.val = 17 ∨ b.val = 18 ∨ b.val = 19 ∨ b.val = 20 ∨ b.val = 21 ∨ b.val = 22 ∨ b.val = 23 ∨ b.val = 24 ∨ b.val = 25 ∨ b.val = 26 ∨ b.val = 27 ∨ b.val = 28 ∨ b.val = 29 ∨ b.val = 30 ∨ b.val = 31 := by have := b.isLt; omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact checkRoot5_b0
  · rw [h]; exact checkRoot5_b1
  · rw [h]; exact checkRoot5_b2
  · rw [h]; exact checkRoot5_b3
  · rw [h]; exact checkRoot5_b4
  · rw [h]; exact checkRoot5_b5
  · rw [h]; exact checkRoot5_b6
  · rw [h]; exact checkRoot5_b7
  · rw [h]; exact checkRoot5_b8
  · rw [h]; exact checkRoot5_b9
  · rw [h]; exact checkRoot5_b10
  · rw [h]; exact checkRoot5_b11
  · rw [h]; exact checkRoot5_b12
  · rw [h]; exact checkRoot5_b13
  · rw [h]; exact checkRoot5_b14
  · rw [h]; exact checkRoot5_b15
  · rw [h]; exact checkRoot5_b16
  · rw [h]; exact checkRoot5_b17
  · rw [h]; exact checkRoot5_b18
  · rw [h]; exact checkRoot5_b19
  · rw [h]; exact checkRoot5_b20
  · rw [h]; exact checkRoot5_b21
  · rw [h]; exact checkRoot5_b22
  · rw [h]; exact checkRoot5_b23
  · rw [h]; exact checkRoot5_b24
  · rw [h]; exact checkRoot5_b25
  · rw [h]; exact checkRoot5_b26
  · rw [h]; exact checkRoot5_b27
  · rw [h]; exact checkRoot5_b28
  · rw [h]; exact checkRoot5_b29
  · rw [h]; exact checkRoot5_b30
  · rw [h]; exact checkRoot5_b31

theorem mem_succ5_iff (x y : Nat) : y ∈ succ5 x ↔ x < y ∧ y < 32 := by
  simp only [succ5, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨hxy, hy⟩
    exact ⟨y - x - 1, by omega, by omega⟩

theorem dimension_five_sorted_root_check (b c d e f : Fin 32)
    (_h0b : 0 < b.val) (hbc : b.val < c.val) (hcd : c.val < d.val)
    (hde : d.val < e.val) (hef : e.val < f.val)
    (hacute : isAcuteMaskB 5 [0,b.val,c.val,d.val,e.val,f.val] = true) :
    [0,b.val,c.val,d.val,e.val,f.val] ∈ rootedLabels5 := by
  have hfull := ((isAcuteMaskB_iff 5 [0,b.val,c.val,d.val,e.val,f.val]).mp hacute).2
  have hsub : [0,b.val,c.val,d.val].Sublist [0,b.val,c.val,d.val,e.val,f.val] := by
    exact List.Sublist.cons_cons 0 (List.Sublist.cons_cons b.val (List.Sublist.cons_cons c.val
      (List.Sublist.cons_cons d.val (List.Sublist.cons e.val (List.Sublist.cons f.val (List.Sublist.refl []))))))
  have hsub' := hsub.map (ofMask 5)
  have hpart := isAcute_subset hfull (hsub'.nodup hfull.1) (fun x hx => hsub'.subset hx)
  have hpartlt : ∀ x ∈ [0,b.val,c.val,d.val], x < 2 ^ 5 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp_all
  have hpartial : isAcuteMaskB 5 [0,b.val,c.val,d.val] = true :=
    (isAcuteMaskB_iff 5 [0,b.val,c.val,d.val]).mpr ⟨hpartlt, hpart⟩
  have hc : c.val ∈ succ5 b.val := (mem_succ5_iff b.val c.val).mpr ⟨hbc,c.isLt⟩
  have hd : d.val ∈ succ5 c.val := (mem_succ5_iff c.val d.val).mpr ⟨hcd,d.isLt⟩
  have he : e.val ∈ succ5 d.val := (mem_succ5_iff d.val e.val).mpr ⟨hde,e.isLt⟩
  have hf : f.val ∈ succ5 e.val := (mem_succ5_iff e.val f.val).mpr ⟨hef,f.isLt⟩
  have hcheck := allRoot5Checks b
  unfold checkRoot5 at hcheck
  have hc' := (List.all_eq_true.mp hcheck) c.val hc
  have hd' := (List.all_eq_true.mp hc') d.val hd
  simp only [hpartial, ↓reduceIte] at hd'
  have he' := (List.all_eq_true.mp hd') e.val he
  have hf' := (List.all_eq_true.mp he') f.val hf
  simpa [hacute] using hf'


theorem dimension_five_sorted_rooted_classification (xs : List Nat) (hsorted : xs.Pairwise (· < ·))
    (hlen : xs.length = 6) (hlt : ∀ x ∈ xs, x < 32) (hzero : 0 ∈ xs)
    (hacute : isAcuteMaskB 5 xs = true) : xs ∈ rootedLabels5 := by
  cases xs with
  | nil => simp at hlen
  | cons a rest =>
    have ha0 : a = 0 := by
      simp only [List.mem_cons] at hzero
      rcases hzero with he | hm
      · exact he.symm
      · have hlt0 : a < 0 := (List.pairwise_cons.mp hsorted).1 0 hm
        omega
    subst a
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
            | nil => simp at hlen
            | cons f rest =>
              cases rest with
              | nil =>
                have hbcdef := (List.pairwise_cons.mp hsorted).2
                have hcdef := (List.pairwise_cons.mp hbcdef).2
                have hdef := (List.pairwise_cons.mp hcdef).2
                have hef := (List.pairwise_cons.mp hdef).2
                have h0b : 0 < b := (List.pairwise_cons.mp hsorted).1 b (by simp)
                have hbc : b < c := (List.pairwise_cons.mp hbcdef).1 c (by simp)
                have hcd : c < d := (List.pairwise_cons.mp hcdef).1 d (by simp)
                have hde : d < e := (List.pairwise_cons.mp hdef).1 e (by simp)
                have hef' : e < f := (List.pairwise_cons.mp hef).1 f (by simp)
                exact dimension_five_sorted_root_check
                  ⟨b, hlt b (by simp)⟩ ⟨c, hlt c (by simp)⟩ ⟨d, hlt d (by simp)⟩
                  ⟨e, hlt e (by simp)⟩ ⟨f, hlt f (by simp)⟩ h0b hbc hcd hde hef' hacute
              | cons g rest => simp at hlen

theorem dimension_five_rooted_labeled_classification (S : List (Point 5))
    (hS : IsAcute S) (hlen : S.length = 6) (hzero : zeroPoint 5 ∈ S) :
    ∃ xs ∈ rootedLabels5, S.Perm (xs.map (ofMask 5)) := by
  let masks := S.map toMask
  let le : Nat → Nat → Bool := fun x y => decide (x ≤ y)
  let sorted := masks.mergeSort le
  have hp : sorted.Perm masks := List.mergeSort_perm masks le
  have hn : masks.Nodup := by
    change (S.map toMask).Pairwise (· ≠ ·)
    apply hS.1.map toMask
    intro a b hab he
    apply hab
    have he' := congrArg (ofMask 5) he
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
  have hsz : sorted.length = 6 := by
    have h := hp.length_eq
    simp only [masks, List.length_map] at h
    omega
  have hz : 0 ∈ sorted := by
    have hzmask : toMask (zeroPoint 5) = 0 := by decide
    apply hp.mem_iff.mpr
    exact List.mem_map.mpr ⟨zeroPoint 5, hzero, hzmask⟩
  have hlt : ∀ x ∈ sorted, x < 2 ^ 5 := by
    intro x hx
    have hm : x ∈ masks := hp.mem_iff.mp hx
    rcases List.mem_map.mp hm with ⟨p, hpS, rfl⟩
    exact toMask_lt p
  have hp' := hp.map (ofMask 5)
  have hrestore : masks.map (ofMask 5) = S := by
    simp [masks, List.map_map, Function.comp_def, ofMask_toMask]
  rw [hrestore] at hp'
  have hsAcute : IsAcute (sorted.map (ofMask 5)) :=
    isAcute_subset hS (hp'.nodup_iff.mpr hS.1) (fun p hm => hp'.mem_iff.mp hm)
  have hb : isAcuteMaskB 5 sorted = true := (isAcuteMaskB_iff 5 sorted).mpr ⟨hlt, hsAcute⟩
  have hm : sorted ∈ rootedLabels5 := dimension_five_sorted_rooted_classification sorted hsort hsz (by simpa using hlt) hz hb
  exact ⟨sorted, hm, hp'.symm⟩

end CubicAcuteSets

end
