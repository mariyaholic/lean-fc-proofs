module

public import CubicAcuteSets.SixRootCompletion
public import CubicAcuteSets.Isomorphism
public import CubicAcuteSets.SixRootExtraction

@[expose] public section

namespace CubicAcuteSets

private theorem perm_move_head_append {α : Type} (x : α) : ∀ xs ys : List α,
    (x :: (xs ++ ys)).Perm (xs ++ (x :: ys))
  | [], ys => by simp
  | a :: xs, ys => by
    simpa using (List.Perm.trans
      (List.Perm.swap a x (xs ++ ys))
      (List.Perm.cons a (perm_move_head_append x xs ys)))

private theorem filter_partition_perm {α : Type} (p : α → Bool) : ∀ xs : List α,
    xs.Perm (xs.filter p ++ xs.filter (fun x => !p x))
  | [] => by simp
  | x :: xs => by
    have ih := filter_partition_perm p xs
    cases hp : p x with
    | true =>
      simpa [hp] using List.Perm.cons x ih
    | false =>
      simpa [hp] using List.Perm.trans (List.Perm.cons x ih)
        (perm_move_head_append x (xs.filter p) (xs.filter (fun y => !p y)))

private theorem perm_of_nodup_mem {α : Type} [BEq α] [LawfulBEq α]
    {xs ys : List α} (hxs : xs.Nodup) (hys : ys.Nodup)
    (hm : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro a
  rw [hxs.count, hys.count]
  simp [hm a]

private theorem nodup_map_inj {α β : Type} (f : α → β)
    (hf : ∀ {x y}, f x = f y → x = y) : ∀ {xs : List α},
    xs.Nodup → (xs.map f).Nodup
  | [], _ => by simp
  | x :: xs, h => by
    change (f x :: xs.map f).Nodup
    rw [List.nodup_cons] at h ⊢
    refine ⟨?_, nodup_map_inj f hf h.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
    have hyx : y = x := hf heq
    exact h.1 (by simpa [hyx] using hy)

private theorem sublist_mem_chooseNat {xs ys : List Nat} (h : xs.Sublist ys) :
    xs ∈ chooseNat xs.length ys := by
  induction h with
  | slnil => simp [chooseNat]
  | @cons l₁ l₂ a h ih =>
    cases l₁ with
    | nil => simp [chooseNat]
    | cons b rest =>
      simp only [List.length_cons, chooseNat, List.mem_append]
      exact Or.inr ih
  | @cons_cons l₁ l₂ a h ih =>
    simp only [List.length_cons, chooseNat, List.mem_append]
    exact Or.inl (List.mem_map.mpr ⟨l₁, ih, rfl⟩)

private theorem toMask_injective {x y : Point 6} (h : toMask x = toMask y) : x = y := by
  have hm := congrArg (ofMask 6) h
  rw [ofMask_toMask, ofMask_toMask] at hm
  exact hm

theorem exists_root6_classified_completion {S : List (Point 6)}
    (hS : IsAcute S) (hlen : S.length = 8) :
    ∃ (r : Root6) (S' : List (Point 6)) (tail chosen : List Nat),
      r ∈ root6Params ∧ IsAcute S' ∧ S'.length = 8 ∧ HyperEquiv S S' ∧
      tail.length = 4 ∧ tail.Nodup ∧ (∀ m ∈ tail, m ∈ root6Pool r) ∧
      tail.Perm chosen ∧ chosen.Sublist (root6Pool r) ∧
      chosen ∈ chooseNat 4 (root6Pool r) ∧
      isAcuteMaskB 6 (root6Base r ++ chosen) = true ∧
      (root6Base r ++ chosen).Perm [0, 7, 25, 30, 42, 45, 51, 52] ∧
      ((root6Base r ++ tail).map (ofMask 6)).Perm S' := by
  rcases exists_root6Params_normalized hS (by omega) with
    ⟨d, p, q, r0, r1, r2, r3, hr, S', hS', hlen', hHyper,
      hz, ha, hb, hc, hpred, hcompat⟩
  let r : Root6 := { d := d, p := p, q := q, r0 := r0, r1 := r1, r2 := r2, r3 := r3 }
  let anchor := root6AnchorPoints r
  let anchorPred : Point 6 → Bool := fun x => decide (x ∈ anchor)
  let restPred : Point 6 → Bool := fun x => !anchorPred x
  let anchorFilter := S'.filter anchorPred
  let restFilter := S'.filter restPred
  let tail := restFilter.map toMask
  let chosen := (root6Pool r).filter (fun m => decide (m ∈ tail))
  have hr' : r ∈ root6Params := by simpa [r] using hr
  have hAnchorSubS : ∀ x, x ∈ anchor → x ∈ S' := by
    intro x hx
    simp only [anchor, root6AnchorPoints, r, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h0 | ha' | hb' | hc'
    · simpa [h0] using hz
    · simpa [ha'] using ha
    · simpa [hb'] using hb
    · simpa [hc'] using hc
  have hMemEq : ∀ x, x ∈ anchor ↔ x ∈ anchorFilter := by
    intro x
    constructor
    · intro hx
      apply List.mem_filter.mpr
      exact ⟨hAnchorSubS x hx, by simp [anchorPred, hx]⟩
    · intro hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
  have hAnchorNodup := (root6AnchorFacts hr').1
  have hAnchorFilterNodup : anchorFilter.Nodup :=
    List.Sublist.nodup List.filter_sublist hS'.1
  have hAnchorPerm : anchor.Perm anchorFilter :=
    perm_of_nodup_mem hAnchorNodup hAnchorFilterNodup hMemEq
  have hAnchorMap : anchor.map toMask = root6Base r := by
    simpa [anchor] using root6AnchorPoints_map_toMask hr'
  have hAnchorMapPerm : (anchorFilter.map toMask).Perm (root6Base r) := by
    exact (hAnchorPerm.map toMask).symm.trans (List.Perm.of_eq hAnchorMap)
  have hPartPerm : S'.Perm (anchorFilter ++ restFilter) := by
    simpa [anchorFilter, restFilter] using filter_partition_perm anchorPred S'
  have hMaskPerm : (S'.map toMask).Perm (root6Base r ++ tail) := by
    have h1 : (S'.map toMask).Perm (anchorFilter.map toMask ++ tail) := by
      simpa [anchorFilter, restFilter, tail, List.map_append] using hPartPerm.map toMask
    exact h1.trans (hAnchorMapPerm.append_right tail)
  have hRestFilterNodup : restFilter.Nodup :=
    List.Sublist.nodup List.filter_sublist hS'.1
  have hTailNodup : tail.Nodup := by
    exact nodup_map_inj toMask toMask_injective hRestFilterNodup
  have hAnchorFilterLen : anchorFilter.length = 4 := by
    have h := hAnchorPerm.length_eq
    rw [root6AnchorPoints_length] at h
    exact h.symm
  have hRestFilterLen : restFilter.length = 4 := by
    have hsum : S'.length = List.countP anchorPred S' +
        List.countP (fun a => decide ¬anchorPred a = true) S' :=
      List.length_eq_countP_add_countP anchorPred
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at hsum
    have hsum' : S'.length = anchorFilter.length + restFilter.length := by
      simpa [anchorFilter, restFilter, restPred] using hsum
    rw [hlen] at hlen'
    rw [hlen'] at hsum'
    omega
  have hRestPred : ∀ x ∈ restFilter,
      rootPred 6 d p q r0 r1 r2 r3 (toMask x) = true := by
    intro x hx
    have hx' := List.mem_filter.mp hx
    have hxS : x ∈ S' := hx'.1
    have hxNot : x ∉ anchor := by
      intro hxA
      have hf : restPred x = true := hx'.2
      simp [restPred, anchorPred, hxA] at hf
    have hx0 : x ≠ zeroPoint 6 := by
      intro he
      subst x
      apply hxNot
      simp [anchor, root6AnchorPoints, r]
    have hxa : x ≠ ofMask 6 (aMask d) := by
      intro he
      subst x
      apply hxNot
      simp [anchor, root6AnchorPoints, r]
    have hxb : x ≠ ofMask 6 (bMask d p q) := by
      intro he
      subst x
      apply hxNot
      simp [anchor, root6AnchorPoints, r]
    have hxc : x ≠ ofMask 6 (cMask d p q r0 r1 r2 r3) := by
      intro he
      subst x
      apply hxNot
      simp [anchor, root6AnchorPoints, r]
    simpa [r] using hpred x hxS hx0 hxa hxb hxc
  have hTailPool : ∀ m ∈ tail, m ∈ root6Pool r := by
    intro m hm
    rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr (by simpa using toMask_lt x), by simpa [r] using hRestPred x hx⟩
  have hTailLength : tail.length = 4 := by
    simpa [tail] using hRestFilterLen
  have hChosenNodup : chosen.Nodup := by
    apply List.Sublist.nodup List.filter_sublist
    apply List.Sublist.nodup List.filter_sublist
    exact List.nodup_range
  have hChosenMem : ∀ m, m ∈ tail ↔ m ∈ chosen := by
    intro m
    constructor
    · intro hm
      apply List.mem_filter.mpr
      exact ⟨hTailPool m hm, by simp [hm]⟩
    · intro hm
      exact of_decide_eq_true (List.mem_filter.mp hm).2
  have hTailChosen : tail.Perm chosen := perm_of_nodup_mem hTailNodup hChosenNodup hChosenMem
  have hChosenLen : chosen.length = 4 := by
    rw [← hTailLength, hTailChosen.length_eq]
  have hChosenSub : chosen.Sublist (root6Pool r) := List.filter_sublist
  have hChosenInChoose : chosen ∈ chooseNat 4 (root6Pool r) := by
    have h := sublist_mem_chooseNat hChosenSub
    rw [hChosenLen] at h
    exact h
  have hPointMapId : (S'.map toMask).map (ofMask 6) = S' := by
    rw [List.map_map]
    simp only [Function.comp_def, ofMask_toMask]
    exact List.map_id S'
  have hPointPerm : ((root6Base r ++ tail).map (ofMask 6)).Perm S' := by
    exact (hMaskPerm.symm.map (ofMask 6)).trans (List.Perm.of_eq hPointMapId)
  have hTailAcutePoints : IsAcute ((root6Base r ++ tail).map (ofMask 6)) :=
    isAcute_subset hS' (hPointPerm.nodup_iff.mpr hS'.1)
      (fun x hx => hPointPerm.mem_iff.mp hx)
  have hBaseLt : ∀ m ∈ root6Base r, m < 64 := (root6AnchorFacts hr').2
  have hTailLt : ∀ m ∈ tail, m < 64 := by
    intro m hm
    have hpool := hTailPool m hm
    exact List.mem_range.mp (List.mem_filter.mp hpool).1
  have hTailMaskAcute : isAcuteMaskB 6 (root6Base r ++ tail) = true :=
    (isAcuteMaskB_iff 6 (root6Base r ++ tail)).mpr
      ⟨by
        intro m hm
        rcases List.mem_append.mp hm with hbase | htail
        · exact hBaseLt m hbase
        · exact hTailLt m htail,
       hTailAcutePoints⟩
  have hRootPerm : (root6Base r ++ tail).Perm (root6Base r ++ chosen) :=
    (List.Perm.refl (root6Base r)).append hTailChosen
  have hChosenPointsAcute : IsAcute ((root6Base r ++ chosen).map (ofMask 6)) := by
    have hp := hRootPerm.map (ofMask 6)
    have hp' := hp.symm
    exact isAcute_subset hTailAcutePoints (hp'.nodup_iff.mpr hTailAcutePoints.1)
      (fun x hx => hp'.mem_iff.mp hx)
  have hChosenLt : ∀ m ∈ chosen, m < 64 := by
    intro m hm
    exact List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hm).1).1
  have hChosenMaskAcute : isAcuteMaskB 6 (root6Base r ++ chosen) = true :=
    (isAcuteMaskB_iff 6 (root6Base r ++ chosen)).mpr
      ⟨by
        intro m hm
        rcases List.mem_append.mp hm with hbase | hchosen
        · exact hBaseLt m hbase
        · exact hChosenLt m hchosen,
       hChosenPointsAcute⟩
  have hCheck := (List.all_eq_true.mp root6_all_completions_classified) r hr'
  have hCheckChosen := (List.all_eq_true.mp hCheck) chosen hChosenInChoose
  have hRep : (root6Base r ++ chosen).Perm [0, 7, 25, 30, 42, 45, 51, 52] := by
    simpa [hChosenMaskAcute] using hCheckChosen
  refine ⟨r, S', tail, chosen, hr', hS', ?_, hHyper, hTailLength, hTailNodup,
    hTailPool, hTailChosen, hChosenSub, hChosenInChoose, hChosenMaskAcute, hRep, hPointPerm⟩
  simpa [hlen] using hlen'

end CubicAcuteSets

end
