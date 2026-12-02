module

public import CubicAcuteSets.SevenRootCompletion
public import CubicAcuteSets.SevenRootBridge

@[expose] public section

namespace CubicAcuteSets

private theorem perm_of_nodup_mem7 {α : Type} [BEq α] [LawfulBEq α]
    {xs ys : List α} (hxs : xs.Nodup) (hys : ys.Nodup)
    (hm : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro a
  rw [hxs.count, hys.count]
  simp [hm a]

private theorem perm_move_head_append7 {α : Type} (x : α) : ∀ xs ys : List α,
    (x :: (xs ++ ys)).Perm (xs ++ (x :: ys))
  | [], ys => by simp
  | a :: xs, ys => by
    simpa using (List.Perm.trans
      (List.Perm.swap a x (xs ++ ys))
      (List.Perm.cons a (perm_move_head_append7 x xs ys)))

private theorem filter_partition_perm7 {α : Type} (p : α → Bool) : ∀ xs : List α,
    xs.Perm (xs.filter p ++ xs.filter (fun x => !p x))
  | [] => by simp
  | x :: xs => by
    have ih := filter_partition_perm7 p xs
    cases hp : p x with
    | true => simpa [hp] using List.Perm.cons x ih
    | false =>
      simpa [hp] using List.Perm.trans (List.Perm.cons x ih)
        (perm_move_head_append7 x (xs.filter p) (xs.filter (fun y => !p y)))

def root7AnchorPoints (r : Root7) : List (Point 7) :=
  [zeroPoint 7, ofMask 7 (aMask r.d), ofMask 7 (bMask r.d r.p r.q),
    ofMask 7 (cMask r.d r.p r.q r.r0 r.r1 r.r2 r.r3)]

def root7AnchorFactsB (r : Root7) : Bool :=
  decide ((root7AnchorPoints r).Nodup ∧ ∀ m ∈ root7Base r, m < 128)

theorem root7AnchorFacts_all : root7Params.all root7AnchorFactsB = true := by decide

theorem root7AnchorFacts {r : Root7} (hr : r ∈ root7Params) :
    (root7AnchorPoints r).Nodup ∧ ∀ m ∈ root7Base r, m < 128 := by
  have h := (List.all_eq_true.mp root7AnchorFacts_all) r hr
  exact decide_eq_true_eq.mp h

theorem root7AnchorPoints_map_toMask {r : Root7} (hr : r ∈ root7Params) :
    (root7AnchorPoints r).map toMask = root7Base r := by
  have hfacts := root7AnchorFacts hr
  have h0 : toMask (zeroPoint 7) = 0 := by decide
  have ha := hfacts.2 (aMask r.d) (by simp [root7Base])
  have hb := hfacts.2 (bMask r.d r.p r.q) (by simp [root7Base])
  have hc := hfacts.2 (cMask r.d r.p r.q r.r0 r.r1 r.r2 r.r3) (by simp [root7Base])
  have ha' : aMask r.d < 2 ^ 7 := by simpa using ha
  have hb' : bMask r.d r.p r.q < 2 ^ 7 := by simpa using hb
  have hc' : cMask r.d r.p r.q r.r0 r.r1 r.r2 r.r3 < 2 ^ 7 := by simpa using hc
  simp [root7AnchorPoints, root7Base, h0, toMask_ofMask ha', toMask_ofMask hb',
    toMask_ofMask hc']

private theorem nodup_map_inj7 {α β : Type} (f : α → β)
    (hf : ∀ {x y}, f x = f y → x = y) : ∀ {xs : List α},
    xs.Nodup → (xs.map f).Nodup
  | [], _ => by simp
  | x :: xs, h => by
    change (f x :: xs.map f).Nodup
    rw [List.nodup_cons] at h ⊢
    refine ⟨?_, nodup_map_inj7 f hf h.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
    have hyx : y = x := hf heq
    exact h.1 (by simpa [hyx] using hy)

private theorem toMask_injective7 {x y : Point 7} (h : toMask x = toMask y) : x = y := by
  have hm := congrArg (ofMask 7) h
  rw [ofMask_toMask, ofMask_toMask] at hm
  exact hm

private theorem not_anchor7 {r : Root7} {x : Point 7}
    (hx : x ∉ root7AnchorPoints r) :
    x ≠ zeroPoint 7 ∧ x ≠ ofMask 7 (aMask r.d) ∧
      x ≠ ofMask 7 (bMask r.d r.p r.q) ∧
      x ≠ ofMask 7 (cMask r.d r.p r.q r.r0 r.r1 r.r2 r.r3) := by
  constructor
  · intro he
    apply hx
    simp [root7AnchorPoints, he]
  constructor
  · intro he
    apply hx
    simp [root7AnchorPoints, he]
  constructor
  · intro he
    apply hx
    simp [root7AnchorPoints, he]
  · intro he
    apply hx
    simp [root7AnchorPoints, he]

theorem exists_root7_tail {S : List (Point 7)}
    (hS : IsAcute S) (hlen : S.length = 9) :
    ∃ (r : Root7) (S' : List (Point 7)) (tail : List Nat),
      r ∈ root7Params ∧ IsAcute S' ∧ S'.length = 9 ∧ HyperEquiv S S' ∧
      tail.length = 5 ∧ tail.Nodup ∧
      (∀ m ∈ tail, m ∈ root7Pool r) ∧
      tail.Pairwise (fun x y => root7PairCompatible r x y = true) ∧
      (∀ x ∈ tail, ∀ y ∈ tail, x ≠ y → root7PairCompatible r x y = true) ∧
      isAcuteMaskB 7 (root7Base r ++ tail) = true ∧
      ((root7Base r ++ tail).map (ofMask 7)).Perm S' := by
  rcases exists_root7Params_normalized hS (by omega) with
    ⟨d, p, q, r0, r1, r2, r3, hr, S', hS', hlen', hHyper,
      hz, ha, hb, hc, hpred, hcompat⟩
  let r : Root7 := { d := d, p := p, q := q, r0 := r0, r1 := r1, r2 := r2, r3 := r3 }
  let anchor := root7AnchorPoints r
  let anchorPred : Point 7 → Bool := fun x => decide (x ∈ anchor)
  let restPred : Point 7 → Bool := fun x => !anchorPred x
  let anchorFilter := S'.filter anchorPred
  let restFilter := S'.filter restPred
  let tail := restFilter.map toMask
  have hr' : r ∈ root7Params := by simpa [r] using hr
  have hAnchorSubS : ∀ x, x ∈ anchor → x ∈ S' := by
    intro x hx
    simp only [anchor, root7AnchorPoints, r, List.mem_cons, List.not_mem_nil, or_false] at hx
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
  have hAnchorNodup := (root7AnchorFacts hr').1
  have hAnchorFilterNodup : anchorFilter.Nodup :=
    List.Sublist.nodup List.filter_sublist hS'.1
  have hAnchorPerm : anchor.Perm anchorFilter :=
    perm_of_nodup_mem7 hAnchorNodup hAnchorFilterNodup hMemEq
  have hAnchorMap : anchor.map toMask = root7Base r := by
    simpa [anchor] using root7AnchorPoints_map_toMask hr'
  have hAnchorMapPerm : (anchorFilter.map toMask).Perm (root7Base r) := by
    exact (hAnchorPerm.map toMask).symm.trans (List.Perm.of_eq hAnchorMap)
  have hPartPerm : S'.Perm (anchorFilter ++ restFilter) := by
    simpa [anchorFilter, restFilter] using filter_partition_perm7 anchorPred S'
  have hMaskPerm : (S'.map toMask).Perm (root7Base r ++ tail) := by
    have h1 : (S'.map toMask).Perm (anchorFilter.map toMask ++ tail) := by
      simpa [anchorFilter, restFilter, tail, List.map_append] using hPartPerm.map toMask
    exact h1.trans (hAnchorMapPerm.append_right tail)
  have hRestFilterNodup : restFilter.Nodup :=
    List.Sublist.nodup List.filter_sublist hS'.1
  have hTailNodup : tail.Nodup := nodup_map_inj7 toMask toMask_injective7 hRestFilterNodup
  have hAnchorLen : anchorFilter.length = 4 := by
    have h := hAnchorPerm.length_eq
    simpa [anchor, root7AnchorPoints] using h.symm
  have hRestFilterLen : restFilter.length = 5 := by
    have hsum : S'.length = List.countP anchorPred S' +
        List.countP (fun a => decide ¬anchorPred a = true) S' :=
      List.length_eq_countP_add_countP anchorPred
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at hsum
    have hsum' : S'.length = anchorFilter.length + restFilter.length := by
      simpa [anchorFilter, restFilter, restPred] using hsum
    rw [hlen] at hlen'
    rw [hlen'] at hsum'
    rw [hAnchorLen] at hsum'
    omega
  have hRestNotAnchor : ∀ x ∈ restFilter, x ∉ anchor := by
    intro x hx hxA
    have hfilter := (List.mem_filter.mp hx).2
    simp [restPred, anchorPred, hxA] at hfilter
  have hRestPred : ∀ x ∈ restFilter,
      rootPred 7 d p q r0 r1 r2 r3 (toMask x) = true := by
    intro x hx
    have hxS := (List.mem_filter.mp hx).1
    have hnot := not_anchor7 (hRestNotAnchor x hx)
    simpa [r] using hpred x hxS hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2
  have hTailPool : ∀ m ∈ tail, m ∈ root7Pool r := by
    intro m hm
    rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr (by simpa using toMask_lt x), by simpa [r] using hRestPred x hx⟩
  have hRestCompat : ∀ x ∈ restFilter, ∀ y ∈ restFilter, x ≠ y →
      root7PairCompatible r (toMask x) (toMask y) = true := by
    intro x hx y hy hxy
    have hxS := (List.mem_filter.mp hx).1
    have hyS := (List.mem_filter.mp hy).1
    have hxnot := not_anchor7 (hRestNotAnchor x hx)
    have hynot := not_anchor7 (hRestNotAnchor y hy)
    simpa [root7PairCompatible, r] using
      hcompat x y hxS hyS hxy hxnot.1 hxnot.2.1 hxnot.2.2.1 hxnot.2.2.2
        hynot.1 hynot.2.1 hynot.2.2.1 hynot.2.2.2
  have hTailCompatAll : ∀ x ∈ tail, ∀ y ∈ tail, x ≠ y →
      root7PairCompatible r x y = true := by
    intro x hx y hy hxy
    rcases List.mem_map.mp hx with ⟨px, hpx, rfl⟩
    rcases List.mem_map.mp hy with ⟨py, hpy, rfl⟩
    apply hRestCompat px hpx py hpy
    intro he
    exact hxy (by subst py; rfl)
  have hRestPairwise : restFilter.Pairwise
      (fun x y => root7PairCompatible r (toMask x) (toMask y) = true) := by
    have hAux : ∀ xs : List (Point 7), xs.Nodup →
        (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y →
          root7PairCompatible r (toMask x) (toMask y) = true) →
        xs.Pairwise (fun x y => root7PairCompatible r (toMask x) (toMask y) = true) := by
      intro xs
      induction xs with
      | nil => intro _ _; simp
      | cons x xs ih =>
        intro hnd hrel
        rw [List.pairwise_cons]
        refine ⟨?_, ih (List.nodup_cons.mp hnd).2 ?_⟩
        · intro y hy
          have hxy : x ≠ y := by
            intro he
            exact (List.nodup_cons.mp hnd).1 (by simpa [he] using hy)
          exact hrel x (by simp) y (by simp [hy]) hxy
        · intro a ha b hb hne
          exact hrel a (by simp [ha]) b (by simp [hb]) hne
    exact hAux restFilter hRestFilterNodup (fun x hx y hy hxy => hRestCompat x hx y hy hxy)
  have hTailPairwise : tail.Pairwise (fun x y => root7PairCompatible r x y = true) := by
    exact List.pairwise_map.mpr hRestPairwise
  have hTailLength : tail.length = 5 := by simpa [tail] using hRestFilterLen
  have hPointMapId : (S'.map toMask).map (ofMask 7) = S' := by
    rw [List.map_map]
    simp only [Function.comp_def, ofMask_toMask]
    exact List.map_id S'
  have hPointPerm : ((root7Base r ++ tail).map (ofMask 7)).Perm S' := by
    exact (hMaskPerm.symm.map (ofMask 7)).trans (List.Perm.of_eq hPointMapId)
  have hTailAcutePoints : IsAcute ((root7Base r ++ tail).map (ofMask 7)) :=
    isAcute_subset hS' (hPointPerm.nodup_iff.mpr hS'.1)
      (fun x hx => hPointPerm.mem_iff.mp hx)
  have hBaseLt : ∀ m ∈ root7Base r, m < 128 := (root7AnchorFacts hr').2
  have hTailLt : ∀ m ∈ tail, m < 128 := by
    intro m hm
    have hpool := hTailPool m hm
    exact List.mem_range.mp (List.mem_filter.mp hpool).1
  have hTailMaskAcute : isAcuteMaskB 7 (root7Base r ++ tail) = true :=
    (isAcuteMaskB_iff 7 (root7Base r ++ tail)).mpr
      ⟨by
        intro m hm
        rcases List.mem_append.mp hm with hbase | htail
        · exact hBaseLt m hbase
        · exact hTailLt m htail,
       hTailAcutePoints⟩
  exact ⟨r, S', tail, hr', hS', by simpa [hlen] using hlen', hHyper,
    hTailLength, hTailNodup, hTailPool, hTailPairwise, hTailCompatAll,
    hTailMaskAcute, hPointPerm⟩

theorem exists_root7_classified_completion {S : List (Point 7)}
    (hS : IsAcute S) (hlen : S.length = 9) :
    ∃ (r : Root7) (S' : List (Point 7)) (tail chosen : List Nat),
      r ∈ root7Params ∧ IsAcute S' ∧ S'.length = 9 ∧ HyperEquiv S S' ∧
      tail.length = 5 ∧ tail.Nodup ∧ (∀ m ∈ tail, m ∈ root7Pool r) ∧
      tail.Perm chosen ∧ chosen.Sublist (root7Pool r) ∧
      chosen ∈ root7PairwiseTails r ∧
      isAcuteMaskB 7 (root7Base r ++ chosen) = true ∧
      (r, chosen) ∈ root7Expected ∧
      ((root7Base r ++ tail).map (ofMask 7)).Perm S' := by
  rcases exists_root7_tail hS hlen with
    ⟨r, S', tail, hr, hS', hlen', hHyper, htailLen, htailNodup,
      htailPool, htailPair, htailCompat, htailAcute, hpointPerm⟩
  let chosen := (root7Pool r).filter (fun m => decide (m ∈ tail))
  have hPoolNodup : (root7Pool r).Nodup := by
    unfold root7Pool
    exact List.Sublist.nodup List.filter_sublist List.nodup_range
  have hChosenNodup : chosen.Nodup := by
    apply List.Sublist.nodup List.filter_sublist
    exact hPoolNodup
  have hChosenMem : ∀ m, m ∈ tail ↔ m ∈ chosen := by
    intro m
    constructor
    · intro hm
      apply List.mem_filter.mpr
      exact ⟨htailPool m hm, by simp [hm]⟩
    · intro hm
      exact of_decide_eq_true (List.mem_filter.mp hm).2
  have hTailChosen : tail.Perm chosen :=
    perm_of_nodup_mem7 htailNodup hChosenNodup hChosenMem
  have hChosenLength : chosen.length = 5 := by
    rw [← htailLen, hTailChosen.length_eq]
  have hChosenSub : chosen.Sublist (root7Pool r) := List.filter_sublist
  have hChosenPairwise : chosen.Pairwise (fun x y => root7PairCompatible r x y = true) := by
    apply List.pairwise_of_forall_sublist
    intro a b hab
    have habNodup : ([a, b] : List Nat).Nodup := List.Sublist.nodup hab hChosenNodup
    have hne : a ≠ b := by
      intro he
      subst b
      have hn := List.nodup_cons.mp habNodup
      exact hn.1 (by simp)
    have haChosen : a ∈ chosen := hab.subset (by simp)
    have hbChosen : b ∈ chosen := hab.subset (by simp)
    have haTail : a ∈ tail := (hTailChosen.symm.mem_iff).mp haChosen
    have hbTail : b ∈ tail := (hTailChosen.symm.mem_iff).mp hbChosen
    exact htailCompat a haTail b hbTail hne
  have hChosenInPairwise : chosen ∈ root7PairwiseTails r :=
    root7PairwiseTails_complete r hChosenSub hChosenLength hChosenPairwise
  have hBaseLt : ∀ m ∈ root7Base r, m < 128 := (root7AnchorFacts hr).2
  have hChosenLt : ∀ m ∈ chosen, m < 128 := by
    intro m hm
    have hp := List.mem_filter.mp hm
    exact List.mem_range.mp (List.mem_filter.mp hp.1).1
  have hRootPerm : (root7Base r ++ tail).Perm (root7Base r ++ chosen) :=
    (List.Perm.refl (root7Base r)).append hTailChosen
  have hTailAcutePoints : IsAcute ((root7Base r ++ tail).map (ofMask 7)) :=
    isAcute_subset hS' (hpointPerm.nodup_iff.mpr hS'.1)
      (fun x hx => hpointPerm.mem_iff.mp hx)
  have hChosenAcutePoints : IsAcute ((root7Base r ++ chosen).map (ofMask 7)) := by
    have hp' := (hRootPerm.map (ofMask 7)).symm
    exact isAcute_subset hTailAcutePoints (hp'.nodup_iff.mpr hTailAcutePoints.1)
      (fun x hx => hp'.mem_iff.mp hx)
  have hChosenMaskAcute : isAcuteMaskB 7 (root7Base r ++ chosen) = true :=
    (isAcuteMaskB_iff 7 (root7Base r ++ chosen)).mpr
      ⟨by
        intro m hm
        rcases List.mem_append.mp hm with hbase | hchosen
        · exact hBaseLt m hbase
        · exact hChosenLt m hchosen,
       hChosenAcutePoints⟩
  have hChosenFilter : chosen ∈ root7AcuteTails r := by
    apply List.mem_filter.mpr
    exact ⟨hChosenInPairwise, hChosenMaskAcute⟩
  have hCompletion : (r, chosen) ∈ root7AllCompletions := by
    simp only [root7AllCompletions, List.mem_flatMap, List.mem_map]
    exact ⟨r, hr, chosen, hChosenFilter, rfl⟩
  have hExpected : (r, chosen) ∈ root7Expected := by
    rw [← root7_completion_list_exact]
    exact hCompletion
  exact ⟨r, S', tail, chosen, hr, hS', by simpa [hlen] using hlen', hHyper,
    htailLen, htailNodup, htailPool, hTailChosen, hChosenSub,
    hChosenInPairwise, hChosenMaskAcute, hExpected, hpointPerm⟩

end CubicAcuteSets

end
