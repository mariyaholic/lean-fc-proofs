module

public import CubicAcuteSets.SixRootCompletion
public import CubicAcuteSets.Isomorphism
public import CubicAcuteSets.SixRootBridge

@[expose] public section

namespace CubicAcuteSets

private theorem perm_of_nodup_mem {α : Type} [BEq α] [LawfulBEq α]
    {xs ys : List α} (hxs : xs.Nodup) (hys : ys.Nodup)
    (hm : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro a
  rw [hxs.count, hys.count]
  simp [hm a]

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

def root6AnchorPoints (r : Root6) : List (Point 6) :=
  [zeroPoint 6, ofMask 6 (aMask r.d), ofMask 6 (bMask r.d r.p r.q),
    ofMask 6 (cMask r.d r.p r.q r.r0 r.r1 r.r2 r.r3)]

def root6AnchorFactsB (r : Root6) : Bool :=
  decide ((root6AnchorPoints r).Nodup ∧ ∀ m ∈ root6Base r, m < 64)

theorem root6AnchorFacts_all : root6Params.all root6AnchorFactsB = true := by decide

theorem root6AnchorFacts {r : Root6} (hr : r ∈ root6Params) :
    (root6AnchorPoints r).Nodup ∧ ∀ m ∈ root6Base r, m < 64 := by
  have h := (List.all_eq_true.mp root6AnchorFacts_all) r hr
  exact decide_eq_true_eq.mp h

theorem root6AnchorPoints_length (r : Root6) : (root6AnchorPoints r).length = 4 := by
  simp [root6AnchorPoints]

theorem root6AnchorPoints_map_toMask {r : Root6} (hr : r ∈ root6Params) :
    (root6AnchorPoints r).map toMask = root6Base r := by
  have hfacts := root6AnchorFacts hr
  have h0 : toMask (zeroPoint 6) = 0 := by decide
  have ha := hfacts.2 (aMask r.d) (by simp [root6Base])
  have hb := hfacts.2 (bMask r.d r.p r.q) (by simp [root6Base])
  have hc := hfacts.2 (cMask r.d r.p r.q r.r0 r.r1 r.r2 r.r3) (by simp [root6Base])
  have ha' : aMask r.d < 2 ^ 6 := by simpa using ha
  have hb' : bMask r.d r.p r.q < 2 ^ 6 := by simpa using hb
  have hc' : cMask r.d r.p r.q r.r0 r.r1 r.r2 r.r3 < 2 ^ 6 := by simpa using hc
  simp [root6AnchorPoints, root6Base, h0, toMask_ofMask ha', toMask_ofMask hb',
    toMask_ofMask hc']

theorem exists_root6_four_nonanchor_masks {S : List (Point 6)}
    (hS : IsAcute S) (hlen : S.length = 8) :
    ∃ (r : Root6) (S' : List (Point 6)) (tail : List Nat),
      r ∈ root6Params ∧ IsAcute S' ∧ S'.length = 8 ∧ HyperEquiv S S' ∧
      tail.length = 4 ∧ (∀ m ∈ tail, m ∈ root6Pool r) := by
  rcases exists_root6Params_normalized hS (by omega) with
    ⟨d, p, q, r0, r1, r2, r3, hr, S', hS', hlen', hHyper,
      hz, ha, hb, hc, hpred, hcompat⟩
  let r : Root6 := { d := d, p := p, q := q, r0 := r0, r1 := r1, r2 := r2, r3 := r3 }
  let anchor := root6AnchorPoints r
  let anchorPred : Point 6 → Bool := fun x => decide (x ∈ anchor)
  let restPred : Point 6 → Bool := fun x => !anchorPred x
  let anchorFilter := S'.filter anchorPred
  let restFilter := S'.filter restPred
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
  let tail := restFilter.map toMask
  refine ⟨r, S', tail, hr', hS', ?_, hHyper, ?_, ?_⟩
  · rw [hlen] at hlen'
    simpa [tail] using hlen'
  · simpa [tail] using hRestFilterLen
  · intro m hm
    rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩
    have hroot := hRestPred x hx
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_range.mpr
      have hlt := toMask_lt x
      exact hlt
    · simpa [r] using hroot

end CubicAcuteSets

end
