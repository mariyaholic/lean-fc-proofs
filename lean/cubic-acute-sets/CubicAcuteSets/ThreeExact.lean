module

public import CubicAcuteSets.Isomorphism

@[expose] public section

namespace CubicAcuteSets

theorem dimension_three_masks_classified :
    ∀ a b c d : Fin 8,
      isAcuteMaskB 3 [a.val,b.val,c.val,d.val] = true →
        ([a.val,b.val,c.val,d.val].Perm [0,3,5,6] ∨
         [a.val,b.val,c.val,d.val].Perm [1,2,4,7]) := by decide


theorem dimension_three_four_points_classified (a b c d : Point 3)
    (h : IsAcute [a,b,c,d]) :
    [a,b,c,d].Perm evenThree ∨ [a,b,c,d].Perm oddThree := by
  let masks := [toMask a, toMask b, toMask c, toMask d]
  have hlt : ∀ x ∈ masks, x < 2 ^ 3 := by
    intro x hx
    simp only [masks, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact toMask_lt _
  have hS : IsAcute (masks.map (ofMask 3)) := by
    simpa [masks, ofMask_toMask] using h
  have hb : isAcuteMaskB 3 masks = true := (isAcuteMaskB_iff 3 masks).mpr ⟨hlt, hS⟩
  have hc := dimension_three_masks_classified
    ⟨toMask a, toMask_lt a⟩ ⟨toMask b, toMask_lt b⟩
    ⟨toMask c, toMask_lt c⟩ ⟨toMask d, toMask_lt d⟩ hb
  rcases hc with hp | hp
  · left
    have hp' := hp.map (ofMask 3)
    simpa [evenThree, ofMask_toMask] using hp'
  · right
    have hp' := hp.map (ofMask 3)
    simpa [oddThree, ofMask_toMask] using hp'

theorem dimension_three_exact_classification (S : List (Point 3))
    (h : IsAcute S) (hlen : S.length = 4) :
    S.Perm evenThree ∨ S.Perm oddThree := by
  cases S with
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
          | nil => exact dimension_three_four_points_classified a b c d h
          | cons e rest => simp at hlen


theorem listPerm_implies_coordEquiv {n : Nat} {S T : List (Point n)}
    (hp : S.Perm T) : CoordEquiv S T := by
  refine ⟨coordId n, ?_⟩
  have hf : permPoint (coordId n) = id := by
    funext p i
    rfl
  rw [hf, List.map_id]
  exact hp

theorem dimension_three_coord_classification (S : List (Point 3))
    (h : IsAcute S) (hlen : S.length = 4) :
    CoordEquiv S evenThree ∨ CoordEquiv S oddThree := by
  rcases dimension_three_exact_classification S h hlen with hp | hp
  · exact Or.inl (listPerm_implies_coordEquiv hp)
  · exact Or.inr (listPerm_implies_coordEquiv hp)

/-- Two inequivalent maximum classes, and every maximum set belongs to one. -/
theorem dimension_three_two_coordinate_classes :
    AcuteUpperBound 3 4 ∧
    (IsAcute evenThree ∧ evenThree.length = 4) ∧
    (IsAcute oddThree ∧ oddThree.length = 4) ∧
    ¬ CoordEquiv evenThree oddThree ∧
    (∀ S : List (Point 3), IsAcute S → S.length = 4 →
      CoordEquiv S evenThree ∨ CoordEquiv S oddThree) := by
  exact ⟨acuteUpperBound_3, ⟨evenThree_isAcute, rfl⟩, ⟨oddThree_isAcute, rfl⟩,
    evenThree_not_coordEquiv_oddThree, dimension_three_coord_classification⟩

theorem no_acute_triples_in_dimension_one (S : List (Point 1))
    (h : IsAcute S) : S.length < 3 := by
  have hb := acuteUpperBound_1 S h
  omega

theorem no_acute_triples_in_dimension_two (S : List (Point 2))
    (h : IsAcute S) : S.length < 3 := by
  have hb := acuteUpperBound_2 S h
  omega

end CubicAcuteSets

end
