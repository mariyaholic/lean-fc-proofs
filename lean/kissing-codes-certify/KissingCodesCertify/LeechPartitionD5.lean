module

public import KissingCodesCertify.Basic

@[expose] public section

namespace KissingCodesCertify

/-- Coordinates from the published D5 partition, scaled independently on the two blocks. -/
noncomputable def d5Rows : Array (Array Int) := #[
  #[0, 1, 1, 0, 0],
  #[0, 0, -1, 0, 1],
  #[0, -1, 0, 0, -1],
  #[1, 0, -1, 0, 0],
  #[0, 0, 1, 0, 1],
  #[-1, 0, 0, 0, -1],
  #[-1, -1, 0, 0, 0],
  #[0, 1, 0, 0, 1],
  #[1, 0, 0, 0, -1],
  #[0, 0, 0, 1, -1],
  #[-1, 0, 0, -1, 0],
  #[1, 0, 0, 0, 1],
  #[0, 0, -1, 1, 0],
  #[0, 0, 0, -1, 1],
  #[0, 0, 1, 0, -1],
  #[0, 0, -1, 0, -1],
  #[-1, 0, 0, 0, 1],
  #[1, 0, 1, 0, 0],
  #[1, -1, 0, 0, 0],
  #[-1, 0, 1, 0, 0],
  #[0, 1, -1, 0, 0],
  #[0, 1, 0, 1, 0],
  #[0, 0, -1, -1, 0],
  #[0, -1, 1, 0, 0],
  #[0, -1, 0, -1, 0],
  #[1, 1, 0, 0, 0],
  #[-1, 0, 0, 1, 0],
  #[0, 0, 1, -1, 0],
  #[1, 0, 0, 1, 0],
  #[-1, 0, -1, 0, 0],
  #[0, -1, -1, 0, 0],
  #[0, 1, 0, -1, 0],
  #[0, 0, 1, 1, 0],
  #[-1, 1, 0, 0, 0],
  #[1, 0, 0, -1, 0],
  #[0, -1, 0, 1, 0],
  #[0, 1, 0, 0, -1],
  #[0, -1, 0, 0, 1],
  #[0, 0, 0, 1, 1],
  #[0, 0, 0, -1, -1]]

noncomputable def d5Coord (i : Fin 40) (j : Fin 5) : Int :=
  ((d5Rows.getD i.val #[]).getD j.val 0)

noncomputable def d5Inner (i j : Fin 40) : Int :=
  d5Coord i 0 * d5Coord j 0 + d5Coord i 1 * d5Coord j 1 + d5Coord i 2 * d5Coord j 2 + d5Coord i 3 * d5Coord j 3 + d5Coord i 4 * d5Coord j 4

theorem d5_norm (i : Fin 40) : d5Inner i i = 2 := by
  revert i
  decide +kernel

theorem d5_separated (i j : Fin 40) (h : i ≠ j) :
    d5Inner i j ≤ 1 := by
  revert i j
  decide +kernel

theorem d5_triangles (i j : Fin 40) (hi : i.val < 36)
    (hj : j.val < 36) (hgroup : i.val / 3 = j.val / 3)
    (hne : i ≠ j) : d5Inner i j = -1 := by
  revert i j
  decide +kernel

theorem d5_antipodal_pairs : d5Inner 36 37 = -2 ∧ d5Inner 38 39 = -2 := by
  decide +kernel

end KissingCodesCertify

namespace KissingCodesCertify

theorem d5_dot (i j : Fin 40) : dot (d5Coord i) (d5Coord j) = d5Inner i j := by
  simp [dot, d5Inner]

theorem d5_kissing : IsKissingCode 5 (2 : Int) 40 d5Coord := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i
    rw [d5_dot]
    exact d5_norm i
  · intro i j h
    rw [d5_dot]
    have hdot := d5_separated i j h
    omega

end KissingCodesCertify
