module

public import CubicAcuteSets.SevenWitnesses
public import CubicAcuteSets.Isomorphism

@[expose] public section

namespace CubicAcuteSets

/-- Apply a coordinate permutation and a coordinatewise XOR translation to a 7-bit mask. -/
def sevenActionMask (π : CoordPerm 7) (a x : Nat) : Nat :=
  toMask (xorPoint (ofMask 7 a) (permPoint π (ofMask 7 x)))

theorem ofMask_actionMask7 (π : CoordPerm 7) (a x : Nat) :
    ofMask 7 (sevenActionMask π a x) =
      xorPoint (ofMask 7 a) (permPoint π (ofMask 7 x)) := by
  exact ofMask_toMask (xorPoint (ofMask 7 a) (permPoint π (ofMask 7 x)))

theorem sevenHyper_mask_perm_sound (π : CoordPerm 7) (a : Nat)
    {xs ys : List Nat}
    (h : (xs.map (sevenActionMask π a)).Perm ys) :
    HyperEquiv (xs.map (ofMask 7)) (ys.map (ofMask 7)) := by
  refine ⟨π, ofMask 7 a, ?_⟩
  have hp := h.map (ofMask 7)
  simp only [List.map_map, Function.comp_def] at hp
  have heq : xs.map (fun x => ofMask 7 (sevenActionMask π a x)) =
      (xs.map (ofMask 7)).map (fun x => xorPoint (ofMask 7 a) (permPoint π x)) := by
    simp only [List.map_map, Function.comp_def]
    congr 1
    funext x
    exact ofMask_actionMask7 π a x
  rw [heq] at hp
  exact hp

theorem sevenCoord_mask_perm_sound (π : CoordPerm 7)
    {xs ys : List Nat}
    (h : (xs.map (sevenActionMask π 0)).Perm ys) :
    CoordEquiv (xs.map (ofMask 7)) (ys.map (ofMask 7)) := by
  refine ⟨π, ?_⟩
  have hp := h.map (ofMask 7)
  simp only [List.map_map, Function.comp_def] at hp
  have heq : xs.map (fun x => ofMask 7 (sevenActionMask π 0 x)) =
      (xs.map (ofMask 7)).map (permPoint π) := by
    simp only [List.map_map, Function.comp_def]
    congr 1
    funext x
    rw [ofMask_actionMask7]
    have hz : ofMask 7 0 = zeroPoint 7 := by decide
    rw [hz]
    funext i
    simp [xorPoint, zeroPoint]
  rw [heq] at hp
  exact hp

end CubicAcuteSets

end
