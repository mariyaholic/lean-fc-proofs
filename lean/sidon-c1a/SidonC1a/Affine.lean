module

public import SidonC1a.Definitions

@[expose] public section

namespace SidonC1a

open Lean.Grind

/-- A convex blend of two bounded endpoints remains below the same bound. -/
theorem affine_le_bound {R : Type} [Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    (u a b M : R) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (ha : a ≤ M) (hb : b ≤ M) : (1-u)*a + u*b ≤ M := by
  have h₁ : 0 ≤ 1-u := OrderedAdd.sub_nonneg_iff.mpr hu'
  have h₂ : (1-u)*a ≤ (1-u)*M := OrderedRing.mul_le_mul_of_nonneg_left ha h₁
  have h₃ : u*b ≤ u*M := OrderedRing.mul_le_mul_of_nonneg_left hb hu
  have h₄ := OrderedAdd.add_le_add h₂ h₃
  have heq : (1-u)*M + u*M = M := by
    letI : IntCast R := Ring.intCast
    grind
  rw [heq] at h₄
  exact h₄

/-- The overlap of unit bins as a piecewise-affine tent. -/
def fieldTent {R : Type} [Field R] [LE R] [DecidableRel (· ≤ · : R → R → Prop)] (x : R) : R :=
  if x ≤ 0 then 0 else if x ≤ 1 then x else if x ≤ 2 then 2-x else 0

/-- The rising part of the tent. -/
theorem fieldTent_rising {R : Type} [Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    [DecidableRel (· ≤ · : R → R → Prop)]
    (u : R) (hu : 0 ≤ u) (hu' : u ≤ 1) : fieldTent u = u := by
  unfold fieldTent
  split
  · next h => exact Std.le_antisymm hu h
  · rfl

/-- The falling part of the tent. -/
theorem fieldTent_falling {R : Type} [Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    [DecidableRel (· ≤ · : R → R → Prop)]
    (u : R) (hu : 0 ≤ u) (hu' : u ≤ 1) : fieldTent (u+1) = 1-u := by
  letI : IntCast R := Ring.intCast
  unfold fieldTent
  have h1 : (0 : R) < 1 := OrderedRing.zero_lt_one
  have hpos : ¬ (u + 1 ≤ 0) := by
    have h0 : (0 : R) < u + 1 := by
      have := OrderedAdd.add_le_add hu (Std.le_refl (1 : R))
      have h01 : (0 : R) + 1 = 1 := by grind
      rw [h01] at this
      exact Std.lt_of_lt_of_le h1 this
    exact ((Std.LawfulOrderLT.lt_iff (a := (0 : R)) (b := u + 1)).mp h0).2
  rw [if_neg hpos]
  split
  · next h =>
    have hu0 : u ≤ 0 := by
      have := OrderedAdd.add_le_add h (Std.le_refl (-1 : R))
      have hl : u + 1 + (-1 : R) = u := by grind
      have hr : (1 : R) + (-1 : R) = 0 := by grind
      rw [hl, hr] at this
      exact this
    have heq : u = 0 := Std.le_antisymm hu0 hu
    rw [heq]; grind
  · have hle2 : u + 1 ≤ 2 := by
      have := OrderedAdd.add_le_add hu' (Std.le_refl (1 : R))
      have h11 : (1 : R) + 1 = 2 := by grind
      rw [h11] at this
      exact this
    rw [if_pos hle2]; grind

attribute [local instance] Semiring.natCast

/-- The concrete adjacent knot coefficients obey the bound over any ordered field. -/
theorem knotPeak_affine_le {R : Type} [Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    (n : Nat) (a : Nat → Nat) (k M : Nat) (u : R)
    (hu : 0 ≤ u) (hu' : u ≤ 1)
    (ha : knotPeak n a k ≤ M) (hb : knotPeak n a (k+1) ≤ M) :
    (1-u)*(knotPeak n a k : R) + u*(knotPeak n a (k+1) : R) ≤ (M : R) := by
  apply affine_le_bound u _ _ _ hu hu'
  · exact OrderedRing.natCast_le_natCast_of_le _ _ ha
  · exact OrderedRing.natCast_le_natCast_of_le _ _ hb

end SidonC1a
