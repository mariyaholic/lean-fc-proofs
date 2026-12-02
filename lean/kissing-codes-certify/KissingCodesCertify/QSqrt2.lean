module

public import KissingCodesCertify.Basic

@[expose] public section

namespace KissingCodesCertify

/-- The algebraic integer a + b√2, with integer coefficients. -/
structure QSqrt2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

instance : Zero QSqrt2 := ⟨⟨0, 0⟩⟩
instance : OfNat QSqrt2 1 := ⟨⟨1, 0⟩⟩
instance : Add QSqrt2 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg QSqrt2 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub QSqrt2 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul QSqrt2 := ⟨fun x y => ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩⟩

/-- Sign comparison by squaring, with the signs handled before squaring. -/
def nonneg (x : QSqrt2) : Prop :=
  if 0 ≤ x.a then
    if 0 ≤ x.b then True else 2 * x.b * x.b ≤ x.a * x.a
  else
    if 0 ≤ x.b then x.a * x.a ≤ 2 * x.b * x.b else False

instance (x : QSqrt2) : Decidable (nonneg x) := by unfold nonneg; infer_instance
instance : LE QSqrt2 := ⟨fun x y => nonneg (y - x)⟩
instance : LT QSqrt2 := ⟨fun x y => x ≤ y ∧ x ≠ y⟩
instance (x y : QSqrt2) : Decidable (x ≤ y) := inferInstanceAs (Decidable (nonneg (y - x)))
instance (x y : QSqrt2) : Decidable (x < y) := inferInstanceAs (Decidable (x ≤ y ∧ x ≠ y))


open Lean.Grind Std
attribute [local instance] Lean.Grind.Ring.intCast
attribute [local instance] Lean.Grind.Semiring.natCast
variable {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [Lean.Grind.OrderedRing R]

private theorem qs_cast_le (a b : Int) (h : a ≤ b) : (a : R) ≤ (b : R) := by
  have h0 := Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg (R := R) (b-a) (by omega)
  simp only [Lean.Grind.Ring.intCast_sub] at h0
  grind
private theorem qs_sq_mono_strict (a b : R) (ha : 0 ≤ a) (hab : a < b) : a*a < b*b := by
  have h1 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt hab) ha
  have h2 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hab (by grind : 0 < b)
  grind
private theorem qs_mixed₁ (t a b : R) (ht : 0 ≤ t) (hs : t*t = 2)
    (ha : 0 ≤ a) (hb : b ≤ 0) (h : 2*b*b ≤ a*a) : 0 ≤ a + b*t := by
  by_cases hg : 0 ≤ a + b*t
  · exact hg
  · have hbt : b*t ≤ 0 := Lean.Grind.OrderedRing.mul_nonpos_of_nonpos_of_nonneg hb ht
    have hsq := qs_sq_mono_strict a (-(b*t)) ha (by grind)
    have heq : -(b*t) * -(b*t) = 2*b*b := by
      have hh := congrArg (fun x : R => (b*b)*x) hs
      grind
    grind
private theorem qs_mixed₂ (t a b : R) (ht : 0 ≤ t) (hs : t*t = 2)
    (_ha : a ≤ 0) (hb : 0 ≤ b) (h : a*a ≤ 2*b*b) : 0 ≤ a + b*t := by
  by_cases hg : 0 ≤ a + b*t
  · exact hg
  · have hbt : 0 ≤ b*t := Lean.Grind.OrderedRing.mul_nonneg hb ht
    have hsq := qs_sq_mono_strict (b*t) (-a) hbt (by grind)
    have heq : (b*t) * (b*t) = 2*b*b := by
      have hh := congrArg (fun x : R => (b*b)*x) hs
      grind
    grind

theorem nonneg_sound (t : R) (ht : 0 ≤ t) (hs : t*t = 2) (x : KissingCodesCertify.QSqrt2)
    (h : KissingCodesCertify.nonneg x) : 0 ≤ (x.a : R) + (x.b : R)*t := by
  unfold KissingCodesCertify.nonneg at h
  split at h
  next ha =>
    split at h
    next hb =>
      have ha' := Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg (R := R) _ ha
      have hb' := Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg (R := R) _ hb
      have hbt := Lean.Grind.OrderedRing.mul_nonneg hb' ht
      grind
    next hb =>
      have ha' := Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg (R := R) _ ha
      have hb' := Lean.Grind.OrderedRing.nonpos_intCast_of_nonpos (R := R) _ (by omega : x.b ≤ 0)
      have hh := qs_cast_le (R := R) (2*x.b*x.b) (x.a*x.a) h
      simp only [Lean.Grind.Ring.intCast_mul] at hh
      have htwo : ((2 : Int) : R) = 2 := Lean.Grind.Ring.intCast_ofNat 2
      rw [htwo] at hh
      exact qs_mixed₁ t _ _ ht hs ha' hb' hh
  next ha =>
    split at h
    next hb =>
      have ha' := Lean.Grind.OrderedRing.nonpos_intCast_of_nonpos (R := R) _ (by omega : x.a ≤ 0)
      have hb' := Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg (R := R) _ hb
      have hh := qs_cast_le (R := R) (x.a*x.a) (2*x.b*x.b) h
      simp only [Lean.Grind.Ring.intCast_mul] at hh
      have htwo : ((2 : Int) : R) = 2 := Lean.Grind.Ring.intCast_ofNat 2
      rw [htwo] at hh
      exact qs_mixed₂ t _ _ ht hs ha' hb' hh
    next => contradiction


/-- Comparison in the represented ordered ring follows from the exact test. -/
theorem le_sound (t : R) (ht : 0 ≤ t) (hs : t*t = 2) (x y : QSqrt2)
    (h : x ≤ y) : (x.a : R) + (x.b : R)*t ≤ (y.a : R) + (y.b : R)*t := by
  have hh := nonneg_sound t ht hs (y - x) h
  change 0 ≤ ((y.a - x.a : Int) : R) + ((y.b - x.b : Int) : R)*t at hh
  simp only [Lean.Grind.Ring.intCast_sub] at hh
  grind

end KissingCodesCertify
