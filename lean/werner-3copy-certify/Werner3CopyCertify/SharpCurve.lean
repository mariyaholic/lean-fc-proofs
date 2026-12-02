module

public import Werner3CopyCertify.Basic

@[expose] public section

namespace Werner3CopyCertify

/-- The paper's interpolation identity, valid for every rational parameter and matrix. -/
theorem interpolation {d : Nat} (a : Rat) (c : Matrix d) :
    q a c = curve a * t0 c + (4*a*(1+a)/3) * endpoint c +
      (a*(1-2*a)*(2/3-a)) * oneSite c +
      (2*a*(1-2*a)) * cutAverage c := by
  simp only [q, curve, endpoint, oneSite, cutAverage]
  grind

/-- The lower bound follows from the stated endpoint, one-site and mean-cut inputs. -/
theorem curve_lower_bound {d : Nat} (a : Rat) (c : Matrix d)
    (ha : 0 ≤ a) (ha2 : a ≤ 1/2)
    (hend : 0 ≤ endpoint c) (hone : 0 ≤ oneSite c)
    (hcut : 0 ≤ cutAverage c) :
    curve a * t0 c ≤ q a c := by
  have hA : 0 ≤ 1+a := by grind
  have hB : 0 ≤ 1-2*a := by grind
  have hC : 0 ≤ 2/3-a := by grind
  have h1 : 0 ≤ 4*a*(1+a)/3 := by
    have hp := Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel : (0 : Rat) ≤ 4) ha) hA
    have hp' := Rat.mul_nonneg hp (by decide +kernel : (0 : Rat) ≤ 1/3)
    grind
  have h2 : 0 ≤ a*(1-2*a)*(2/3-a) := Rat.mul_nonneg (Rat.mul_nonneg ha hB) hC
  have h3 : 0 ≤ 2*a*(1-2*a) := Rat.mul_nonneg (Rat.mul_nonneg (by decide) ha) hB
  have hm1 := Rat.mul_nonneg h1 hend
  have hm2 := Rat.mul_nonneg h2 hone
  have hm3 := Rat.mul_nonneg h3 hcut
  rw [interpolation]
  grind

/-- Equality at an interior parameter is equivalent to equality in each input bound. -/
theorem curve_equality_iff {d : Nat} (a : Rat) (c : Matrix d)
    (ha : 0 < a) (ha2 : a < 1/2)
    (hend : 0 ≤ endpoint c) (hone : 0 ≤ oneSite c)
    (hcut : 0 ≤ cutAverage c) :
    q a c = curve a * t0 c ↔ endpoint c = 0 ∧ oneSite c = 0 ∧ cutAverage c = 0 := by
  have hA : 0 < 1+a := by grind only
  have hB : 0 < 1-2*a := by grind only
  have hC : 0 < 2/3-a := by grind only
  have h1 : 0 < 4*a*(1+a)/3 := by
    have hp := Rat.mul_pos (Rat.mul_pos (by decide +kernel : (0 : Rat) < 4) ha) hA
    have hp' := Rat.mul_pos hp (by decide +kernel : (0 : Rat) < 1/3)
    grind only
  have h2 : 0 < a*(1-2*a)*(2/3-a) := Rat.mul_pos (Rat.mul_pos ha hB) hC
  have h3 : 0 < 2*a*(1-2*a) := Rat.mul_pos (Rat.mul_pos (by decide +kernel) ha) hB
  have hp1 := Rat.mul_nonneg (Rat.le_of_lt h1) hend
  have hp2 := Rat.mul_nonneg (Rat.le_of_lt h2) hone
  have hp3 := Rat.mul_nonneg (Rat.le_of_lt h3) hcut
  constructor
  · intro h
    have he := interpolation a c
    have hz1 : (4*a*(1+a)/3)*endpoint c = 0 := by grind only
    have hz2 : (a*(1-2*a)*(2/3-a))*oneSite c = 0 := by grind only
    have hz3 : (2*a*(1-2*a))*cutAverage c = 0 := by grind only
    constructor
    · exact (Rat.mul_eq_zero.mp hz1).resolve_left (Rat.ne_of_gt h1)
    constructor
    · exact (Rat.mul_eq_zero.mp hz2).resolve_left (Rat.ne_of_gt h2)
    · exact (Rat.mul_eq_zero.mp hz3).resolve_left (Rat.ne_of_gt h3)
  · rintro ⟨he, ho, hc⟩
    rw [interpolation, he, ho, hc]
    simp [Rat.add_zero]

end Werner3CopyCertify

end
