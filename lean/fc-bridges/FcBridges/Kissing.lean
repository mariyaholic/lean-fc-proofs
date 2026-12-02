/-
Copyright 2026 Mar Allen P. Sugui.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import KissingCodesCertify

/-!
# Mathlib Bridge for Euclidean Kissing Numbers (OEIS A257479)

Maps the exact `ℤ[√2]` witness (`kissing_11`, 604 points in `ℝ^11`) and the exact
diagonal-form rational witness (`rational_kissing_13`, 1,146 points in `ℝ^13`) from
`KissingCodesCertify` into unit-sphere kissing configurations in `EuclideanSpace ℝ (Fin d)`.
-/

@[expose] public section

open scoped BigOperators
open KissingCodesCertify

namespace FcBridges.KissingBridge

/-- A kissing configuration of `N` unit vectors in `ℝ^d` with pairwise inner product at most `1/2`. -/
def IsKissingConfig (d N : ℕ) : Prop :=
  ∃ x : Fin N → EuclideanSpace ℝ (Fin d),
    (∀ i, ‖x i‖ = 1) ∧
    (∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ (1 / 2 : ℝ))

private lemma dot_eq_sum {α : Type} [AddCommMonoid α] [Mul α] :
    ∀ {d : ℕ} (u v : Fin d → α), dot u v = ∑ c : Fin d, u c * v c
  | 0, _, _ => by simp [dot]
  | n + 1, u, v => by
    simp only [dot, Fin.sum_univ_castSucc]
    rw [dot_eq_sum]

private noncomputable def qsqrt2ToReal (z : QSqrt2) : ℝ :=
  (z.a : ℝ) + (z.b : ℝ) * Real.sqrt 2

private lemma qsqrt2ToReal_zero : qsqrt2ToReal 0 = 0 := by
  change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 2 = 0
  simp

private lemma qsqrt2ToReal_add (x y : QSqrt2) :
    qsqrt2ToReal (x + y) = qsqrt2ToReal x + qsqrt2ToReal y := by
  change ((x.a + y.a : ℤ) : ℝ) + ((x.b + y.b : ℤ) : ℝ) * Real.sqrt 2 = _
  unfold qsqrt2ToReal
  push_cast
  ring

private lemma qsqrt2ToReal_mul (x y : QSqrt2) :
    qsqrt2ToReal (x * y) = qsqrt2ToReal x * qsqrt2ToReal y := by
  change ((x.a * y.a + 2 * x.b * y.b : ℤ) : ℝ) +
      ((x.a * y.b + x.b * y.a : ℤ) : ℝ) * Real.sqrt 2 = _
  unfold qsqrt2ToReal
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  push_cast
  linear_combination -(x.b : ℝ) * (y.b : ℝ) * h2

private lemma qsqrt2ToReal_le {x y : QSqrt2} (h : x ≤ y) :
    qsqrt2ToReal x ≤ qsqrt2ToReal y := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    simpa only [pow_two] using Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  exact le_sound (Real.sqrt 2) (Real.sqrt_nonneg 2) hs x y h

private lemma qsqrt2ToReal_dot {d : ℕ} (u v : Fin d → QSqrt2) :
    qsqrt2ToReal (dot u v) = ∑ c : Fin d, qsqrt2ToReal (u c) * qsqrt2ToReal (v c) := by
  induction d with
  | zero =>
    simp [dot, qsqrt2ToReal_zero]
  | succ n ih =>
    simp only [dot, Fin.sum_univ_castSucc, qsqrt2ToReal_add, qsqrt2ToReal_mul, ih]

/-- Certifies `K(11) ≥ 604` in `EuclideanSpace ℝ (Fin 11)` from `KissingCodesCertify.kissing_11`. -/
theorem kissing_11_config : IsKissingConfig 11 604 := by
  have hk := KissingCodesCertify.kissing_11
  let pts : Fin 604 → EuclideanSpace ℝ (Fin 11) := fun i =>
    WithLp.toLp 2 fun c => qsqrt2ToReal (dim11Point i c) / 6
  refine ⟨pts, ?_, ?_⟩
  · intro i
    have hdot : qsqrt2ToReal (dot (dim11Point i) (dim11Point i)) = 36 := by
      rw [hk.norm i]
      change ((36 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 2 = 36
      norm_num
    have hsq : ‖pts i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ c : Fin 11, ‖(pts i).ofLp c‖ ^ 2 =
          (qsqrt2ToReal (dim11Point i c) * qsqrt2ToReal (dim11Point i c)) / 36 := by
        intro c
        simp only [pts, Real.norm_eq_abs, sq_abs]
        ring
      simp_rw [hterm, ← Finset.sum_div, ← qsqrt2ToReal_dot, hdot]
      norm_num
    nlinarith [norm_nonneg (pts i)]
  · intro i j hij
    have hsep := qsqrt2ToReal_le (hk.separated i j hij)
    rw [qsqrt2ToReal_add, qsqrt2ToReal_dot] at hsep
    have hrad : qsqrt2ToReal dim11Radius = 36 := by
      change ((36 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 2 = 36
      norm_num
    rw [hrad] at hsep
    rw [PiLp.inner_apply]
    have hterm : ∀ c : Fin 11, inner ℝ ((pts i).ofLp c) ((pts j).ofLp c) =
        (qsqrt2ToReal (dim11Point i c) * qsqrt2ToReal (dim11Point j c)) / 36 := by
      intro c
      simp only [pts, RCLike.inner_apply, conj_trivial]
      ring
    simp_rw [hterm, ← Finset.sum_div]
    linarith

private noncomputable def dim13Scale (c : Fin 13) : ℝ :=
  if c.val < 11 then Real.sqrt (18 / 288)
  else if c.val = 11 then Real.sqrt (6 / 288)
  else Real.sqrt (1 / 288)

private lemma dim13Scale_sq (c : Fin 13) :
    dim13Scale c ^ 2 = (dim13_weight (fun _ => (1 : ℤ)) c : ℝ) / 288 := by
  unfold dim13Scale dim13_weight
  by_cases h1 : c.val < 11
  · rw [ite_eq_left h1, ite_eq_left h1, Real.sq_sqrt (by norm_num)]
    norm_num
  · by_cases h2 : c.val = 11
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, Real.sq_sqrt (by norm_num)]
      norm_num
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2, Real.sq_sqrt (by norm_num)]
      norm_num

/-- Certifies `K(13) ≥ 1146` in `EuclideanSpace ℝ (Fin 13)` from `KissingCodesCertify.dim13_norm` and `dim13_separated`. -/
theorem kissing_13_config : IsKissingConfig 13 1146 := by
  let pts : Fin 1146 → EuclideanSpace ℝ (Fin 13) := fun i =>
    WithLp.toLp 2 fun c => dim13Scale c * (dim13Points i c : ℝ)
  have hinner : ∀ i j : Fin 1146,
      inner ℝ (pts i) (pts j) =
        ((dot (dim13_weight (dim13Points i)) (dim13Points j) : ℤ) : ℝ) / 288 := by
    intro i j
    rw [PiLp.inner_apply, dot_eq_sum]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro c _
    simp only [pts, RCLike.inner_apply, conj_trivial]
    have hmul : (dim13Scale c * (dim13Points j c : ℝ)) * (dim13Scale c * (dim13Points i c : ℝ)) =
        dim13Scale c ^ 2 * ((dim13Points i c : ℝ) * (dim13Points j c : ℝ)) := by ring
    rw [hmul, dim13Scale_sq]
    unfold dim13_weight
    by_cases h1 : c.val < 11
    · simp only [ite_eq_left h1]; push_cast; ring
    · by_cases h2 : c.val = 11
      · simp only [ite_eq_right h1, ite_eq_left h2]; push_cast; ring
      · simp only [ite_eq_right h1, ite_eq_right h2]; push_cast; ring
  refine ⟨pts, ?_, ?_⟩
  · intro i
    have hsq : ‖pts i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hinner i i, dim13_norm i]
      norm_num
    nlinarith [norm_nonneg (pts i)]
  · intro i j hij
    rw [hinner i j]
    have hsep : dot (dim13_weight (dim13Points i)) (dim13Points j) ≤ 144 := by
      have h := dim13_separated i j hij
      omega
    have hsepR : ((dot (dim13_weight (dim13Points i)) (dim13Points j) : ℤ) : ℝ) ≤ 144 := by
      exact_mod_cast hsep
    linarith

end FcBridges.KissingBridge
