/-
Copyright 2026 Mar Allen P. Sugui.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt

/-!
Spherical kissing configurations of 604 points in dimension 11 and 1,146 points in dimension 13
for OEIS A257479.
-/

@[expose] public section

open scoped BigOperators

namespace FcBridges.KissingBridge

/-- A kissing configuration of `N` unit vectors in `ℝ^d` with pairwise inner product at most `1/2`. -/
def IsKissingConfig (d N : ℕ) : Prop :=
  ∃ x : Fin N → EuclideanSpace ℝ (Fin d),
    (∀ i, ‖x i‖ = 1) ∧
    (∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ (1 / 2 : ℝ))

theorem kissing_11_config : IsKissingConfig 11 604 := by
  sorry

theorem kissing_13_config : IsKissingConfig 13 1146 := by
  sorry

end FcBridges.KissingBridge
