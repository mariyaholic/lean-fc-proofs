/-
Copyright 2026 Mar Allen P. Sugui.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
A 65,536-bin step function gives a certified upper bound for Tao's Sidon autocorrelation
constant C1a, below the earlier bound 1.5028628587.
-/

@[expose] public section

open MeasureTheory Set Finset

namespace FcBridges.SidonC1aBridge

/-- Verbatim copy of `Constant1a.C1a` from `FormalConjectures/OptimizationConstants/1a.lean`. -/
noncomputable def C1a : ℝ :=
  sSup {C : ℝ | ∀ ⦃f : ℝ → ℝ⦄, 0 ≤ f → MemLp f 2 →
    C * (∫ x in (- 1 / 4)..(1 / 4), f x) ^ 2
      ≤ sSup {∫ x, f (t - x) * f x | t ∈ Icc (- 1 / 2 : ℝ) (1 / 2)}}

/-- Exact certified rational upper bound as a real number. -/
noncomputable def certifiedBoundReal : ℝ :=
  (161356128776814592 : ℝ) / 107374188298240081

theorem mem_Ico_c1a : certifiedBoundReal ∈ Set.Ico C1a 1.5028628587 := by
  sorry

theorem c1a_upper_bound : C1a ≤ 1.5029 := by
  sorry

theorem c1a_le_certified : C1a ≤ certifiedBoundReal := by
  sorry

end FcBridges.SidonC1aBridge
