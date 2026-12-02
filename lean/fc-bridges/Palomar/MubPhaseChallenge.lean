/-
Copyright 2026 Mar Allen P. Sugui.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Seven lower bounds for the number of mutually unbiased bases in Open Quantum Problem 13.
-/

@[expose] public section

open scoped BigOperators

namespace FcBridges.MubPhaseBridge

/-- A unitary matrix whose columns form an orthonormal basis of `ℂ^d`. -/
abbrev UMat (d : ℕ) := ↥(Matrix.unitaryGroup (Fin d) ℂ)

/-- Change-of-basis matrix whose entries are inner products of basis vectors. -/
def relativeUnitary {d : ℕ} (U V : UMat d) : _root_.Matrix (Fin d) (Fin d) ℂ :=
  star (U : _root_.Matrix (Fin d) (Fin d) ℂ) * (V : _root_.Matrix (Fin d) (Fin d) ℂ)

/-- Every cross-basis inner product has squared modulus equal to the reciprocal dimension. -/
def IsUnbiased {d : ℕ} (U V : UMat d) : Prop :=
  ∀ i j : Fin d, ‖relativeUnitary U V i j‖ ^ (2 : ℕ) = (d : ℝ)⁻¹

/-- Any two bases at distinct indices are mutually unbiased. -/
def IsMUBFamily {d k : ℕ} (B : Fin k → UMat d) : Prop :=
  Pairwise fun m n => IsUnbiased (B m) (B n)

/-- There are `k` pairwise mutually unbiased bases in complex dimension `d`. -/
def HasMUBs (d k : ℕ) : Prop :=
  ∃ B : Fin k → UMat d, IsMUBFamily B

theorem mub_dim12 : HasMUBs 12 5 := by
  sorry

theorem mub_dim36 : HasMUBs 36 7 := by
  sorry

theorem mub_dim48 : HasMUBs 48 6 := by
  sorry

theorem mub_dim96 : HasMUBs 96 6 := by
  sorry

theorem mub_dim108 : HasMUBs 108 7 := by
  sorry

theorem mub_dim192 : HasMUBs 192 6 := by
  sorry

theorem mub_dim648 : HasMUBs 648 10 := by
  sorry

end FcBridges.MubPhaseBridge
