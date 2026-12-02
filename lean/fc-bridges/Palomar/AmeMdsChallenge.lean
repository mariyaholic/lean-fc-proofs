/-
Copyright 2026 Mar Allen P. Sugui.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic

/-!
Four existence cases for absolutely maximally entangled pure states in Open Quantum Problem 35.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace FcBridges.AmeMdsBridge

/-- A computational basis label for `n` parties of local dimension `d`. -/
abbrev Config (n d : ℕ) := Fin n → Fin d

/-- The complex Hilbert space indexed by the joint computational basis. -/
abbrev StateVector (n d : ℕ) := EuclideanSpace ℂ (Config n d)

/-- Form a state vector from its computational basis amplitudes. -/
abbrev mkStateVector {n d : ℕ} (ψ : Config n d → ℂ) : StateVector n d :=
  WithLp.toLp 2 ψ

/-- A state vector has norm one. -/
def IsNormalized {n d : ℕ} (ψ : StateVector n d) : Prop :=
  ‖ψ‖ = 1

/-- Relabel the parties of a computational basis configuration. -/
def permuteConfig {n d : ℕ} (π : Equiv.Perm (Fin n)) (x : Config n d) : Config n d :=
  fun i => x (π i)

/-- Relabel the parties of a state vector through its amplitude function. -/
def permuteState {n d : ℕ} (π : Equiv.Perm (Fin n)) (ψ : StateVector n d) : StateVector n d :=
  mkStateVector fun x => ψ.ofLp (permuteConfig π x)

/-- Concatenate configurations of the first `m` and remaining `n - m` parties. -/
def combineFirst {n d : ℕ} (m : ℕ) (hm : m ≤ n)
    (x : Config m d) (y : Config (n - m) d) : Config n d :=
  fun i =>
    if hi : i.1 < m then
      x ⟨i.1, hi⟩
    else
      y ⟨i.1 - m, Nat.sub_lt_sub_right (Nat.le_of_not_gt hi) i.2⟩

/-- Reduce a pure state to its first `m` parties by tracing out the rest. -/
noncomputable def reducedDensityFirst {n d : ℕ} (m : ℕ) (hm : m ≤ n) (ψ : StateVector n d) :
    Matrix (Config m d) (Config m d) ℂ :=
  fun x y =>
    ∑ z : Config (n - m) d,
      ψ.ofLp (combineFirst (n := n) (d := d) m hm x z) *
        star (ψ.ofLp (combineFirst (n := n) (d := d) m hm y z))

/-- The identity density matrix divided by the dimension of the subsystem. -/
noncomputable def maximallyMixed (m d : ℕ) :
    Matrix (Config m d) (Config m d) ℂ :=
  ((Fintype.card (Config m d) : ℂ)⁻¹) •
    (1 : Matrix (Config m d) (Config m d) ℂ)

/-- The reduction to the first `m` parties is maximally mixed. -/
def HasMaximallyMixedFirstReduction {n d : ℕ} (m : ℕ) (hm : m ≤ n)
    (ψ : StateVector n d) : Prop :=
  reducedDensityFirst (n := n) (d := d) m hm ψ = maximallyMixed m d

/-- A normalized pure state is maximally mixed on every subset of `⌊n/2⌋` parties. -/
def IsAME {n d : ℕ} (ψ : StateVector n d) : Prop :=
  IsNormalized ψ ∧
    ∀ π : Equiv.Perm (Fin n),
      HasMaximallyMixedFirstReduction (n := n) (d := d)
        (n / 2) (Nat.div_le_self n 2) (permuteState π ψ)

/-- There is an absolutely maximally entangled pure state on `n` parties of local dimension `d`. -/
def ExistsAME (n d : ℕ) : Prop :=
  ∃ ψ : StateVector n d, IsAME (n := n) (d := d) ψ

theorem ame_17_11_exists : ExistsAME 17 11 := by
  sorry

theorem ame_18_11_exists : ExistsAME 18 11 := by
  sorry

theorem ame_17_13_exists : ExistsAME 17 13 := by
  sorry

theorem ame_18_13_exists : ExistsAME 18 13 := by
  sorry

end FcBridges.AmeMdsBridge
