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
public import MubPhaseCertify

/-!
# Mathlib Bridge for Open Quantum Problem 13 (Mutually Unbiased Bases)

Embeds the cyclotomic integer ring `MubPhaseCertify.Cyc` (`ℤ[i, ω]`) into `ℂ` and bridges
`MubPhaseCertify.MuAtLeast d k` directly to `OpenQuantumProblem13.HasMUBs d k` from
`google-deepmind/formal-conjectures` (`FormalConjectures/OpenQuantumProblems/13.lean`),
certifying all seven lower bounds from `arXiv:2609.40311v1`:

- `mub_dim12 : HasMUBs 12 5`
- `mub_dim36 : HasMUBs 36 7`
- `mub_dim48 : HasMUBs 48 6`
- `mub_dim96 : HasMUBs 96 6`
- `mub_dim108 : HasMUBs 108 7`
- `mub_dim192 : HasMUBs 192 6`
- `mub_dim648 : HasMUBs 648 10`
-/

@[expose] public section

open scoped BigOperators
open MubPhaseCertify

namespace FcBridges.MubPhaseBridge

/-- Verbatim definitions from `FormalConjectures/OpenQuantumProblems/13.lean`. -/
abbrev UMat (d : ℕ) := ↥(Matrix.unitaryGroup (Fin d) ℂ)

def relativeUnitary {d : ℕ} (U V : UMat d) : _root_.Matrix (Fin d) (Fin d) ℂ :=
  star (U : _root_.Matrix (Fin d) (Fin d) ℂ) * (V : _root_.Matrix (Fin d) (Fin d) ℂ)

def IsUnbiased {d : ℕ} (U V : UMat d) : Prop :=
  ∀ i j : Fin d, ‖relativeUnitary U V i j‖ ^ (2 : ℕ) = (d : ℝ)⁻¹

def IsMUBFamily {d k : ℕ} (B : Fin k → UMat d) : Prop :=
  Pairwise fun m n => IsUnbiased (B m) (B n)

def HasMUBs (d k : ℕ) : Prop :=
  ∃ B : Fin k → UMat d, IsMUBFamily B

/-- Primitive cube root of unity `ω = (-1 + i√3) / 2` in `ℂ`. -/
private noncomputable def ωC : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

private lemma ωC_sq : ωC * ωC = -1 - ωC := by
  unfold ωC
  have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = (3 : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  rw [hsq, hI]
  ring

private lemma star_ωC : star ωC = -1 - ωC := by
  unfold ωC
  simp only [star_div₀, star_add, star_neg, star_one, star_mul', Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal, star_ofNat]
  ring

/-- Ring embedding `ℤ[i, ω] → ℂ`. -/
private noncomputable def toComplex (x : Cyc) : ℂ :=
  (x.a : ℂ) + (x.b : ℂ) * Complex.I + (x.c : ℂ) * ωC + (x.d : ℂ) * (Complex.I * ωC)

private lemma toComplex_zero : toComplex 0 = 0 := by
  change ((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I + ((0 : ℤ) : ℂ) * ωC +
    ((0 : ℤ) : ℂ) * (Complex.I * ωC) = 0
  simp

private lemma toComplex_ofInt (n : ℤ) : toComplex (Cyc.ofInt n) = (n : ℂ) := by
  simp [toComplex, Cyc.ofInt]

private lemma toComplex_add (x y : Cyc) : toComplex (x + y) = toComplex x + toComplex y := by
  simp only [toComplex, Cyc.add_a, Cyc.add_b, Cyc.add_c, Cyc.add_d, Int.cast_add]
  ring

private lemma toComplex_mul (x y : Cyc) : toComplex (x * y) = toComplex x * toComplex y := by
  simp only [toComplex, Cyc.mul_a, Cyc.mul_b, Cyc.mul_c, Cyc.mul_d,
    Int.cast_add, Int.cast_sub, Int.cast_mul]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hω : ωC ^ 2 = -1 - ωC := by rw [sq]; exact ωC_sq
  ring_nf
  simp only [hI, hω]
  ring

private lemma toComplex_conj (x : Cyc) : toComplex (Cyc.conj x) = star (toComplex x) := by
  simp only [toComplex, Cyc.conj, Int.cast_sub, Int.cast_neg, Int.cast_add,
    star_add, star_mul', star_ωC, Complex.star_def, map_intCast, Complex.conj_I]
  ring

private lemma toComplex_normSq (x : Cyc) :
    toComplex (Cyc.normSq x) = ((‖toComplex x‖ ^ (2 : ℕ) : ℝ) : ℂ) := by
  rw [Cyc.normSq, toComplex_mul, toComplex_conj]
  simpa [Complex.star_def, Complex.mul_conj'] using (Complex.conj_mul' (toComplex x))

private lemma toComplex_csum {ι : Type} (rows : List ι) (f : ι → Cyc) :
    toComplex (csum rows f) = (rows.map fun r => toComplex (f r)).sum := by
  induction rows with
  | nil => simpa using toComplex_zero
  | cons a rows ih =>
    simp only [csum_cons, List.map_cons, List.sum_cons, toComplex_add, ih]

/-- General bridge from `MubPhaseCertify.MuAtLeast d k` to `OpenQuantumProblem13.HasMUBs d k`. -/
theorem hasMUBs_of_muAtLeast {d k : ℕ} (h : MuAtLeast d k) : HasMUBs d k := by
  classical
  rcases h with ⟨ι, hdec, rows, A, s, hMUB⟩
  have hlen : rows.length = d := by
    have := hMUB.dimension_eq
    omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 0 < (d : ℤ) := hMUB.dimension_pos
    exact_mod_cast this
  let e : Fin d ≃ ι :=
    { toFun := fun i => rows.get (i.cast hlen.symm)
      invFun := fun x =>
        let idx := rows.idxOf x
        ⟨idx, by
          have hlt : idx < rows.length := List.idxOf_lt_length_of_mem (hMUB.complete x)
          omega⟩
      left_inv := fun i => by
        ext
        simp [List.Nodup.idxOf_getElem hMUB.nodup]
      right_inv := fun x => by
        simp [List.getElem_idxOf] }
  have hsum_eq : ∀ g : ι → ℂ, (∑ i : Fin d, g (e i)) = (rows.map g).sum := by
    intro g
    have hmap : (List.finRange d).map (fun i => g (e i)) = rows.map g := by
      apply List.ext_getElem
      · simp [hlen]
      · intro n hn1 hn2
        simp [e]
    rw [← hmap]
    exact (Fin.sum_univ_def _).symm
  let rawU (b : Fin k) : _root_.Matrix (Fin d) (Fin d) ℂ :=
    fun r c => (((Real.sqrt (s b : ℝ))⁻¹ : ℝ) : ℂ) * toComplex (A b (e r) (e c))
  have hs_pos : ∀ b : Fin k, (0 : ℝ) < (s b : ℝ) := fun b => by
    exact_mod_cast hMUB.scale_pos b
  have hprod : ∀ (b c : Fin k) (u v : Fin d),
      (star (rawU b) * rawU c) u v =
        (((Real.sqrt (s b : ℝ))⁻¹ * (Real.sqrt (s c : ℝ))⁻¹ : ℝ) : ℂ) *
          toComplex (inner rows (A b) (A c) (e u) (e v)) := by
    intro b c u v
    rw [_root_.Matrix.mul_apply]
    rw [inner, toComplex_csum, ← hsum_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [_root_.Matrix.star_apply]
    simp only [rawU, star_mul', toComplex_mul, toComplex_conj, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  have hunitary : ∀ b : Fin k, rawU b ∈ _root_.Matrix.unitaryGroup (Fin d) ℂ := by
    intro b
    rw [_root_.Matrix.mem_unitaryGroup_iff']
    ext u v
    rw [hprod b b u v, hMUB.orthogonal b (e u) (e v)]
    have hsqrt_sq : (Real.sqrt (s b : ℝ))⁻¹ * (Real.sqrt (s b : ℝ))⁻¹ = (s b : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt (hs_pos b))]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, toComplex_ofInt, _root_.Matrix.one_apply_eq]
      rw [hsqrt_sq]
      have hne : (s b : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (hs_pos b)
      push_cast
      exact inv_mul_cancel₀ hne
    · have hene : e u ≠ e v := fun h => huv (e.injective h)
      simp only [ite_eq_right hene, toComplex_zero, mul_zero, _root_.Matrix.one_apply_ne huv]
  let B : Fin k → UMat d := fun b => ⟨rawU b, hunitary b⟩
  refine ⟨B, ?_⟩
  intro b c hbc u v
  change ‖(star (rawU b) * rawU c) u v‖ ^ (2 : ℕ) = (d : ℝ)⁻¹
  rw [hprod b c u v, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hscale_sq :
      ((Real.sqrt (s b : ℝ))⁻¹ * (Real.sqrt (s c : ℝ))⁻¹) ^ (2 : ℕ) =
        ((s b : ℝ) * (s c : ℝ))⁻¹ := by
    rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt (le_of_lt (hs_pos b)),
      Real.sq_sqrt (le_of_lt (hs_pos c)), mul_inv]
  rw [hscale_sq]
  have hub := congrArg toComplex (hMUB.unbiased b c hbc (e u) (e v))
  rw [toComplex_mul, toComplex_ofInt, toComplex_normSq, toComplex_ofInt] at hub
  have hubR : (d : ℝ) * ‖toComplex (inner rows (A b) (A c) (e u) (e v))‖ ^ (2 : ℕ) =
      (s b : ℝ) * (s c : ℝ) := by
    have hcast : (((d : ℝ) * ‖toComplex (inner rows (A b) (A c) (e u) (e v))‖ ^ (2 : ℕ) : ℝ) : ℂ) =
        (((s b : ℝ) * (s c : ℝ) : ℝ) : ℂ) := by
      simpa [Int.cast_mul] using hub
    exact Complex.ofReal_injective hcast
  have hsb : (s b : ℝ) ≠ 0 := ne_of_gt (hs_pos b)
  have hsc : (s c : ℝ) ≠ 0 := ne_of_gt (hs_pos c)
  have hdne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hnorm : ‖toComplex (inner rows (A b) (A c) (e u) (e v))‖ ^ (2 : ℕ) =
      ((s b : ℝ) * (s c : ℝ)) / (d : ℝ) := by
    field_simp [hdne]
    linarith [hubR]
  rw [hnorm]
  field_simp [hsb, hsc, hdne]

theorem mub_dim12 : HasMUBs 12 5 := hasMUBs_of_muAtLeast MubPhaseCertify.mub_dim12
theorem mub_dim36 : HasMUBs 36 7 := hasMUBs_of_muAtLeast MubPhaseCertify.mub_dim36
theorem mub_dim48 : HasMUBs 48 6 := hasMUBs_of_muAtLeast MubPhaseCertify.mub_dim48
theorem mub_dim96 : HasMUBs 96 6 := hasMUBs_of_muAtLeast MubPhaseCertify.mub_dim96
theorem mub_dim108 : HasMUBs 108 7 := hasMUBs_of_muAtLeast MubPhaseCertify.mub_dim108
theorem mub_dim192 : HasMUBs 192 6 := hasMUBs_of_muAtLeast MubPhaseCertify.mub_dim192
theorem mub_dim648 : HasMUBs 648 10 := hasMUBs_of_muAtLeast MubPhaseCertify.mub_dim648

end FcBridges.MubPhaseBridge
