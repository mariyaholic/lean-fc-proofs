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
public import AmeMdsCertify.Cert18_11
public import AmeMdsCertify.Cert18_13

/-!
# Mathlib Bridge for Open Quantum Problem 35 (Absolutely Maximally Entangled States)

Constructs the pure Weyl–Heisenberg stabilizer state associated with any isotropic additive
Pauli tableau of cardinality $p^n$ and minimum Hamming weight $> \lfloor n/2 \rfloor$ over
an odd prime local dimension $p$, proving `OpenQuantumProblem35.ExistsAME n p` verbatim from
`google-deepmind/formal-conjectures` (`FormalConjectures/OpenQuantumProblems/35.lean`).

Applying the general bridge to the four Bevins–Bidav (`arXiv:2608.05781v2`) stabilizer
tableaux not yet recorded in `35.lean` yields:
- `ame_18_11_exists : ExistsAME 18 11`
- `ame_17_11_exists : ExistsAME 17 11`
- `ame_18_13_exists : ExistsAME 18 13`
- `ame_17_13_exists : ExistsAME 17 13`
-/

@[expose] public section

open scoped BigOperators Matrix

namespace FcBridges.AmeMdsBridge

abbrev Elt (p : ℕ) := AmeMdsCertify.Elt p
abbrev Word (p n : ℕ) := AmeMdsCertify.Pauli.Word p n

/-! ## Verbatim definitions from `FormalConjectures/OpenQuantumProblems/35.lean` -/

abbrev Config (n d : ℕ) := Fin n → Fin d

abbrev StateVector (n d : ℕ) := EuclideanSpace ℂ (Config n d)

abbrev mkStateVector {n d : ℕ} (ψ : Config n d → ℂ) : StateVector n d :=
  WithLp.toLp 2 ψ

def IsNormalized {n d : ℕ} (ψ : StateVector n d) : Prop :=
  ‖ψ‖ = 1

def permuteConfig {n d : ℕ} (π : Equiv.Perm (Fin n)) (x : Config n d) : Config n d :=
  fun i => x (π i)

def permuteState {n d : ℕ} (π : Equiv.Perm (Fin n)) (ψ : StateVector n d) : StateVector n d :=
  mkStateVector fun x => ψ.ofLp (permuteConfig π x)

def combineFirst {n d : ℕ} (m : ℕ) (hm : m ≤ n)
    (x : Config m d) (y : Config (n - m) d) : Config n d :=
  fun i =>
    if hi : i.1 < m then
      x ⟨i.1, hi⟩
    else
      y ⟨i.1 - m, Nat.sub_lt_sub_right (Nat.le_of_not_gt hi) i.2⟩

noncomputable def reducedDensityFirst {n d : ℕ} (m : ℕ) (hm : m ≤ n) (ψ : StateVector n d) :
    Matrix (Config m d) (Config m d) ℂ :=
  fun x y =>
    ∑ z : Config (n - m) d,
      ψ.ofLp (combineFirst (n := n) (d := d) m hm x z) *
        star (ψ.ofLp (combineFirst (n := n) (d := d) m hm y z))

noncomputable def maximallyMixed (m d : ℕ) :
    Matrix (Config m d) (Config m d) ℂ :=
  ((Fintype.card (Config m d) : ℂ)⁻¹) •
    (1 : Matrix (Config m d) (Config m d) ℂ)

def HasMaximallyMixedFirstReduction {n d : ℕ} (m : ℕ) (hm : m ≤ n)
    (ψ : StateVector n d) : Prop :=
  reducedDensityFirst (n := n) (d := d) m hm ψ = maximallyMixed m d

def IsAME {n d : ℕ} (ψ : StateVector n d) : Prop :=
  IsNormalized ψ ∧
    ∀ π : Equiv.Perm (Fin n),
      HasMaximallyMixedFirstReduction (n := n) (d := d)
        (n / 2) (Nat.div_le_self n 2) (permuteState π ψ)

def ExistsAME (n d : ℕ) : Prop :=
  ∃ ψ : StateVector n d, IsAME (n := n) (d := d) ψ

/-! ## Weyl–Heisenberg operators for odd local dimension `p = q + 1` -/

section WeylHeisenberg

/-- Primitive `(q+1)`-th root of unity `ω(a) = exp(2πi a / (q+1))`. -/
private noncomputable def phase (q : ℕ) (a : ZMod (q + 1)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / ((q + 1 : ℕ) : ℂ))

private lemma phase_zero (q : ℕ) : phase q 0 = 1 := by
  simp [phase]

private lemma phase_add (q : ℕ) (a b : ZMod (q + 1)) :
    phase q (a + b) = phase q a * phase q b := by
  unfold phase
  rw [← Complex.exp_add]
  have hp : ((q + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
  have hmod : (a + b).val = (a.val + b.val) % (q + 1) := rfl
  rw [hmod]
  have hdiv : ((a.val : ℂ) + (b.val : ℂ)) = (((a.val + b.val) % (q + 1) : ℕ) : ℂ) +
      ((q + 1 : ℕ) : ℂ) * (((a.val + b.val) / (q + 1) : ℕ) : ℂ) := by
    have hN : a.val + b.val = (a.val + b.val) % (q + 1) + (q + 1) * ((a.val + b.val) / (q + 1)) :=
      (Nat.mod_add_div (a.val + b.val) (q + 1)).symm
    exact_mod_cast hN
  set k : ℤ := -(((a.val + b.val) / (q + 1) : ℕ) : ℤ)
  have hkC : (k : ℂ) = -(((a.val + b.val) / (q + 1) : ℕ) : ℂ) := by
    dsimp [k]; push_cast; rfl
  have hnum : (((a.val + b.val) % (q + 1) : ℕ) : ℂ) =
      (a.val : ℂ) + (b.val : ℂ) - ((q + 1 : ℕ) : ℂ) * (((a.val + b.val) / (q + 1) : ℕ) : ℂ) := by
    linear_combination -hdiv
  have harg :
      2 * Real.pi * Complex.I * (((a.val + b.val) % (q + 1) : ℕ) : ℂ) / ((q + 1 : ℕ) : ℂ) =
        (2 * Real.pi * Complex.I * (a.val : ℂ) / ((q + 1 : ℕ) : ℂ) +
         2 * Real.pi * Complex.I * (b.val : ℂ) / ((q + 1 : ℕ) : ℂ)) +
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hkC, hnum]
    field_simp [hp]
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma phase_neg (q : ℕ) (a : ZMod (q + 1)) :
    phase q (-a) = star (phase q a) := by
  have h1 : phase q (-a) * phase q a = 1 := by
    rw [← phase_add, neg_add_cancel, phase_zero]
  have hnorm : star (phase q a) * phase q a = 1 := by
    unfold phase
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have hconj : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (a.val : ℂ) / ((q + 1 : ℕ) : ℂ)) =
        -(2 * Real.pi * Complex.I * (a.val : ℂ) / ((q + 1 : ℕ) : ℂ)) := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
      ring
    rw [hconj, neg_add_cancel, Complex.exp_zero]
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h1.trans hnorm.symm)

private lemma phase_ne_one {q : ℕ} {a : ZMod (q + 1)} (ha : a ≠ 0) :
    phase q a ≠ 1 := by
  intro heq
  unfold phase at heq
  rw [Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨k, hk⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have hp' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero h2 hp') Complex.I_ne_zero
  have hp : ((q + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
  have hmul : (a.val : ℂ) = (k : ℂ) * ((q + 1 : ℕ) : ℂ) := by
    have h1 : 2 * Real.pi * Complex.I * ((a.val : ℂ) / ((q + 1 : ℕ) : ℂ)) =
        2 * Real.pi * Complex.I * (k : ℂ) := by
      calc 2 * Real.pi * Complex.I * ((a.val : ℂ) / ((q + 1 : ℕ) : ℂ))
          = 2 * Real.pi * Complex.I * (a.val : ℂ) / ((q + 1 : ℕ) : ℂ) := by ring
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
    exact (div_eq_iff hp).mp (mul_left_cancel₀ hpi h1)
  have hZ : (a.val : ℤ) = k * ((q + 1 : ℕ) : ℤ) := by exact_mod_cast hmul
  have ha0 : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha (Fin.ext h))
  have halt : a.val < q + 1 := a.isLt
  have hk0 : k = 0 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · have : k ≤ -1 := by omega
      have : k * ((q + 1 : ℕ) : ℤ) ≤ -((q + 1 : ℕ) : ℤ) := by nlinarith
      omega
    · have : 1 ≤ k := by omega
      have : ((q + 1 : ℕ) : ℤ) ≤ k * ((q + 1 : ℕ) : ℤ) := by nlinarith
      omega
  subst hk0
  omega

private lemma sum_phase_eq_zero {q : ℕ} {b : ZMod (q + 1)} (hb : b ≠ 0) :
    ∑ x : ZMod (q + 1), phase q (b * x) = 0 := by
  have hshift : (∑ x : ZMod (q + 1), phase q (b * x)) =
      phase q b * ∑ x : ZMod (q + 1), phase q (b * x) := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addRight (1 : ZMod (q + 1))) _ _ ?_).symm
    intro x
    change phase q b * phase q (b * x) = phase q (b * (x + 1))
    rw [mul_add, mul_one, phase_add, mul_comm]
  have hfac : (phase q b - 1) * ∑ x : ZMod (q + 1), phase q (b * x) = 0 := by
    linear_combination -hshift
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (phase_ne_one hb))

/-- Multiplicative inverse of `2` modulo an odd modulus `q + 1`. -/
private def inv2 (q : ℕ) : ZMod (q + 1) :=
  ⟨((q + 2) / 2) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩

private lemma two_mul_inv2 {q : ℕ} (hodd : (q + 1) % 2 = 1) :
    (2 : ZMod (q + 1)) * inv2 q = 1 := by
  apply Fin.ext
  by_cases hq : q = 0
  · subst hq; decide
  · change (2 % (q + 1) * (((q + 2) / 2) % (q + 1))) % (q + 1) = 1 % (q + 1)
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod]
    have h2 : 2 * ((q + 2) / 2) = q + 2 := by omega
    rw [h2, show q + 2 = (q + 1) + 1 by omega, Nat.add_mod_left]

private lemma phase_fin_sum {q n : ℕ} (f : Fin n → ZMod (q + 1)) :
    phase q (∑ i : Fin n, f i) = ∏ i : Fin n, phase q (f i) := by
  classical
  have hgen : ∀ s : Finset (Fin n), phase q (∑ i ∈ s, f i) = ∏ i ∈ s, phase q (f i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [phase_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, phase_add, ih]
  exact hgen Finset.univ

private lemma list_ofFn_sum_eq_finset_sum {q n : ℕ} (f : Fin n → ZMod (q + 1)) :
    (List.ofFn f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

/-- Identity map viewing `Fin (q + 1)` as `ZMod (q + 1)` for ring arithmetic. -/
private def toZ {q : ℕ} (x : Fin (q + 1)) : ZMod (q + 1) := x

/-- Single-site Weyl–Heisenberg matrix `W₁(a, b)_{x, y} = δ_{x, y + a} ω^{inv2 · a · b + b · y}`. -/
private noncomputable def W1 (q : ℕ) (u : Elt (q + 1)) (x y : Fin (q + 1)) : ℂ :=
  let a : ZMod (q + 1) := toZ u.1
  let b : ZMod (q + 1) := toZ u.2
  if toZ x = toZ y + a then phase q (inv2 q * a * b + b * toZ y) else 0

private lemma W1_zero (q : ℕ) (x y : Fin (q + 1)) :
    W1 q (0 : Elt (q + 1)) x y = if x = y then 1 else 0 := by
  change (if toZ x = toZ y + (0 : ZMod (q + 1)) then
      phase q (inv2 q * 0 * 0 + 0 * toZ y) else 0) = _
  rw [add_zero, mul_zero, zero_mul, zero_add, phase_zero]
  rfl

private lemma W1_conjTranspose {q : ℕ} (hodd : (q + 1) % 2 = 1)
    (u : Elt (q + 1)) (x y : Fin (q + 1)) :
    star (W1 q u y x) = W1 q (-u) x y := by
  let a : ZMod (q + 1) := toZ u.1
  let b : ZMod (q + 1) := toZ u.2
  let x' : ZMod (q + 1) := toZ x
  let y' : ZMod (q + 1) := toZ y
  change star (if y' = x' + a then phase q (inv2 q * a * b + b * x') else 0) =
    if x' = y' + -a then phase q (inv2 q * -a * -b + -b * y') else 0
  have heq : (y' = x' + a) ↔ (x' = y' + -a) := by
    constructor <;> intro h
    · linear_combination -h
    · linear_combination -h
  by_cases h : y' = x' + a
  · have h' : x' = y' + -a := heq.mp h
    rw [ite_eq_left h, ite_eq_left h', ← phase_neg]
    congr 1
    rw [h]
    have h2 := two_mul_inv2 hodd
    have hmul : inv2 q * a * b + inv2 q * a * b = a * b := by
      calc inv2 q * a * b + inv2 q * a * b
          = ((2 : ZMod (q + 1)) * inv2 q) * (a * b) := by ring
        _ = 1 * (a * b) := by rw [h2]
        _ = a * b := one_mul _
    linear_combination -hmul
  · have h' : ¬ (x' = y' + -a) := fun hc => h (heq.mpr hc)
    rw [ite_eq_right h, ite_eq_right h', star_zero]

private lemma W1_mul {q : ℕ} (hodd : (q + 1) % 2 = 1)
    (u v : Elt (q + 1)) (x z : Fin (q + 1)) :
    (∑ y : Fin (q + 1), W1 q u x y * W1 q v y z) =
      phase q (inv2 q * (toZ u.1 * -(toZ v.2) + toZ u.2 * toZ v.1)) * W1 q (u + v) x z := by
  let ua : ZMod (q + 1) := toZ u.1
  let ub : ZMod (q + 1) := toZ u.2
  let va : ZMod (q + 1) := toZ v.1
  let vb : ZMod (q + 1) := toZ v.2
  let x' : ZMod (q + 1) := toZ x
  let z' : ZMod (q + 1) := toZ z
  let y0 : Fin (q + 1) := z' + va
  have hy0 : toZ y0 = z' + va := rfl
  have hsum : (∑ y : Fin (q + 1), W1 q u x y * W1 q v y z) =
      W1 q u x y0 * W1 q v y0 z := by
    rw [Finset.sum_eq_single y0]
    · intro y _ hne
      have hne' : toZ y ≠ z' + va := fun heq => hne (Fin.ext (congrArg Fin.val heq))
      change W1 q u x y * (if toZ y = z' + va then _ else 0) = 0
      rw [ite_eq_right hne', mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  rw [hsum]
  change (if x' = (z' + va) + ua then phase q (inv2 q * ua * ub + ub * (z' + va)) else 0) *
      (if z' + va = z' + va then phase q (inv2 q * va * vb + vb * z') else 0) =
    phase q (inv2 q * (ua * -vb + ub * va)) *
      (if x' = z' + (ua + va) then phase q (inv2 q * (ua + va) * (ub + vb) + (ub + vb) * z') else 0)
  have hcond : (x' = (z' + va) + ua) ↔ (x' = z' + (ua + va)) := by
    constructor <;> intro h <;> rw [h] <;> ring
  by_cases hx : x' = (z' + va) + ua
  · have hx' : x' = z' + (ua + va) := hcond.mp hx
    rw [ite_eq_left hx, ite_eq_left rfl, ite_eq_left hx', ← phase_add, ← phase_add]
    congr 1
    have h2 := two_mul_inv2 hodd
    have hhalf : (2 : ZMod (q + 1)) * inv2 q * (ub * va) = ub * va := by rw [h2, one_mul]
    linear_combination -hhalf
  · have hx' : ¬ (x' = z' + (ua + va)) := fun hc => hx (hcond.mpr hc)
    rw [ite_eq_right hx, ite_eq_right hx', zero_mul, mul_zero]

private lemma W1_trace (q : ℕ) (u : Elt (q + 1)) :
    (∑ x : Fin (q + 1), W1 q u x x) = if u = (0 : Elt (q + 1)) then ((q + 1 : ℕ) : ℂ) else 0 := by
  by_cases hu : u = (0 : Elt (q + 1))
  · subst hu
    simp [W1_zero]
  · rw [ite_eq_right hu]
    let a : ZMod (q + 1) := toZ u.1
    let b : ZMod (q + 1) := toZ u.2
    by_cases h1 : a = 0
    · have h2 : b ≠ 0 := fun hb => hu (Prod.ext h1 hb)
      have hterm : ∀ x : Fin (q + 1), W1 q u x x = phase q (b * toZ x) := by
        intro x
        change (if toZ x = toZ x + a then phase q (inv2 q * a * b + b * toZ x) else 0) = _
        rw [h1, add_zero, ite_eq_left rfl, mul_zero, zero_mul, zero_add]
      simp_rw [hterm]
      exact sum_phase_eq_zero h2
    · have hterm : ∀ x : Fin (q + 1), W1 q u x x = 0 := by
        intro x
        change (if toZ x = toZ x + a then _ else 0) = 0
        have hne : toZ x ≠ toZ x + a := by
          intro heq
          have : (0 : ZMod (q + 1)) = a := by linear_combination heq
          exact h1 this.symm
        rw [ite_eq_right hne]
      simp [hterm]

/-- `n`-party Weyl–Heisenberg operator `W(v) = ⨂_i W₁(v_i)`. -/
private noncomputable def W {q n : ℕ} (v : Word (q + 1) n) :
    Matrix (Config n (q + 1)) (Config n (q + 1)) ℂ :=
  fun x y => ∏ i : Fin n, W1 q (v i) (x i) (y i)

private lemma W_zero {q n : ℕ} :
    W (q := q) (n := n) (fun _ => 0) = 1 := by
  ext x y
  unfold W
  simp_rw [W1_zero]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [Matrix.one_apply_ne hxy]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private lemma W_conjTranspose {q n : ℕ} (hodd : (q + 1) % 2 = 1) (v : Word (q + 1) n) :
    (W v)ᴴ = W (fun i => -v i) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, W, star_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact W1_conjTranspose hodd (v i) (x i) (y i)

private lemma W_mul {q n : ℕ} (hodd : (q + 1) % 2 = 1) (v w : Word (q + 1) n) :
    W v * W w = phase q (inv2 q * toZ (AmeMdsCertify.Pauli.pairing v w)) •
      W (fun i => v i + w i) := by
  ext x z
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, W]
  have hprod : (∑ y : Config n (q + 1), (∏ i : Fin n, W1 q (v i) (x i) (y i)) *
      (∏ i : Fin n, W1 q (w i) (y i) (z i))) =
      ∏ i : Fin n, ∑ y : Fin (q + 1), W1 q (v i) (x i) y * W1 q (w i) y (z i) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun i y => W1 q (v i) (x i) y * W1 q (w i) y (z i))).symm
  rw [hprod]
  simp_rw [W1_mul hodd]
  rw [Finset.prod_mul_distrib]
  congr 1
  symm
  unfold AmeMdsCertify.Pauli.pairing
  change phase q (inv2 q * (List.ofFn fun i =>
    toZ (v i).1 * -(toZ (w i).2) + toZ (v i).2 * toZ (w i).1 : List (ZMod (q + 1))).sum) = _
  rw [list_ofFn_sum_eq_finset_sum, Finset.mul_sum, phase_fin_sum]

private lemma W_trace {q n : ℕ} (v : Word (q + 1) n) :
    Matrix.trace (W v) = if v = (fun _ => 0) then (((q + 1) ^ n : ℕ) : ℂ) else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, W]
  rw [← Fintype.prod_sum (fun i (x : Fin (q + 1)) => W1 q (v i) x x)]
  simp_rw [W1_trace]
  by_cases hv : v = (fun _ => 0)
  · subst hv
    simp
  · rw [ite_eq_right hv]
    have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Any isotropic additive Pauli subgroup of size `(q+1)^n` and distance `≥ ⌊n/2⌋ + 1` yields `ExistsAME n (q+1)`. -/
private theorem existsAME_of_subgroup {q n : ℕ} (hodd : (q + 1) % 2 = 1)
    (L : Finset (Word (q + 1) n))
    (hcard : L.card = (q + 1) ^ n)
    (hzero : (fun _ => 0) ∈ L)
    (hadd : ∀ v ∈ L, ∀ w ∈ L, (fun i => v i + w i) ∈ L)
    (hneg : ∀ v ∈ L, (fun i => -v i) ∈ L)
    (hcomm : ∀ v ∈ L, ∀ w ∈ L, AmeMdsCertify.Pauli.pairing v w = 0)
    (hdist : ∀ w ∈ L, w ≠ (fun _ => 0) → n / 2 + 1 ≤ AmeMdsCertify.hammingWeight w) :
    ExistsAME n (q + 1) := by
  classical
  have hp_ne : q + 1 ≠ 0 := Nat.succ_ne_zero q
  have hpn_ne : (((q + 1) ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n hp_ne)
  let P : Matrix (Config n (q + 1)) (Config n (q + 1)) ℂ :=
    ((((q + 1 : ℕ) : ℂ) ^ n)⁻¹) • ∑ v ∈ L, W v
  have hP_herm : Pᴴ = P := by
    simp only [P, Matrix.conjTranspose_smul, Complex.star_def, map_inv₀, map_pow,
      map_natCast, Matrix.conjTranspose_sum]
    congr 1
    refine Finset.sum_nbij' (fun v => fun i => -v i) (fun v => fun i => -v i) ?_ ?_ ?_ ?_ ?_
    · exact fun v hv => hneg v hv
    · exact fun v hv => hneg v hv
    · intro v _; funext i; exact neg_neg (v i)
    · intro v _; funext i; exact neg_neg (v i)
    · intro v _; exact W_conjTranspose hodd v
  have hP_idem : P * P = P := by
    have hmul_sum : (∑ v ∈ L, W v) * (∑ w ∈ L, W w) = ∑ v ∈ L, ∑ w ∈ L, W v * W w := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.mul_sum]
    have hinner : ∀ v ∈ L, ∑ w ∈ L, W v * W w = ∑ u ∈ L, W u := by
      intro v hv
      have hterm : ∀ w ∈ L, W v * W w = W (fun i => v i + w i) := by
        intro w hw
        rw [W_mul hodd v w, hcomm v hv w hw]
        change phase q (inv2 q * (0 : ZMod (q + 1))) • W (fun i => v i + w i) = _
        rw [mul_zero, phase_zero, one_smul]
      rw [Finset.sum_congr rfl hterm]
      refine Finset.sum_nbij' (fun w => fun i => v i + w i) (fun u => fun i => -v i + u i) ?_ ?_ ?_ ?_ ?_
      · exact fun w hw => hadd v hv w hw
      · exact fun u hu => hadd _ (hneg v hv) u hu
      · intro w _; funext i
        apply Prod.ext
        · change -(toZ (v i).1) + (toZ (v i).1 + toZ (w i).1) = toZ (w i).1
          exact neg_add_cancel_left (toZ (v i).1) (toZ (w i).1)
        · change -(toZ (v i).2) + (toZ (v i).2 + toZ (w i).2) = toZ (w i).2
          exact neg_add_cancel_left (toZ (v i).2) (toZ (w i).2)
      · intro u _; funext i
        apply Prod.ext
        · change toZ (v i).1 + (-(toZ (v i).1) + toZ (u i).1) = toZ (u i).1
          exact add_neg_cancel_left (toZ (v i).1) (toZ (u i).1)
        · change toZ (v i).2 + (-(toZ (v i).2) + toZ (u i).2) = toZ (u i).2
          exact add_neg_cancel_left (toZ (v i).2) (toZ (u i).2)
      · intro _ _; rfl
    calc P * P
        = ((((q + 1 : ℕ) : ℂ) ^ n)⁻¹ * (((q + 1 : ℕ) : ℂ) ^ n)⁻¹) •
            ((∑ v ∈ L, W v) * (∑ w ∈ L, W w)) := by
          simp only [P, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = ((((q + 1 : ℕ) : ℂ) ^ n)⁻¹ * (((q + 1 : ℕ) : ℂ) ^ n)⁻¹) •
            (∑ v ∈ L, ∑ w ∈ L, W v * W w) := by rw [hmul_sum]
      _ = ((((q + 1 : ℕ) : ℂ) ^ n)⁻¹ * (((q + 1 : ℕ) : ℂ) ^ n)⁻¹) •
            (∑ _v ∈ L, ∑ u ∈ L, W u) := by rw [Finset.sum_congr rfl hinner]
      _ = P := by
          rw [Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
          simp only [P]
          congr 1
          have hpn' : (((q + 1 : ℕ) : ℂ) ^ n) ≠ 0 := by exact_mod_cast hpn_ne
          push_cast
          field_simp
  have hP_trace : Matrix.trace P = 1 := by
    simp only [P, Matrix.trace_smul, smul_eq_mul]
    have hsum : Matrix.trace (∑ v ∈ L, W v) = (((q + 1) ^ n : ℕ) : ℂ) := by
      rw [Matrix.trace_sum, Finset.sum_eq_single (fun _ => 0)]
      · rw [W_trace, ite_eq_left rfl]
      · intro v _ hne
        rw [W_trace, ite_eq_right hne]
      · intro hnot; exact False.elim (hnot hzero)
    rw [hsum]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast hpn_ne)
  -- Pick a diagonal entry with strictly positive real part.
  have hdiag_real : ∀ x : Config n (q + 1), P x x = ((P x x).re : ℂ) ∧ 0 ≤ (P x x).re := by
    intro x
    have hxx : P x x = ∑ y : Config n (q + 1), P x y * star (P x y) := by
      have h1 := congrFun (congrFun hP_idem x) x
      rw [Matrix.mul_apply] at h1
      rw [← h1]
      apply Finset.sum_congr rfl
      intro y _
      have hh := congrFun (congrFun hP_herm y) x
      simp only [Matrix.conjTranspose_apply] at hh
      rw [← hh]
    have hre : P x x = ((∑ y : Config n (q + 1), ‖P x y‖ ^ 2 : ℝ) : ℂ) := by
      rw [hxx]
      push_cast
      apply Finset.sum_congr rfl
      intro y _
      simpa [Complex.star_def] using (Complex.mul_conj' (P x y))
    refine ⟨?_, ?_⟩
    · rw [hre, Complex.ofReal_re]
    · rw [hre, Complex.ofReal_re]
      exact Finset.sum_nonneg (fun y _ => sq_nonneg _)
  have hex_pos : ∃ x₀ : Config n (q + 1), 0 < (P x₀ x₀).re := by
    by_contra hall
    push Not at hall
    have hsum_re : (Matrix.trace P).re = ∑ x : Config n (q + 1), (P x x).re := by
      simp [Matrix.trace, Matrix.diag_apply]
    have hle : (Matrix.trace P).re ≤ 0 := by
      rw [hsum_re]
      exact Finset.sum_nonpos (fun x _ => hall x)
    rw [hP_trace, Complex.one_re] at hle
    linarith
  rcases hex_pos with ⟨x₀, hx₀⟩
  let c : ℝ := Real.sqrt (P x₀ x₀).re
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hx₀
  have hc_sq : c ^ 2 = (P x₀ x₀).re := Real.sq_sqrt (le_of_lt hx₀)
  let ψ : StateVector n (q + 1) := mkStateVector fun x => P x x₀ / (c : ℂ)
  have hψ_norm_sq : ∑ x : Config n (q + 1), ‖ψ.ofLp x‖ ^ 2 = 1 := by
    have hterm : ∀ x : Config n (q + 1), ‖ψ.ofLp x‖ ^ 2 = ‖P x x₀‖ ^ 2 / c ^ 2 := by
      intro x
      simp [ψ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos, div_pow]
    simp_rw [hterm, ← Finset.sum_div]
    have hnum : (∑ x : Config n (q + 1), ‖P x x₀‖ ^ 2) = (P x₀ x₀).re := by
      have h1 := congrFun (congrFun hP_idem x₀) x₀
      rw [Matrix.mul_apply] at h1
      have h2 : ∑ x : Config n (q + 1), ((‖P x x₀‖ ^ 2 : ℝ) : ℂ) = P x₀ x₀ := by
        rw [← h1]
        apply Finset.sum_congr rfl
        intro x _
        have hh := congrFun (congrFun hP_herm x₀) x
        simp only [Matrix.conjTranspose_apply] at hh
        rw [← hh]
        simpa [Complex.star_def] using (Complex.conj_mul' (P x x₀)).symm
      have h3 : ((∑ x : Config n (q + 1), ‖P x x₀‖ ^ 2 : ℝ) : ℂ) = ((P x₀ x₀).re : ℂ) := by
        rw [← (hdiag_real x₀).1]
        simpa using h2
      exact Complex.ofReal_injective h3
    rw [hnum, hc_sq, div_self (ne_of_gt hx₀)]
  have hψ_norm : IsNormalized ψ := by
    unfold IsNormalized
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact hψ_norm_sq
    nlinarith [norm_nonneg ψ]
  -- Rank-one identity: `ψ x * star (ψ y) = P x y` for all `x, y`.
  have hrank1 : ∀ x y : Config n (q + 1), ψ.ofLp x * star (ψ.ofLp y) = P x y := by
    let Q : Matrix (Config n (q + 1)) (Config n (q + 1)) ℂ :=
      Matrix.of fun x y => ψ.ofLp x * star (ψ.ofLp y)
    have hQ_apply : ∀ x y, Q x y = ψ.ofLp x * star (ψ.ofLp y) := fun _ _ => rfl
    have hPQ : Matrix.trace (P * Q) = 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hQ_apply]
      have hstep : ∀ x : Config n (q + 1),
          (∑ y : Config n (q + 1), P x y * (ψ.ofLp y * star (ψ.ofLp x))) =
            ψ.ofLp x * star (ψ.ofLp x) := by
        intro x
        have hPψ : ∑ y : Config n (q + 1), P x y * ψ.ofLp y = ψ.ofLp x := by
          simp only [ψ, ← mul_div_assoc, ← Finset.sum_div]
          congr 1
          exact (congrFun (congrFun hP_idem x) x₀).trans rfl
        calc ∑ y : Config n (q + 1), P x y * (ψ.ofLp y * star (ψ.ofLp x))
            = (∑ y : Config n (q + 1), P x y * ψ.ofLp y) * star (ψ.ofLp x) := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro y _; ring
          _ = ψ.ofLp x * star (ψ.ofLp x) := by rw [hPψ]
      simp_rw [hstep]
      have hsum_cast : (∑ x : Config n (q + 1), ψ.ofLp x * star (ψ.ofLp x)) =
          ((∑ x : Config n (q + 1), ‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        apply Finset.sum_congr rfl
        intro x _
        simpa [Complex.star_def] using (Complex.mul_conj' (ψ.ofLp x))
      rw [hsum_cast, hψ_norm_sq, Complex.ofReal_one]
    have hQ_herm : Qᴴ = Q := by
      ext x y
      rw [Matrix.conjTranspose_apply, hQ_apply, hQ_apply]
      simp [mul_comm]
    have hQ_idem : Q * Q = Q := by
      ext x z
      rw [Matrix.mul_apply, hQ_apply]
      simp_rw [hQ_apply]
      calc ∑ y : Config n (q + 1), ψ.ofLp x * star (ψ.ofLp y) * (ψ.ofLp y * star (ψ.ofLp z))
          = ψ.ofLp x * (∑ y : Config n (q + 1), star (ψ.ofLp y) * ψ.ofLp y) * star (ψ.ofLp z) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro y _; ring
        _ = ψ.ofLp x * 1 * star (ψ.ofLp z) := by
            congr 2
            have hsum_cast : (∑ y : Config n (q + 1), star (ψ.ofLp y) * ψ.ofLp y) =
                ((∑ y : Config n (q + 1), ‖ψ.ofLp y‖ ^ 2 : ℝ) : ℂ) := by
              push_cast
              apply Finset.sum_congr rfl
              intro y _
              simpa [Complex.star_def] using (Complex.conj_mul' (ψ.ofLp y))
            rw [hsum_cast, hψ_norm_sq, Complex.ofReal_one]
        _ = ψ.ofLp x * star (ψ.ofLp z) := by ring
    have hQ_trace : Matrix.trace Q = 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, hQ_apply]
      have hsum_cast : (∑ x : Config n (q + 1), ψ.ofLp x * star (ψ.ofLp x)) =
          ((∑ x : Config n (q + 1), ‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        apply Finset.sum_congr rfl
        intro x _
        simpa [Complex.star_def] using (Complex.mul_conj' (ψ.ofLp x))
      rw [hsum_cast, hψ_norm_sq, Complex.ofReal_one]
    have hQP : Matrix.trace (Q * P) = 1 := by
      rw [Matrix.trace_mul_comm, hPQ]
    have hfrob : ∑ x : Config n (q + 1), ∑ y : Config n (q + 1), ‖(P - Q) x y‖ ^ 2 = 0 := by
      have htr : Matrix.trace ((P - Q) * (P - Q)ᴴ) = 0 := by
        rw [Matrix.conjTranspose_sub, hP_herm, hQ_herm, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.mul_sub, hP_idem, hQ_idem]
        simp only [Matrix.trace_sub, hP_trace, hQ_trace, hPQ, hQP]
        ring
      have hcast : ((∑ x : Config n (q + 1), ∑ y : Config n (q + 1), ‖(P - Q) x y‖ ^ 2 : ℝ) : ℂ) = 0 := by
        rw [← htr]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        push_cast
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        simpa [Complex.star_def] using (Complex.mul_conj' ((P - Q) x y)).symm
      exact Complex.ofReal_injective (by simpa using hcast)
    intro x y
    have hzero_x : ∑ y' : Config n (q + 1), ‖(P - Q) x y'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mp
        hfrob x (Finset.mem_univ x)
    have hzero_xy : ‖(P - Q) x y‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
        hzero_x y (Finset.mem_univ y)
    have hnorm0 : ‖(P - Q) x y‖ = 0 := by nlinarith [norm_nonneg ((P - Q) x y)]
    have hsub0 : P x y - Q x y = 0 := norm_eq_zero.mp hnorm0
    exact (sub_eq_zero.mp hsub0).symm
  -- Verify maximally mixed reduction on every half-size permutation.
  refine ⟨ψ, hψ_norm, fun π => ?_⟩
  ext x y
  unfold reducedDensityFirst maximallyMixed permuteState mkStateVector
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hrew : ∀ z : Config (n - n / 2) (q + 1),
      ψ.ofLp (permuteConfig π (combineFirst (n / 2) (Nat.div_le_self n 2) x z)) *
        star (ψ.ofLp (permuteConfig π (combineFirst (n / 2) (Nat.div_le_self n 2) y z))) =
      P (permuteConfig π (combineFirst (n / 2) (Nat.div_le_self n 2) x z))
        (permuteConfig π (combineFirst (n / 2) (Nat.div_le_self n 2) y z)) :=
    fun z => hrank1 _ _
  simp_rw [hrew]
  simp only [P, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsingle : ∀ v ∈ L, v ≠ (fun _ => 0) →
      ∑ z : Config (n - n / 2) (q + 1),
        W v (permuteConfig π (combineFirst (n / 2) (Nat.div_le_self n 2) x z))
          (permuteConfig π (combineFirst (n / 2) (Nat.div_le_self n 2) y z)) = 0 := by
    intro v hv hne
    have hwt := hdist v hv hne
    -- Since `hammingWeight v ≥ n / 2 + 1`, some nonzero site `i` of `v` satisfies `(π i).1 ≥ n / 2`.
    have hex_right : ∃ j : Fin (n - n / 2),
        v (π.symm ⟨n / 2 + j.1, by omega⟩) ≠ (0 : Elt (q + 1)) := by
      by_contra hall
      push Not at hall
      have hsub : (List.finRange n).filter (fun i => decide (v i ≠ 0)) ⊆
          (List.finRange (n / 2)).map (fun i : Fin (n / 2) =>
            π.symm ⟨i.1, lt_of_lt_of_le i.2 (Nat.div_le_self n 2)⟩) := by
        intro i hi
        have hvne : v i ≠ 0 := of_decide_eq_true (List.mem_filter.mp hi).2
        have hlt : (π i).1 < n / 2 := by
          by_contra hge
          have hge' : n / 2 ≤ (π i).1 := Nat.le_of_not_lt hge
          let j : Fin (n - n / 2) := ⟨(π i).1 - n / 2, by omega⟩
          have hj : (⟨n / 2 + j.1, by omega⟩ : Fin n) = π i := by
            ext; dsimp [j]; omega
          have := hall j
          rw [hj, Equiv.symm_apply_apply] at this
          exact hvne this
        refine List.mem_map.mpr ⟨⟨(π i).1, hlt⟩, List.mem_finRange _, ?_⟩
        simp
      have hnodup : ((List.finRange n).filter (fun i => decide (v i ≠ 0))).Nodup :=
        List.Sublist.nodup List.filter_sublist (List.nodup_finRange n)
      have hle := hnodup.length_le_of_subset hsub
      rw [List.length_map, List.length_finRange] at hle
      unfold AmeMdsCertify.hammingWeight at hwt
      omega
    rcases hex_right with ⟨j₀, hj₀⟩
    -- Reindex product over `Fin n` via `π.symm` to separate `Fin (n / 2)` and `Fin (n - n / 2)`.
    have hreidx : ∀ z : Config (n - n / 2) (q + 1),
        W v (permuteConfig π (combineFirst (n / 2) (Nat.div_le_self n 2) x z))
            (permuteConfig π (combineFirst (n / 2) (Nat.div_le_self n 2) y z)) =
          (∏ i : Fin (n / 2),
            W1 q (v (π.symm ⟨i.1, lt_of_lt_of_le i.2 (Nat.div_le_self n 2)⟩)) (x i) (y i)) *
          (∏ j : Fin (n - n / 2),
            W1 q (v (π.symm ⟨n / 2 + j.1, by omega⟩)) (z j) (z j)) := by
      intro z
      unfold W permuteConfig
      rw [← Equiv.prod_comp π.symm]
      let hsplit : (Fin (n / 2) ⊕ Fin (n - n / 2)) ≃ Fin n :=
        (finSumFinEquiv).trans (finCongr (by omega))
      rw [← Equiv.prod_comp hsplit, Fintype.prod_sum_type]
      congr 1
      · apply Finset.prod_congr rfl
        intro i _
        have h1 : hsplit (Sum.inl i) = ⟨i.1, lt_of_lt_of_le i.2 (Nat.div_le_self n 2)⟩ := by
          ext; simp [hsplit]
        rw [h1, Equiv.apply_symm_apply]
        simp [combineFirst]
      · apply Finset.prod_congr rfl
        intro j _
        have h1 : hsplit (Sum.inr j) = ⟨n / 2 + j.1, by omega⟩ := by
          ext; simp [hsplit]
        rw [h1, Equiv.apply_symm_apply]
        simp [combineFirst]
    simp_rw [hreidx, ← Finset.mul_sum]
    have hright0 : ∑ z : Config (n - n / 2) (q + 1),
        ∏ j : Fin (n - n / 2), W1 q (v (π.symm ⟨n / 2 + j.1, by omega⟩)) (z j) (z j) = 0 := by
      rw [← Fintype.prod_sum (fun (j : Fin (n - n / 2)) (a : Fin (q + 1)) =>
        W1 q (v (π.symm ⟨n / 2 + j.1, by omega⟩)) a a)]
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [W1_trace, ite_eq_right hj₀])
    rw [hright0, mul_zero]
  rw [Finset.sum_eq_single (fun _ => 0)]
  · rw [W_zero]
    have hcard_c : Fintype.card (Config (n - n / 2) (q + 1)) = (q + 1) ^ (n - n / 2) := by
      simp [Config]
    have hcard_m : Fintype.card (Config (n / 2) (q + 1)) = (q + 1) ^ (n / 2) := by
      simp [Config]
    by_cases hxy : x = y
    · subst hxy
      have hone : ∀ z : Config (n - n / 2) (q + 1),
          (1 : Matrix (Config n (q + 1)) (Config n (q + 1)) ℂ)
            (permuteConfig π (combineFirst (n / 2) (Nat.div_le_self n 2) x z))
            (permuteConfig π (combineFirst (n / 2) (Nat.div_le_self n 2) x z)) = 1 :=
        fun _ => Matrix.one_apply_eq _
      simp_rw [hone]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_c, hcard_m,
        Matrix.one_apply_eq, mul_one]
      have hpow : (((q : ℂ) + 1) ^ n) =
          (((q : ℂ) + 1) ^ (n / 2)) * (((q : ℂ) + 1) ^ (n - n / 2)) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self n 2)]
      have hq1 : ((q : ℂ) + 1) ≠ 0 := by exact_mod_cast hp_ne
      have hp1 : ((q : ℂ) + 1) ^ (n / 2) ≠ 0 := pow_ne_zero _ hq1
      have hp2 : ((q : ℂ) + 1) ^ (n - n / 2) ≠ 0 := pow_ne_zero _ hq1
      push_cast
      rw [hpow]
      field_simp [hp1, hp2]
    · have hzero_z : ∀ z : Config (n - n / 2) (q + 1),
          (1 : Matrix (Config n (q + 1)) (Config n (q + 1)) ℂ)
            (permuteConfig π (combineFirst (n / 2) (Nat.div_le_self n 2) x z))
            (permuteConfig π (combineFirst (n / 2) (Nat.div_le_self n 2) y z)) = 0 := by
        intro z
        apply Matrix.one_apply_ne
        intro heq
        apply hxy
        funext i
        have hi := congrFun heq (π.symm ⟨i.1, lt_of_lt_of_le i.2 (Nat.div_le_self n 2)⟩)
        simp only [permuteConfig, Equiv.apply_symm_apply, combineFirst, i.2, ↓reduceDIte] at hi
        exact hi
      simp_rw [hzero_z]
      simp [Matrix.one_apply_ne hxy]
  · exact fun v hv hne => hsingle v hv hne
  · intro hnot; exact False.elim (hnot hzero)

/-- Bridge from `AmeMdsCertify.Pauli.EvenTableau (q + 1) k` to `ExistsAME (k + k) (q + 1)`. -/
theorem existsAME_of_evenTableau {q k : ℕ} (hodd : (q + 1) % 2 = 1)
    (T : AmeMdsCertify.Pauli.EvenTableau (q + 1) k) : ExistsAME (k + k) (q + 1) := by
  classical
  rcases T.dimension with ⟨f, hfinj, hflab⟩
  let L : Finset (Word (q + 1) (k + k)) := Finset.univ.image f
  have hmem : ∀ w, w ∈ L ↔ T.labels w := by
    intro w
    simp [L, hflab]
  have hcard : L.card = (q + 1) ^ (k + k) := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ]
    simp [AmeMdsCertify.Elt, pow_add, mul_pow]
  refine existsAME_of_subgroup hodd L hcard ((hmem _).mpr T.zero)
    (fun v hv w hw => (hmem _).mpr (T.add v w ((hmem _).mp hv) ((hmem _).mp hw)))
    (fun v hv => (hmem _).mpr (T.neg v ((hmem _).mp hv)))
    (fun v hv w hw => T.commute v ((hmem _).mp hv) w ((hmem _).mp hw))
    (fun w hw hne => ?_)
  have hd := T.distance w ((hmem _).mp hw) hne
  have hdiv : (k + k) / 2 + 1 = k + 1 := by omega
  omega

/-- Bridge from `AmeMdsCertify.Pauli.OddTableau (q + 1) k` to `ExistsAME (k + k + 1) (q + 1)`. -/
theorem existsAME_of_oddTableau {q k : ℕ} (hodd : (q + 1) % 2 = 1)
    (T : AmeMdsCertify.Pauli.OddTableau (q + 1) k) : ExistsAME (k + k + 1) (q + 1) := by
  classical
  rcases T.dimension with ⟨f, hfinj, hflab⟩
  let L : Finset (Word (q + 1) (k + k + 1)) := Finset.univ.image f
  have hmem : ∀ w, w ∈ L ↔ T.labels w := by
    intro w
    simp [L, hflab]
  have hcard : L.card = (q + 1) ^ (k + k + 1) := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ]
    simp [AmeMdsCertify.Elt, pow_add, pow_succ, mul_pow]
    ring
  refine existsAME_of_subgroup hodd L hcard ((hmem _).mpr T.zero)
    (fun v hv w hw => (hmem _).mpr (T.add v w ((hmem _).mp hv) ((hmem _).mp hw)))
    (fun v hv => (hmem _).mpr (T.neg v ((hmem _).mp hv)))
    (fun v hv w hw => T.commute v ((hmem _).mp hv) w ((hmem _).mp hw))
    (fun w hw hne => ?_)
  have hd := T.distance w ((hmem _).mp hw) hne
  have hdiv : (k + k + 1) / 2 + 1 = k + 1 := by omega
  omega

end WeylHeisenberg

/-! ## Certified Bevins–Bidav AME existence theorems -/

theorem ame_18_11_exists : ExistsAME 18 11 :=
  existsAME_of_evenTableau (by decide) AmeMdsCertify.ame_18_11

theorem ame_17_11_exists : ExistsAME 17 11 :=
  existsAME_of_oddTableau (by decide) AmeMdsCertify.ame_17_11

theorem ame_18_13_exists : ExistsAME 18 13 :=
  existsAME_of_evenTableau (by decide) AmeMdsCertify.ame_18_13

theorem ame_17_13_exists : ExistsAME 17 13 :=
  existsAME_of_oddTableau (by decide) AmeMdsCertify.ame_17_13

end FcBridges.AmeMdsBridge
