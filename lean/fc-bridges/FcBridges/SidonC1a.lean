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
public import SidonC1a

/-!
# Mathlib Bridge for Tao's Optimization Constant 1a (Sidon Autoconvolution)

Connects the kernel-checked 65,536-bin integer witness in `SidonC1a` to the exact
`MeasureTheory` definition `Constant1a.C1a` from `google-deepmind/formal-conjectures`
(`FormalConjectures/OptimizationConstants/1a.lean`), proving:

- `c1a_le_certified : C1a ≤ 161356128776814592 / 107374188298240081`
- `mem_Ico_c1a : (161356128776814592 / 107374188298240081 : ℝ) ∈ Set.Ico C1a 1.5028628587`
- `c1a_upper_bound : C1a ≤ 1.5029`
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

section GeneralStep

variable (n : ℕ) (hn : 0 < n) (a : ℕ → ℕ)

private noncomputable def binWidth (n : ℕ) : ℝ := 1 / (2 * (n : ℝ))

private lemma binWidth_pos {n : ℕ} (hn : 0 < n) : 0 < binWidth n := by
  unfold binWidth
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  positivity

private noncomputable def binL (n i : ℕ) : ℝ := -1 / 4 + (i : ℝ) * binWidth n

private noncomputable def binR (n i : ℕ) : ℝ := -1 / 4 + ((i : ℝ) + 1) * binWidth n

private def bin (n i : ℕ) : Set ℝ := Ico (binL n i) (binR n i)

private lemma binL_le_binR {n : ℕ} (hn : 0 < n) (i : ℕ) : binL n i ≤ binR n i := by
  unfold binL binR
  linarith [binWidth_pos hn]

private lemma bin_subset_Ico {n i : ℕ} (hn : 0 < n) (hi : i < n) :
    bin n i ⊆ Ico (-1 / 4 : ℝ) (1 / 4) := by
  intro x ⟨hlo, hhi⟩
  have hpos := binWidth_pos hn
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hi1 : ((i : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hi)
  have hNh : (n : ℝ) * binWidth n = 1 / 2 := by
    unfold binWidth
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    field_simp [hnR]
  constructor
  · unfold binL at hlo
    linarith [mul_nonneg hi0 (le_of_lt hpos)]
  · unfold binR at hhi
    linarith [mul_le_mul_of_nonneg_right hi1 (le_of_lt hpos)]

/-- Step function `f(x) = ∑_{i < n} a_i · 1_{bin n i}(x)` on `[-1/4, 1/4]`. -/
private noncomputable def stepFun (n : ℕ) (a : ℕ → ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range n, (a i : ℝ) * (bin n i).indicator (fun _ => (1 : ℝ)) x

private lemma stepFun_nonneg (n : ℕ) (a : ℕ → ℕ) : 0 ≤ stepFun n a := by
  intro x
  unfold stepFun
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (Nat.cast_nonneg _)
  by_cases hx : x ∈ bin n i
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

private lemma stepFun_memLp (n : ℕ) (a : ℕ → ℕ) : MemLp (stepFun n a) 2 volume := by
  unfold stepFun
  apply memLp_finsetSum
  intro i _
  have hvol : volume (bin n i) < ⊤ := by
    unfold bin
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  have hmeas : MeasurableSet (bin n i) := measurableSet_Ico
  have hmem : MemLp ((bin n i).indicator fun _ => (1 : ℝ)) 2 volume :=
    memLp_indicator_const 2 hmeas.nullMeasurableSet 1 (Or.inr (ne_of_lt hvol))
  exact hmem.const_mul (a i : ℝ)

private lemma sumUp_eq_finset_sum (a : ℕ → ℕ) (k : ℕ) :
    (SidonC1a.sumUp a k : ℝ) = ∑ i ∈ range k, (a i : ℝ) := by
  induction k with
  | zero => simp [SidonC1a.sumUp]
  | succ k ih =>
    simp [SidonC1a.sumUp, Finset.sum_range_succ, ih]

private lemma stepFun_intervalIntegral {n : ℕ} (hn : 0 < n) (a : ℕ → ℕ) :
    ∫ x in (-1 / 4 : ℝ)..(1 / 4), stepFun n a x = (SidonC1a.sumUp a n : ℝ) * binWidth n := by
  have hab : (-1 / 4 : ℝ) ≤ 1 / 4 := by norm_num
  rw [intervalIntegral.integral_of_le hab]
  unfold stepFun
  rw [integral_finsetSum]
  · have hterm : ∀ i ∈ range n,
        ∫ x in Ioc (-1 / 4 : ℝ) (1 / 4), (a i : ℝ) * (bin n i).indicator (fun _ => (1 : ℝ)) x =
          (a i : ℝ) * binWidth n := by
      intro i hi
      rw [integral_const_mul]
      congr 1
      unfold bin
      rw [integral_indicator measurableSet_Ico]
      simp only [integral_const, smul_eq_mul, mul_one]
      have hsub : Ico (binL n i) (binR n i) ⊆ Ico (-1 / 4 : ℝ) (1 / 4) :=
        bin_subset_Ico hn (Finset.mem_range.mp hi)
      have hae : (volume.restrict (Ioc (-1 / 4 : ℝ) (1 / 4))) (Ico (binL n i) (binR n i)) =
          volume (Ico (binL n i) (binR n i)) := by
        rw [Measure.restrict_apply measurableSet_Ico]
        have hdiff : Ico (binL n i) (binR n i) \ Ioc (-1 / 4 : ℝ) (1 / 4) ⊆ {-1 / 4} := by
          intro x ⟨hx1, hx2⟩
          have h1 := hsub hx1
          simp only [Set.mem_Ico] at h1
          simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx2
          rcases hx2 with hle | hgt
          · exact Set.mem_singleton_iff.mpr (le_antisymm hle h1.1)
          · linarith [h1.2]
        have hvol_diff : volume (Ico (binL n i) (binR n i) \ Ioc (-1 / 4 : ℝ) (1 / 4)) = 0 :=
          measure_mono_null hdiff Real.volume_singleton
        have hle1 : volume (Ico (binL n i) (binR n i) ∩ Ioc (-1 / 4 : ℝ) (1 / 4)) ≤
            volume (Ico (binL n i) (binR n i)) :=
          measure_mono Set.inter_subset_left
        have hle2 : volume (Ico (binL n i) (binR n i)) ≤
            volume (Ico (binL n i) (binR n i) ∩ Ioc (-1 / 4 : ℝ) (1 / 4)) := by
          calc volume (Ico (binL n i) (binR n i))
              ≤ volume ((Ico (binL n i) (binR n i) ∩ Ioc (-1 / 4 : ℝ) (1 / 4)) ∪
                  (Ico (binL n i) (binR n i) \ Ioc (-1 / 4 : ℝ) (1 / 4))) :=
                measure_mono (fun x hx => by
                  by_cases h' : x ∈ Ioc (-1 / 4 : ℝ) (1 / 4)
                  · exact Or.inl ⟨hx, h'⟩
                  · exact Or.inr ⟨hx, h'⟩)
            _ ≤ volume (Ico (binL n i) (binR n i) ∩ Ioc (-1 / 4 : ℝ) (1 / 4)) +
                volume (Ico (binL n i) (binR n i) \ Ioc (-1 / 4 : ℝ) (1 / 4)) :=
                measure_union_le _ _
            _ = volume (Ico (binL n i) (binR n i) ∩ Ioc (-1 / 4 : ℝ) (1 / 4)) := by
                rw [hvol_diff, add_zero]
        exact le_antisymm hle1 hle2
      rw [Measure.real, Measure.restrict_apply_univ, hae, Real.volume_Ico,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (binL_le_binR hn i))]
      unfold binL binR
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← sumUp_eq_finset_sum]
  · intro i _
    have hvol : volume (bin n i) < ⊤ := by
      unfold bin
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_lt_top
    have hint : Integrable ((bin n i).indicator (fun _ : ℝ => (1 : ℝ))) volume :=
      (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (ne_of_lt hvol))
    exact (hint.const_mul _).integrableOn

/-- Unit tent function `max 0 (min 1 z - max 0 (z - 1))`. -/
private def tent (z : ℝ) : ℝ := max 0 (min 1 z - max 0 (z - 1))

private lemma tent_nonneg (z : ℝ) : 0 ≤ tent z := le_max_left _ _

private lemma tent_eq_zero_of_le_zero {z : ℝ} (hz : z ≤ 0) : tent z = 0 := by
  unfold tent
  apply max_eq_left
  linarith [min_le_right (1 : ℝ) z, le_max_left (0 : ℝ) (z - 1)]

private lemma tent_eq_zero_of_two_le {z : ℝ} (hz : 2 ≤ z) : tent z = 0 := by
  unfold tent
  apply max_eq_left
  have h1 : min 1 z ≤ 1 := min_le_left _ _
  have h2 : 1 ≤ max 0 (z - 1) := le_trans (by linarith) (le_max_right _ _)
  linarith

private lemma tent_sum_le_one (u : ℝ) (K : ℕ) : ∑ m ∈ range K, tent (u - (m : ℝ)) ≤ 1 := by
  set k : ℤ := ⌊u⌋
  have hk_le : (k : ℝ) ≤ u := Int.floor_le u
  have hk_lt : u < (k : ℝ) + 1 := Int.lt_floor_add_one u
  let frac : ℝ := u - (k : ℝ)
  have hfrac0 : 0 ≤ frac := by linarith
  have hfrac1 : frac < 1 := by linarith
  have hvanish : ∀ m ∈ range K, (m : ℤ) ≠ k - 1 → (m : ℤ) ≠ k → tent (u - (m : ℝ)) = 0 := by
    intro m _ hm1 hm2
    by_cases hlt : (m : ℤ) < k - 1
    · have hleZ : (m : ℤ) ≤ k - 2 := by omega
      have hle : (m : ℝ) ≤ (k : ℝ) - 2 := by exact_mod_cast hleZ
      exact tent_eq_zero_of_two_le (by linarith)
    · have hgt : k < (m : ℤ) := by omega
      have hgeZ : k + 1 ≤ (m : ℤ) := by omega
      have hge : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgeZ
      exact tent_eq_zero_of_le_zero (by linarith)
  have hterm_k : ∀ m : ℕ, (m : ℤ) = k → tent (u - (m : ℝ)) = frac := by
    intro m hm
    have hmr : (m : ℝ) = (k : ℝ) := by exact_mod_cast hm
    rw [hmr]
    unfold tent
    have hmin : min 1 (u - (k : ℝ)) = frac := min_eq_right (le_of_lt hfrac1)
    have hmax : max 0 (u - (k : ℝ) - 1) = 0 := max_eq_left (by linarith)
    rw [hmin, hmax, sub_zero]
    exact max_eq_right hfrac0
  have hterm_km1 : ∀ m : ℕ, (m : ℤ) = k - 1 → tent (u - (m : ℝ)) = 1 - frac := by
    intro m hm
    have hmr : (m : ℝ) = (k : ℝ) - 1 := by exact_mod_cast hm
    rw [hmr]
    unfold tent
    have hmin : min 1 (u - ((k : ℝ) - 1)) = 1 := min_eq_left (by linarith)
    have hmax : max 0 (u - ((k : ℝ) - 1) - 1) = frac := by
      have : u - ((k : ℝ) - 1) - 1 = frac := by ring
      rw [this]
      exact max_eq_right hfrac0
    rw [hmin, hmax]
    exact max_eq_right (by linarith)
  let S : Finset ℕ := (range K).filter (fun m => (m : ℤ) = k - 1 ∨ (m : ℤ) = k)
  let A : Finset ℕ := if 0 ≤ k - 1 then {(k - 1).toNat} else ∅
  let B : Finset ℕ := if 0 ≤ k then {k.toNat} else ∅
  have hsum_eq : ∑ m ∈ range K, tent (u - (m : ℝ)) = ∑ m ∈ S, tent (u - (m : ℝ)) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro m hm hnot
    simp only [Finset.mem_filter, not_and, not_or] at hnot
    exact hvanish m hm (hnot hm).1 (hnot hm).2
  rw [hsum_eq]
  have hSsub : S ⊆ A ∪ B := by
    intro m hm
    simp only [S, Finset.mem_filter] at hm
    rcases hm.2 with h1 | h2
    · apply Finset.mem_union_left
      have hnn : 0 ≤ k - 1 := by omega
      simp only [A, ite_eq_left hnn, Finset.mem_singleton]
      omega
    · apply Finset.mem_union_right
      have hnn : 0 ≤ k := by omega
      simp only [B, ite_eq_left hnn, Finset.mem_singleton]
      omega
  have hunion : ∑ m ∈ A ∪ B, tent (u - (m : ℝ)) ≤
      (∑ m ∈ A, tent (u - (m : ℝ))) + (∑ m ∈ B, tent (u - (m : ℝ))) := by
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun m => tent (u - (m : ℝ)))
    have hinter : 0 ≤ ∑ m ∈ A ∩ B, tent (u - (m : ℝ)) :=
      Finset.sum_nonneg (fun m _ => tent_nonneg _)
    linarith
  calc ∑ m ∈ S, tent (u - (m : ℝ))
      ≤ ∑ m ∈ A ∪ B, tent (u - (m : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun m _ _ => tent_nonneg _)
    _ ≤ (∑ m ∈ A, tent (u - (m : ℝ))) + (∑ m ∈ B, tent (u - (m : ℝ))) := hunion
    _ ≤ (1 - frac) + frac := by
        apply add_le_add
        · simp only [A]
          split_ifs with h1
          · rw [Finset.sum_singleton, hterm_km1 _ (Int.toNat_of_nonneg h1)]
          · simp; linarith
        · simp only [B]
          split_ifs with h2
          · rw [Finset.sum_singleton, hterm_k _ (Int.toNat_of_nonneg h2)]
          · simp; linarith
    _ = 1 := by ring

private lemma overlap_volume_eq {n : ℕ} (hn : 0 < n) (t : ℝ) (i j : ℕ) :
    (volume ((fun x : ℝ => t - x) ⁻¹' bin n i ∩ bin n j)).toReal =
      binWidth n * tent ((t + 1 / 2) * (2 * (n : ℝ)) - ((i + j : ℕ) : ℝ)) := by
  have hpre : (fun x : ℝ => t - x) ⁻¹' bin n i = Ioc (t - binR n i) (t - binL n i) := by
    ext x
    simp only [Set.mem_preimage, bin, Set.mem_Ico, Set.mem_Ioc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hpre]
  unfold bin
  let a1 := t - binR n i
  let b1 := t - binL n i
  let a2 := binL n j
  let b2 := binR n j
  have hvol : volume (Ioc a1 b1 ∩ Ico a2 b2) = ENNReal.ofReal (min b1 b2 - max a1 a2) := by
    have hsub1 : Ioo (max a1 a2) (min b1 b2) ⊆ Ioc a1 b1 ∩ Ico a2 b2 := by
      intro x ⟨hlo, hhi⟩
      simp only [max_lt_iff, lt_min_iff] at hlo hhi
      exact ⟨⟨hlo.1, le_of_lt hhi.1⟩, ⟨le_of_lt hlo.2, hhi.2⟩⟩
    have hsub2 : Ioc a1 b1 ∩ Ico a2 b2 ⊆ Icc (max a1 a2) (min b1 b2) := by
      intro x ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨max_le (le_of_lt h1) h3, le_min h2 (le_of_lt h4)⟩
    apply le_antisymm
    · calc volume (Ioc a1 b1 ∩ Ico a2 b2)
          ≤ volume (Icc (max a1 a2) (min b1 b2)) := measure_mono hsub2
        _ = ENNReal.ofReal (min b1 b2 - max a1 a2) := Real.volume_Icc
    · calc ENNReal.ofReal (min b1 b2 - max a1 a2)
          = volume (Ioo (max a1 a2) (min b1 b2)) := Real.volume_Ioo.symm
        _ ≤ volume (Ioc a1 b1 ∩ Ico a2 b2) := measure_mono hsub1
  have htoReal : (ENNReal.ofReal (min b1 b2 - max a1 a2)).toReal =
      max 0 (min b1 b2 - max a1 a2) := by
    by_cases hx : 0 ≤ min b1 b2 - max a1 a2
    · rw [ENNReal.toReal_ofReal hx, max_eq_right hx]
    · have hle : min b1 b2 - max a1 a2 ≤ 0 := le_of_not_ge hx
      rw [ENNReal.ofReal_eq_zero.mpr hle, ENNReal.toReal_zero, max_eq_left hle]
  change (volume (Ioc a1 b1 ∩ Ico a2 b2)).toReal = _
  rw [hvol, htoReal]
  have hpos := binWidth_pos hn
  have hNh : (2 * (n : ℝ)) * binWidth n = 1 := by
    unfold binWidth
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    field_simp [hnR]
  set u : ℝ := (t + 1 / 2) * (2 * (n : ℝ))
  have htu : (t + 1 / 2) = binWidth n * u := by
    calc (t + 1 / 2) = (t + 1 / 2) * (2 * (n : ℝ) * binWidth n) := by rw [hNh, mul_one]
      _ = binWidth n * u := by simp only [u]; ring
  have hb1 : b1 = binL n j + binWidth n * (u - ((i + j : ℕ) : ℝ)) := by
    simp only [b1, binL]
    push_cast
    linarith
  have ha1 : a1 = binL n j + binWidth n * (u - ((i + j : ℕ) : ℝ) - 1) := by
    simp only [a1, binR, binL]
    push_cast
    linarith
  have ha2 : a2 = binL n j + binWidth n * 0 := by simp [a2]
  have hb2 : b2 = binL n j + binWidth n * 1 := by
    simp only [b2, binR, binL]
    ring
  rw [hb1, hb2, ha1, ha2]
  rw [← add_min, ← add_max, add_sub_add_left_eq_sub, ← mul_min_of_nonneg _ _ (le_of_lt hpos),
    ← mul_max_of_nonneg _ _ (le_of_lt hpos), ← mul_sub]
  have hzero : (0 : ℝ) = binWidth n * 0 := (mul_zero _).symm
  rw [hzero, ← mul_max_of_nonneg _ _ (le_of_lt hpos)]
  unfold tent
  congr 1
  simp only [mul_zero]
  rw [min_comm, max_comm (u - ↑(i + j) - 1) 0]

private lemma convolution_eq_finset_sum {n : ℕ} {a : ℕ → ℕ}
    (hsupp : ∀ i, n ≤ i → a i = 0) (m : ℕ) :
    (SidonC1a.convolution a m : ℝ) =
      ∑ p ∈ (range n ×ˢ range n).filter (fun p => p.1 + p.2 = m),
        (a p.1 : ℝ) * (a p.2 : ℝ) := by
  have hconv : (SidonC1a.convolution a m : ℝ) =
      ∑ i ∈ range (m + 1), (a i : ℝ) * (a (m - i) : ℝ) := by
    unfold SidonC1a.convolution
    rw [sumUp_eq_finset_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact Nat.cast_mul _ _
  rw [hconv]
  have hsub : ∑ i ∈ range (m + 1), (a i : ℝ) * (a (m - i) : ℝ) =
      ∑ i ∈ (range (m + 1)).filter (fun i => i < n ∧ m - i < n),
        (a i : ℝ) * (a (m - i) : ℝ) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hnot
    simp only [Finset.mem_filter, not_and, not_lt] at hnot
    by_cases h1 : i < n
    · rw [hsupp (m - i) (hnot hi h1)]; simp
    · rw [hsupp i (Nat.le_of_not_lt h1)]; simp
  rw [hsub]
  refine Finset.sum_nbij' (fun i => (i, m - i)) (fun p => p.1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hi ⊢
    exact ⟨⟨hi.2.1, hi.2.2⟩, by omega⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.1.1, by omega⟩
  · intro _ _; rfl
  · intro p hp
    simp only [Finset.mem_filter] at hp
    ext
    · rfl
    · dsimp; omega
  · intro _ _; rfl

private lemma stepFun_autoconv_le {n peak : ℕ} (hn : 0 < n) {a : ℕ → ℕ}
    (hsupp : ∀ i, n ≤ i → a i = 0) (hpeak : ∀ m, SidonC1a.convolution a m ≤ peak) (t : ℝ) :
    ∫ x, stepFun n a (t - x) * stepFun n a x ≤ (peak : ℝ) * binWidth n := by
  have hexpand : ∀ x : ℝ, stepFun n a (t - x) * stepFun n a x =
      ∑ p ∈ range n ×ˢ range n,
        ((a p.1 : ℝ) * (a p.2 : ℝ)) *
          ((fun y : ℝ => t - y) ⁻¹' bin n p.1 ∩ bin n p.2).indicator (fun _ => (1 : ℝ)) x := by
    intro x
    unfold stepFun
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_product']
    apply Finset.sum_congr rfl
    intro p _
    by_cases h1 : t - x ∈ bin n p.1 <;> by_cases h2 : x ∈ bin n p.2
    · have h12 : x ∈ (fun y : ℝ => t - y) ⁻¹' bin n p.1 ∩ bin n p.2 := ⟨h1, h2⟩
      simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h12]
    · have h12 : x ∉ (fun y : ℝ => t - y) ⁻¹' bin n p.1 ∩ bin n p.2 := fun hm => h2 hm.2
      simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h12]
    · have h12 : x ∉ (fun y : ℝ => t - y) ⁻¹' bin n p.1 ∩ bin n p.2 := fun hm => h1 hm.1
      simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_notMem h12]
    · have h12 : x ∉ (fun y : ℝ => t - y) ⁻¹' bin n p.1 ∩ bin n p.2 := fun hm => h1 hm.1
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h12]
  simp_rw [hexpand]
  have hint : ∀ p ∈ range n ×ˢ range n,
      Integrable (fun x : ℝ =>
        ((a p.1 : ℝ) * (a p.2 : ℝ)) *
          ((fun y : ℝ => t - y) ⁻¹' bin n p.1 ∩ bin n p.2).indicator (fun _ => (1 : ℝ)) x) volume := by
    intro p _
    have hm1 : MeasurableSet ((fun y : ℝ => t - y) ⁻¹' bin n p.1) :=
      measurableSet_Ico.preimage (measurable_const.sub measurable_id)
    have hvol : volume ((fun y : ℝ => t - y) ⁻¹' bin n p.1 ∩ bin n p.2) < ⊤ := by
      calc volume ((fun y : ℝ => t - y) ⁻¹' bin n p.1 ∩ bin n p.2)
          ≤ volume (bin n p.2) := measure_mono Set.inter_subset_right
        _ < ⊤ := by unfold bin; rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
    have hind : Integrable
        (((fun y : ℝ => t - y) ⁻¹' bin n p.1 ∩ bin n p.2).indicator (fun _ : ℝ => (1 : ℝ))) volume :=
      (integrable_indicator_iff (hm1.inter measurableSet_Ico)).mpr (integrableOn_const (ne_of_lt hvol))
    exact hind.const_mul _
  rw [integral_finsetSum _ hint]
  have hterm : ∀ p ∈ range n ×ˢ range n,
      ∫ x, ((a p.1 : ℝ) * (a p.2 : ℝ)) *
          ((fun y : ℝ => t - y) ⁻¹' bin n p.1 ∩ bin n p.2).indicator (fun _ => (1 : ℝ)) x =
        ((a p.1 : ℝ) * (a p.2 : ℝ)) *
          (binWidth n * tent ((t + 1 / 2) * (2 * (n : ℝ)) - ((p.1 + p.2 : ℕ) : ℝ))) := by
    intro p _
    rw [integral_const_mul]
    congr 1
    have hm1 : MeasurableSet ((fun y : ℝ => t - y) ⁻¹' bin n p.1) :=
      measurableSet_Ico.preimage (measurable_const.sub measurable_id)
    have hm2 : MeasurableSet (bin n p.2) := measurableSet_Ico
    rw [integral_indicator (hm1.inter hm2)]
    simp only [integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
    exact overlap_volume_eq hn t p.1 p.2
  rw [Finset.sum_congr rfl hterm]
  have hmaps : ∀ p ∈ range n ×ˢ range n, p.1 + p.2 ∈ range (2 * n - 1) := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  set u : ℝ := (t + 1 / 2) * (2 * (n : ℝ))
  have hgroup : ∀ m ∈ range (2 * n - 1),
      ∑ p ∈ (range n ×ˢ range n).filter (fun p => p.1 + p.2 = m),
          ((a p.1 : ℝ) * (a p.2 : ℝ)) *
            (binWidth n * tent (u - ((p.1 + p.2 : ℕ) : ℝ))) =
        (SidonC1a.convolution a m : ℝ) * (binWidth n * tent (u - (m : ℝ))) := by
    intro m _
    have heq : ∀ p ∈ (range n ×ˢ range n).filter (fun p => p.1 + p.2 = m),
        ((a p.1 : ℝ) * (a p.2 : ℝ)) * (binWidth n * tent (u - ((p.1 + p.2 : ℕ) : ℝ))) =
        ((a p.1 : ℝ) * (a p.2 : ℝ)) * (binWidth n * tent (u - (m : ℝ))) := by
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl heq, ← Finset.sum_mul, ← convolution_eq_finset_sum hsupp m]
  rw [Finset.sum_congr rfl hgroup]
  have hpos := binWidth_pos hn
  calc ∑ m ∈ range (2 * n - 1),
        (SidonC1a.convolution a m : ℝ) * (binWidth n * tent (u - (m : ℝ)))
      ≤ ∑ m ∈ range (2 * n - 1),
        (peak : ℝ) * (binWidth n * tent (u - (m : ℝ))) := by
        apply Finset.sum_le_sum
        intro m _
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast hpeak m
        · exact mul_nonneg (le_of_lt hpos) (tent_nonneg _)
    _ = (peak : ℝ) * binWidth n * ∑ m ∈ range (2 * n - 1), tent (u - (m : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _; ring
    _ ≤ (peak : ℝ) * binWidth n * 1 := by
        apply mul_le_mul_of_nonneg_left (tent_sum_le_one u (2 * n - 1))
        exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt hpos)
    _ = (peak : ℝ) * binWidth n := mul_one _

/-- General step-function upper bound for `Constant1a.C1a`. -/
theorem c1a_le_of_step {n peak total : ℕ} (hn : 0 < n) (htot : 0 < total)
    (a : ℕ → ℕ) (hsupp : ∀ i, n ≤ i → a i = 0)
    (hsum : SidonC1a.sumUp a n = total)
    (hpeak : ∀ m, SidonC1a.convolution a m ≤ peak) :
    C1a ≤ (2 * (n : ℝ) * (peak : ℝ)) / (total : ℝ) ^ 2 := by
  unfold C1a
  apply csSup_le
  · refine ⟨0, fun f hf _ => ?_⟩
    simp only [zero_mul]
    have hmem : (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
    have hnonneg : 0 ≤ ∫ x, f (0 - x) * f x :=
      integral_nonneg (fun x => mul_nonneg (hf (0 - x)) (hf x))
    by_cases hb : BddAbove {∫ x, f (t - x) * f x | t ∈ Icc (-1 / 2 : ℝ) (1 / 2)}
    · exact le_trans hnonneg (le_csSup hb ⟨0, hmem, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hb]
  · intro C hC
    have hspec := hC (stepFun_nonneg n a) (stepFun_memLp n a)
    rw [stepFun_intervalIntegral hn a, hsum] at hspec
    have hsup_le : sSup {∫ x, stepFun n a (t - x) * stepFun n a x | t ∈ Icc (-1 / 2 : ℝ) (1 / 2)}
        ≤ (peak : ℝ) * binWidth n := by
      apply csSup_le
      · exact ⟨∫ x, stepFun n a (0 - x) * stepFun n a x, 0, by norm_num, rfl⟩
      · rintro _ ⟨t, _, rfl⟩
        exact stepFun_autoconv_le hn hsupp hpeak t
    have hineq : C * ((total : ℝ) * binWidth n) ^ 2 ≤ (peak : ℝ) * binWidth n :=
      le_trans hspec hsup_le
    have hSpos : (0 : ℝ) < (total : ℝ) := Nat.cast_pos.mpr htot
    have hpos := binWidth_pos hn
    have hden_pos : 0 < ((total : ℝ) * binWidth n) ^ 2 := by positivity
    have hCle : C ≤ ((peak : ℝ) * binWidth n) / ((total : ℝ) * binWidth n) ^ 2 :=
      (le_div_iff₀ hden_pos).mpr hineq
    have hratio : ((peak : ℝ) * binWidth n) / ((total : ℝ) * binWidth n) ^ 2 =
        (2 * (n : ℝ) * (peak : ℝ)) / (total : ℝ) ^ 2 := by
      unfold binWidth
      have hSne : (total : ℝ) ≠ 0 := ne_of_gt hSpos
      have hNne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      field_simp [hSne, hNne]
    linarith

end GeneralStep

/-- The exact certified upper bound for `Constant1a.C1a`. -/
theorem c1a_le_certified : C1a ≤ certifiedBoundReal := by
  have h := c1a_le_of_step
    (n := SidonC1a.Witness.n) (peak := SidonC1a.Witness.peak) (total := SidonC1a.Witness.total)
    (by decide) (by decide) SidonC1a.input SidonC1a.input_support
    SidonC1a.input_sum SidonC1a.input_convolution_bound
  have heq : (2 * (SidonC1a.Witness.n : ℝ) * (SidonC1a.Witness.peak : ℝ)) /
      (SidonC1a.Witness.total : ℝ) ^ 2 = certifiedBoundReal := by
    unfold certifiedBoundReal
    have hn : (SidonC1a.Witness.n : ℝ) = 65536 := by norm_num [SidonC1a.Witness.n]
    have hpeak : (SidonC1a.Witness.peak : ℝ) = 4924198265894 := by norm_num [SidonC1a.Witness.peak]
    have htot : (SidonC1a.Witness.total : ℝ) = 655360018 := by norm_num [SidonC1a.Witness.total]
    rw [hn, hpeak, htot]
    norm_num
  rwa [heq] at h

/-- Resolves `Constant1a.mem_Ico_c1a` (`FormalConjectures/OptimizationConstants/1a.lean`). -/
theorem mem_Ico_c1a : certifiedBoundReal ∈ Set.Ico C1a 1.5028628587 := by
  refine ⟨c1a_le_certified, ?_⟩
  unfold certifiedBoundReal
  norm_num

/-- Proves `Constant1a.c1a_upper_bound` (`FormalConjectures/OptimizationConstants/1a.lean`). -/
theorem c1a_upper_bound : C1a ≤ 1.5029 := by
  refine le_trans c1a_le_certified ?_
  unfold certifiedBoundReal
  norm_num

end FcBridges.SidonC1aBridge
