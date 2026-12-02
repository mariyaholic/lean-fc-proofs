module

public import SidonC1a.Affine
public import SidonC1a.ConcretePacked
public import SidonC1a.OverlapIntegral
public import SidonC1a.Refutations

@[expose] public section

namespace SidonC1a

/-- Exact maximum of the normalized autoconvolution of the integer witness. -/
def certifiedBound : Rat := 161356128776814592 / 107374188298240081

theorem certifiedBound_eq_ratio : certifiedBound = ratioBound Witness.n Witness.peak Witness.total := by
  decide +kernel

noncomputable def witnessRatio (t : Rat) : Rat :=
  pairOverlapIntegral Witness.n input t / stepMass Witness.n input ^ 2

theorem witnessRatio_le (t : Rat) (ht : -1/2 ≤ t) : witnessRatio t ≤ certifiedBound := by
  unfold witnessRatio
  rw [pairOverlapIntegral_eq_autoIntegral _ _ _ (by decide +kernel) input_support,
    certifiedBound_eq_ratio, ← input_sum]
  apply normalized_le (by decide +kernel) (by rw [input_sum]; decide +kernel)
  · exact fun i _ => input_convolution_bound i
  · exact ht

theorem witnessRatio_attained : witnessRatio (knot Witness.n 76025) = certifiedBound := by
  unfold witnessRatio
  rw [pairOverlapIntegral_eq_autoIntegral _ _ _ (by decide +kernel) input_support,
    autoIntegral_knot _ _ _ (by decide +kernel)]
  change (knotPeak Witness.n input (76024+1) : Rat) / _ / _ = _
  rw [interior_peak _ _ _ (by decide +kernel), input_convolution_attained]
  unfold stepMass
  rw [input_sum]
  decide +kernel

/-- The rational grid certificate includes both attainment and the least-upper-bound property. -/
theorem witness_supremum :
    (∀ t : Rat, -1/2 ≤ t → t ≤ 1/2 → witnessRatio t ≤ certifiedBound) ∧
    ∀ b : Rat, (∀ t : Rat, -1/2 ≤ t → t ≤ 1/2 → witnessRatio t ≤ b) → certifiedBound ≤ b := by
  refine ⟨fun t ht _ => witnessRatio_le t ht, ?_⟩
  intro b hb
  rw [← witnessRatio_attained]
  exact hb _ (by decide +kernel) (by decide +kernel)

theorem certified_lt_15029 : certifiedBound < 15029/10000 := by decide +kernel

theorem certified_lt_15028628587 : certifiedBound < 15028628587/10000000000 := by decide +kernel

theorem certified_lt_150275 : certifiedBound < 150275/100000 := by decide +kernel

/-- A constant valid for every nonzero integer step function must pass this witness. -/
theorem universal_step_bound (C : Rat)
    (valid : ∀ (n : Nat) (a : Nat → Nat), 0 < n → 0 < sumUp a n →
      (∀ i, n ≤ i → a i = 0) →
      ∃ t : Rat, -1/2 ≤ t ∧ t ≤ 1/2 ∧ C ≤ pairOverlapIntegral n a t / stepMass n a ^ 2) :
    C ≤ certifiedBound := by
  have hs : 0 < sumUp input Witness.n := by rw [input_sum]; decide +kernel
  obtain ⟨t, ht, _, hc⟩ := valid Witness.n input (by decide +kernel) hs input_support
  exact Rat.le_trans hc (witnessRatio_le t ht)

end SidonC1a
