module

public import CubicAcuteSets.SixRootCompletion
public import CubicAcuteSets.Isomorphism

@[expose] public section

namespace CubicAcuteSets

/-- Canonical-root hypotheses sufficient to place its parameter tuple in the finite n=6 list. -/
theorem root6Params_mem_of_canonical_facts
    (d p q r0 r1 r2 r3 : Nat)
    (hd2 : 2 ≤ d) (hd6 : d < 6)
    (hp1 : 1 ≤ p) (hpd : p ≤ d / 2)
    (hq1 : 1 ≤ q) (hqd : q ≤ 6 - d)
    (hwbD : d ≤ p + q) (hwbD' : d ≤ d - p + q) (hwb6 : p + q < 6)
    (hr0 : r0 ≤ p) (hr1 : r1 ≤ d - p) (hr2 : r2 ≤ q) (hr3 : r3 ≤ 6 - d - q)
    (hwcWb : p + q ≤ r0 + r1 + r2 + r3) (hwc6 : r0 + r1 + r2 + r3 < 6)
    (hc0 : cMask d p q r0 r1 r2 r3 ≠ 0)
    (hca : cMask d p q r0 r1 r2 r3 ≠ aMask d)
    (hcb : cMask d p q r0 r1 r2 r3 ≠ bMask d p q)
    (ha3 : acute3Zero (aMask d) (cMask d p q r0 r1 r2 r3) = true)
    (hb3 : acute3Zero (bMask d p q) (cMask d p q r0 r1 r2 r3) = true)
    (hab3 : acute3Mask (aMask d) (bMask d p q) (cMask d p q r0 r1 r2 r3) = true)
    (hpopA : p + q ≤ popcnt 6 (cMask d p q r0 r1 r2 r3 ^^^ aMask d))
    (hpopB : d ≤ popcnt 6 (cMask d p q r0 r1 r2 r3 ^^^ bMask d p q)) :
    ({ d := d, p := p, q := q, r0 := r0, r1 := r1, r2 := r2, r3 := r3 } : Root6)
      ∈ root6Params := by
  let r : Root6 := { d := d, p := p, q := q, r0 := r0, r1 := r1, r2 := r2, r3 := r3 }
  have hraw := root6RawParams_mem_of_bounds d p q r0 r1 r2 r3 hd2 hd6 hp1 hpd hq1 hqd hr0 hr1 hr2 hr3
  have hwb : (p + q < d || d - p + q < d || p + q >= 6) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hrr : (r0 > p || r1 > d - p || r2 > q || r3 > 6 - d - q) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hwc : (r0 + r1 + r2 + r3 < p + q || r0 + r1 + r2 + r3 >= 6) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hc : (cMask d p q r0 r1 r2 r3 == 0 || cMask d p q r0 r1 r2 r3 == aMask d ||
      cMask d p q r0 r1 r2 r3 == bMask d p q) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨hc0, hca⟩, hcb⟩
  have hpops : (popcnt 6 (cMask d p q r0 r1 r2 r3 ^^^ aMask d) < p + q ||
      popcnt 6 (cMask d p q r0 r1 r2 r3 ^^^ bMask d p q) < d) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hdNot2 : ¬ d < 2 := by omega
  have hdNot6 : ¬ d ≥ 6 := by omega
  have hpNot1 : ¬ p < 1 := by omega
  have hpNotD : ¬ p > d / 2 := by omega
  have hqNot1 : ¬ q < 1 := by omega
  have hqNotN : ¬ q > 6 - d := by omega
  have hok : root6OK r = true := by
    simp [root6OK, r, hdNot2, hdNot6, hpNot1, hpNotD, hqNot1, hqNotN,
      hwb, hrr, hwc, hc, ha3, hb3, hab3, hpops]
  apply List.mem_filter.mpr
  exact ⟨by simpa [r] using hraw, by simpa [r] using hok⟩


theorem exists_root6Params_normalized
    {S : List (Point 6)} (hS : IsAcute S) (hlen : 4 ≤ S.length) :
    ∃ d p q r0 r1 r2 r3 : Nat,
      ({ d := d, p := p, q := q, r0 := r0, r1 := r1, r2 := r2, r3 := r3 } : Root6)
        ∈ root6Params ∧
      ∃ S' : List (Point 6), IsAcute S' ∧ S'.length = S.length ∧ HyperEquiv S S' ∧
        zeroPoint 6 ∈ S' ∧ ofMask 6 (aMask d) ∈ S' ∧
        ofMask 6 (bMask d p q) ∈ S' ∧ ofMask 6 (cMask d p q r0 r1 r2 r3) ∈ S' ∧
        (∀ x ∈ S', x ≠ zeroPoint 6 → x ≠ ofMask 6 (aMask d) →
          x ≠ ofMask 6 (bMask d p q) → x ≠ ofMask 6 (cMask d p q r0 r1 r2 r3) →
          rootPred 6 d p q r0 r1 r2 r3 (toMask x) = true) ∧
        (∀ x y : Point 6, x ∈ S' → y ∈ S' → x ≠ y →
          x ≠ zeroPoint 6 → x ≠ ofMask 6 (aMask d) →
          x ≠ ofMask 6 (bMask d p q) → x ≠ ofMask 6 (cMask d p q r0 r1 r2 r3) →
          y ≠ zeroPoint 6 → y ≠ ofMask 6 (aMask d) →
          y ≠ ofMask 6 (bMask d p q) → y ≠ ofMask 6 (cMask d p q r0 r1 r2 r3) →
          compat 6 d (aMask d) (bMask d p q) (cMask d p q r0 r1 r2 r3)
            (toMask x) (toMask y) = true) := by
  rcases exists_hyper_canonical_root (n := 6) hS hlen with
    ⟨d, p, q, r0, r1, r2, r3,
      hd2, hdn, hp1, hphalf, hq1, hqnd, hwb_d, hdab_d, hwb_n,
      hr0, hr1, hr2, hr3, hwc_wb, hwc_n,
      hc_ne0, hc_nea, hc_neb, ha30_ac, ha30_bc, ha3m_abc, hpop_ca, hpop_cb,
      S', hS', hS'_len, hHyper, hz', ha', hb', hc', hdist, hpred, hcompat⟩
  have hmem := root6Params_mem_of_canonical_facts d p q r0 r1 r2 r3
    hd2 hdn hp1 hphalf hq1 hqnd hwb_d hdab_d hwb_n hr0 hr1 hr2 hr3
    hwc_wb hwc_n hc_ne0 hc_nea hc_neb ha30_ac ha30_bc ha3m_abc hpop_ca hpop_cb
  exact ⟨d, p, q, r0, r1, r2, r3, hmem, S', hS', hS'_len, hHyper,
    hz', ha', hb', hc', hpred, hcompat⟩

end CubicAcuteSets

end
