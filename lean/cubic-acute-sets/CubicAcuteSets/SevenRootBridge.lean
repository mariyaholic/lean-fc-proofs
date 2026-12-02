module

public import CubicAcuteSets.SevenRootCompletion
public import CubicAcuteSets.Isomorphism

@[expose] public section

namespace CubicAcuteSets

theorem root7RawParams_mem_of_bounds
    (d p q r0 r1 r2 r3 : Nat)
    (hd2 : 2 ≤ d) (hd7 : d < 7)
    (hp1 : 1 ≤ p) (hpd : p ≤ d / 2)
    (hq1 : 1 ≤ q) (hqd : q ≤ 7 - d)
    (hwbD : d ≤ p + q) (hwbD' : d ≤ d - p + q) (hwb7 : p + q < 7)
    (hr0 : r0 ≤ p) (hr1 : r1 ≤ d - p)
    (hr2 : r2 ≤ q) (hr3 : r3 ≤ 7 - d - q) :
    ({ d := d, p := p, q := q, r0 := r0, r1 := r1, r2 := r2, r3 := r3 } : Root7)
      ∈ root7RawParams := by
  simp only [root7RawParams, List.mem_flatMap]
  refine ⟨d - 2, List.mem_range.mpr (by omega), ?_⟩
  refine ⟨p - 1, List.mem_range.mpr (by omega), ?_⟩
  refine ⟨q - 1, List.mem_range.mpr (by omega), ?_⟩
  have hskip : (p + q < d || d - p + q < d || p + q >= 7) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  simp [Nat.sub_add_cancel hd2, Nat.sub_add_cancel hp1, Nat.sub_add_cancel hq1, hskip]
  refine ⟨r0, by omega, r1, by omega, r2, by omega, r3, by omega,
    rfl, rfl, rfl, rfl⟩

theorem root7Params_mem_of_canonical_facts
    (d p q r0 r1 r2 r3 : Nat)
    (hd2 : 2 ≤ d) (hd7 : d < 7)
    (hp1 : 1 ≤ p) (hpd : p ≤ d / 2)
    (hq1 : 1 ≤ q) (hqd : q ≤ 7 - d)
    (hwbD : d ≤ p + q) (hwbD' : d ≤ d - p + q) (hwb7 : p + q < 7)
    (hr0 : r0 ≤ p) (hr1 : r1 ≤ d - p) (hr2 : r2 ≤ q) (hr3 : r3 ≤ 7 - d - q)
    (hwcWb : p + q ≤ r0 + r1 + r2 + r3) (hwc7 : r0 + r1 + r2 + r3 < 7)
    (hc0 : cMask d p q r0 r1 r2 r3 ≠ 0)
    (hca : cMask d p q r0 r1 r2 r3 ≠ aMask d)
    (hcb : cMask d p q r0 r1 r2 r3 ≠ bMask d p q)
    (ha3 : acute3Zero (aMask d) (cMask d p q r0 r1 r2 r3) = true)
    (hb3 : acute3Zero (bMask d p q) (cMask d p q r0 r1 r2 r3) = true)
    (hab3 : acute3Mask (aMask d) (bMask d p q) (cMask d p q r0 r1 r2 r3) = true)
    (hpopA : p + q ≤ popcnt 7 (cMask d p q r0 r1 r2 r3 ^^^ aMask d))
    (hpopB : d ≤ popcnt 7 (cMask d p q r0 r1 r2 r3 ^^^ bMask d p q)) :
    ({ d := d, p := p, q := q, r0 := r0, r1 := r1, r2 := r2, r3 := r3 } : Root7)
      ∈ root7Params := by
  let r : Root7 := { d := d, p := p, q := q, r0 := r0, r1 := r1, r2 := r2, r3 := r3 }
  have hraw := root7RawParams_mem_of_bounds d p q r0 r1 r2 r3
    hd2 hd7 hp1 hpd hq1 hqd hwbD hwbD' hwb7 hr0 hr1 hr2 hr3
  have hwb : (p + q < d || d - p + q < d || p + q >= 7) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hrr : (r0 > p || r1 > d - p || r2 > q || r3 > 7 - d - q) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hwc : (r0 + r1 + r2 + r3 < p + q || r0 + r1 + r2 + r3 >= 7) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hc : (cMask d p q r0 r1 r2 r3 == 0 || cMask d p q r0 r1 r2 r3 == aMask d ||
      cMask d p q r0 r1 r2 r3 == bMask d p q) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨hc0, hca⟩, hcb⟩
  have hpops : (popcnt 7 (cMask d p q r0 r1 r2 r3 ^^^ aMask d) < p + q ||
      popcnt 7 (cMask d p q r0 r1 r2 r3 ^^^ bMask d p q) < d) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hdNot2 : ¬ d < 2 := by omega
  have hdNot7 : ¬ d ≥ 7 := by omega
  have hpNot1 : ¬ p < 1 := by omega
  have hpNotD : ¬ p > d / 2 := by omega
  have hqNot1 : ¬ q < 1 := by omega
  have hqNotN : ¬ q > 7 - d := by omega
  have hok : root7OK r = true := by
    simp [root7OK, r, hdNot2, hdNot7, hpNot1, hpNotD, hqNot1, hqNotN,
      hwb, hrr, hwc, hc, ha3, hb3, hab3, hpops]
  apply List.mem_filter.mpr
  exact ⟨by simpa [r] using hraw, by simpa [r] using hok⟩

theorem exists_root7Params_normalized
    {S : List (Point 7)} (hS : IsAcute S) (hlen : 4 ≤ S.length) :
    ∃ d p q r0 r1 r2 r3 : Nat,
      ({ d := d, p := p, q := q, r0 := r0, r1 := r1, r2 := r2, r3 := r3 } : Root7)
        ∈ root7Params ∧
      ∃ S' : List (Point 7), IsAcute S' ∧ S'.length = S.length ∧ HyperEquiv S S' ∧
        zeroPoint 7 ∈ S' ∧ ofMask 7 (aMask d) ∈ S' ∧
        ofMask 7 (bMask d p q) ∈ S' ∧ ofMask 7 (cMask d p q r0 r1 r2 r3) ∈ S' ∧
        (∀ x ∈ S', x ≠ zeroPoint 7 → x ≠ ofMask 7 (aMask d) →
          x ≠ ofMask 7 (bMask d p q) → x ≠ ofMask 7 (cMask d p q r0 r1 r2 r3) →
          rootPred 7 d p q r0 r1 r2 r3 (toMask x) = true) ∧
        (∀ x y : Point 7, x ∈ S' → y ∈ S' → x ≠ y →
          x ≠ zeroPoint 7 → x ≠ ofMask 7 (aMask d) → x ≠ ofMask 7 (bMask d p q) →
          x ≠ ofMask 7 (cMask d p q r0 r1 r2 r3) → y ≠ zeroPoint 7 →
          y ≠ ofMask 7 (aMask d) → y ≠ ofMask 7 (bMask d p q) →
          y ≠ ofMask 7 (cMask d p q r0 r1 r2 r3) →
          compat 7 d (aMask d) (bMask d p q) (cMask d p q r0 r1 r2 r3)
            (toMask x) (toMask y) = true) := by
  rcases exists_canonical_root_with_symmetry (n := 7) hS hlen with
    ⟨d, p, q, r0, r1, r2, r3,
      hd2, hdn, hp1, hphalf, hq1, hqnd, hwb_d, hdab_d, hwb_n,
      hr0, hr1, hr2, hr3, hwc_wb, hwc_n,
      hc_ne0, hc_nea, hc_neb, ha30_ac, ha30_bc, ha3m_abc, hpop_ca, hpop_cb,
      S', hS', hS'_len, hHyper, hz', ha', hb', hc', hdist, hpred, hcompat⟩
  rcases hHyper with ⟨t, π, hS'eq⟩
  have hHyper' : HyperEquiv S S' := by
    refine ⟨π, permPoint π t, ?_⟩
    apply List.Perm.of_eq
    rw [hS'eq]
    apply List.map_congr_left
    intro x hx
    rw [permPoint_xorPoint]
  have hmem := root7Params_mem_of_canonical_facts d p q r0 r1 r2 r3
    hd2 hdn hp1 hphalf hq1 hqnd hwb_d hdab_d hwb_n hr0 hr1 hr2 hr3
    hwc_wb hwc_n hc_ne0 hc_nea hc_neb ha30_ac ha30_bc ha3m_abc hpop_ca hpop_cb
  exact ⟨d, p, q, r0, r1, r2, r3, hmem, S', hS', hS'_len, hHyper',
    hz', ha', hb', hc', hpred, hcompat⟩

end CubicAcuteSets

end
