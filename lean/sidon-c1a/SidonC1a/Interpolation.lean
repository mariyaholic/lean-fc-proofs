module

public import SidonC1a.Definitions

@[expose] public section

namespace SidonC1a

theorem diagonalLength_cell (m k : Nat) (u : Rat) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    diagonalLength ((k : Rat) + u) m =
      (if m = k then u else 0) + (if m+1 = k then 1-u else 0) := by
  have castLe (a b : Nat) (h : a ≤ b) : (a : Rat) ≤ b := Rat.natCast_le_natCast.mpr h
  have hcases : m = k ∨ m+1 = k ∨ k+1 ≤ m ∨ m+2 ≤ k := by omega
  rcases hcases with h | h | h | h
  · subst k
    grind [diagonalLength, overlap]
  · subst k
    simp only [Rat.natCast_add, Rat.natCast_ofNat]
    grind [diagonalLength, overlap]
  · have hh := castLe _ _ h
    simp only [Rat.natCast_add, Rat.natCast_ofNat] at hh
    grind [diagonalLength, overlap]
  · have hh := castLe _ _ h
    simp only [Rat.natCast_add, Rat.natCast_ofNat] at hh
    grind [diagonalLength, overlap]

private theorem ratSum_add (f g : Nat → Rat) (n : Nat) :
    ratSum (fun i => f i + g i) n = ratSum f n + ratSum g n := by
  induction n with
  | zero => change (0 : Rat) = 0+0; decide +kernel
  | succ n ih => simp only [ratSum, ih]; grind

private theorem ratSum_pick (k n : Nat) (v : Rat) :
    ratSum (fun i => if i = k then v else 0) n = if k < n then v else 0 := by
  induction n with
  | zero => simp [ratSum]
  | succ n ih => simp only [ratSum, ih]; split <;> split <;> grind

private theorem ratSum_congr {f g : Nat → Rat} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : ratSum f n = ratSum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ratSum]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem diagonal_interpolation (a : Nat → Nat) (n k : Nat) (u : Rat)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ratSum (fun m => (convolution a m : Rat) * diagonalLength ((k : Rat) + u) m) (2*n-1) =
      (1-u) * (knotPeak n a k : Rat) + u * (knotPeak n a (k+1) : Rat) := by
  let c := convolution a
  calc
    _ = ratSum (fun m => (if m = k then u * (c k : Rat) else 0) +
            (if m = k-1 then (if k=0 then 0 else (1-u) * (c (k-1) : Rat)) else 0)) (2*n-1) := by
              apply ratSum_congr
              intro i _
              rw [diagonalLength_cell i k u hu hu']
              dsimp only [c]
              split <;> split <;> grind
    _ = _ := by
      rw [ratSum_add, ratSum_pick, ratSum_pick]
      simp only [knotPeak, Nat.add_sub_cancel, c]
      by_cases hk : k = 0
      · subst k
        by_cases hn : 0 < 2*n-1 <;> simp_all <;> grind
      · have e : k-1 < 2*n-1 ↔ k ≤ 2*n-1 := by omega
        have e' : k+1 ≤ 2*n-1 ↔ k < 2*n-1 := Iff.rfl
        simp only [hk, ite_false, show 0 < k by omega, true_and, e, e']
        by_cases h₁ : k < 2*n-1 <;> by_cases h₂ : k ≤ 2*n-1 <;>
          simp only [h₁, h₂, ite_true, ite_false] <;> grind

/-- The exact autoconvolution is affine on each closed grid segment. -/
theorem autoIntegral_cell (n : Nat) (a : Nat → Nat) (k : Nat) (u : Rat)
    (hn : 0 < n) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    autoIntegral n a (knot n k + u / (2*n)) =
      ((1-u) * (knotPeak n a k : Rat) + u * (knotPeak n a (k+1) : Rat)) / (2*n) := by
  have hz : (2*(n : Rat)) ≠ 0 := by have := Rat.natCast_pos.mpr hn; grind
  have scale : (knot n k + u/(2*n) + 1/2)*(2*n) = (k : Rat)+u := by
    have h₁ := Rat.div_mul_cancel (a := (k:Rat)) hz
    have h₂ := Rat.div_mul_cancel (a := u) hz
    unfold knot
    grind
  unfold autoIntegral
  rw [scale, diagonal_interpolation a n k u hu hu']

theorem autoIntegral_knot (n : Nat) (a : Nat → Nat) (k : Nat) (hn : 0 < n) :
    autoIntegral n a (knot n k) = (knotPeak n a k : Rat) / (2*n) := by
  have h := autoIntegral_cell n a k 0 hn (by decide +kernel) (by decide +kernel)
  have hz : (0 : Rat) / (2*n) = 0 := by rw [Rat.div_def, Rat.zero_mul]
  rw [hz, Rat.add_zero] at h
  grind

theorem endpoint_peaks (n : Nat) (a : Nat → Nat) :
    knotPeak n a 0 = 0 ∧ knotPeak n a (2*n) = 0 := by
  unfold knotPeak
  grind

theorem interior_peak (n : Nat) (a : Nat → Nat) (m : Nat) (hm : m < 2*n-1) :
    knotPeak n a (m+1) = convolution a m := by
  simp [knotPeak, show m + 1 ≤ 2*n-1 by omega]

theorem knotPeak_le {n M : Nat} {a : Nat → Nat}
    (h : ∀ i, i < 2*n-1 → convolution a i ≤ M) (k : Nat) : knotPeak n a k ≤ M := by
  unfold knotPeak
  split
  · apply h; omega
  · omega

private theorem grid_coordinate (n : Nat) (t : Rat) (hn : 0 < n) (ht : -1/2 ≤ t) :
    ∃ (k : Nat) (u : Rat), 0 ≤ u ∧ u ≤ 1 ∧ t = knot n k + u / (2*n) := by
  let x := (t+1/2)*(2*n)
  have hd : 0 < (2*(n:Rat)) := by have := Rat.natCast_pos.mpr hn; grind
  have hx : 0 ≤ x := by
    apply Rat.mul_nonneg <;> grind
  have hf : 0 ≤ x.floor := Rat.le_floor_iff.mpr (by simpa using hx)
  have hk : ((x.floor.toNat : Nat) : Rat) = (x.floor : Rat) := by
    rw [← Rat.intCast_natCast, Int.toNat_of_nonneg hf]
  refine ⟨x.floor.toNat, x - x.floor, ?_, ?_, ?_⟩
  · have := Rat.floor_le x; grind
  · have := Rat.lt_floor_add_one x; simp only [Rat.intCast_add, Rat.intCast_one] at this
    grind
  · unfold knot
    rw [hk]
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right (hc := hd)
    all_goals
      have h₁ := Rat.div_mul_cancel (a := (x.floor:Rat)) (show (2*(n:Rat)) ≠ 0 by grind)
      have h₂ := Rat.div_mul_cancel (a := x - x.floor) (show (2*(n:Rat)) ≠ 0 by grind)
      dsimp only [x] at *
      grind

/-- Every rational shift in the convolution support satisfies the peak bound. -/
theorem autoIntegral_le {n M : Nat} {a : Nat → Nat} (hn : 0 < n)
    (h : ∀ i, i < 2*n-1 → convolution a i ≤ M) (t : Rat) (ht : -1/2 ≤ t) :
    autoIntegral n a t ≤ (M : Rat) / (2*n) := by
  obtain ⟨k, u, hu, hu', rfl⟩ := grid_coordinate n t hn ht
  rw [autoIntegral_cell n a k u hn hu hu']
  have h₁ := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (knotPeak_le h k))
    (show 0 ≤ 1-u by grind)
  have h₂ := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (knotPeak_le h (k+1))) hu
  have hd : 0 < 2*(n:Rat) := by have := Rat.natCast_pos.mpr hn; grind
  apply Rat.le_of_mul_le_mul_right (hc := hd)
  rw [Rat.div_mul_cancel (by grind), Rat.div_mul_cancel (by grind)]
  grind

/-- Divide the pointwise bound by the squared integral of the input. -/
theorem normalized_le {n M : Nat} {a : Nat → Nat} (hn : 0 < n) (hs : 0 < sumUp a n)
    (h : ∀ i, i < 2*n-1 → convolution a i ≤ M) (t : Rat) (ht : -1/2 ≤ t) :
    autoIntegral n a t / stepMass n a ^ 2 ≤ ratioBound n M (sumUp a n) := by
  have hd : 0 < 2*(n:Rat) := by have := Rat.natCast_pos.mpr hn; grind
  have hs' := Rat.natCast_pos.mpr hs
  have hm := Rat.div_mul_cancel (a := (sumUp a n : Rat)) (show 2*(n:Rat) ≠ 0 by grind)
  have hmpos : 0 < stepMass n a := by unfold stepMass; exact Rat.mul_pos hs' (Rat.inv_pos.mpr hd)
  have hpeak := autoIntegral_le hn h t ht
  have hM := Rat.div_mul_cancel (a := (M : Rat)) (show 2*(n:Rat) ≠ 0 by grind)
  have scaled := Rat.mul_le_mul_of_nonneg_right hpeak (show 0 ≤ 2*(n:Rat) by grind)
  rw [hM] at scaled
  have hmass : stepMass n a * (2*n) = (sumUp a n : Rat) := hm
  have hs2 : 0 < (sumUp a n : Rat)^2 := by simpa [Rat.pow_succ] using Rat.mul_pos hs' hs'
  have hm2 : 0 < stepMass n a ^ 2 := by simpa [Rat.pow_succ] using Rat.mul_pos hmpos hmpos
  have hr := Rat.div_mul_cancel (a := autoIntegral n a t) (show stepMass n a ^ 2 ≠ 0 by grind)
  have hb := Rat.div_mul_cancel (a := ((2*n*M : Nat):Rat)) (show (sumUp a n : Rat)^2 ≠ 0 by grind)
  unfold ratioBound
  simp only [Rat.natCast_mul, Rat.natCast_ofNat] at hb ⊢
  apply Rat.le_of_mul_le_mul_right (hc := hs2)
  rw [hb]
  calc
    _ = (autoIntegral n a t / stepMass n a ^ 2) * (stepMass n a ^ 2) * (2*n)^2 := by grind
    _ = autoIntegral n a t * (2*n)^2 := by rw [hr]
    _ ≤ _ := by
      have := Rat.mul_le_mul_of_nonneg_right scaled (show 0 ≤ 2*(n:Rat) by grind)
      grind only

end SidonC1a
