module

public import Werner3CopyCertify.FiniteSums

@[expose] public section

namespace Werner3CopyCertify

abbrev SiteVector (d : Nat) := Fin d → Fin d → Rat

def siteNorm {d : Nat} (v : SiteVector d) : Rat :=
  sumFin d fun i => sumFin d fun j => v i j * v i j

def omegaPair {d : Nat} (v : SiteVector d) : Rat := sumFin d fun i => v i i

/-- Quadratic form of the partial transpose of the numerator of the Werner state. -/
def ptForm {d : Nat} (a : Rat) (v : SiteVector d) : Rat :=
  siteNorm v - a * omegaPair v * omegaPair v

/-- A Gaussian rational test vector is specified by its real and imaginary parts. -/
def IsPPT (d : Nat) (a : Rat) : Prop :=
  ∀ re im : SiteVector d, 0 ≤ ptForm a re + ptForm a im

private theorem diagonal_bound {d : Nat} (v : SiteVector d) :
    (omegaPair v)*(omegaPair v) ≤ (d : Rat)*siteNorm v := by
  have hc := sum_cauchy (sumFin d) (sumFin_linear d) (sumFin_nonneg d)
    (fun _ => 1) (fun i => v i i)
  simp only [Rat.one_mul, sumFin_const, Rat.mul_one] at hc
  have hr (i : Fin d) : v i i*v i i ≤ sumFin d (fun j => v i j*v i j) := by
    let rest := fun j => if j = i then 0 else v i j*v i j
    have hp : 0 ≤ sumFin d rest := sumFin_nonneg d _ fun j => by
      dsimp [rest]; split <;> first | exact Rat.le_refl | exact square_nonneg _
    have he (j : Fin d) : v i j*v i j =
        (if j = i then v i j*v i j else 0) + rest j := by
      simp only [rest]; split <;> grind only
    rw [show (fun j => v i j*v i j) = _ from funext he, sumFin_add, sumFin_delta]
    grind only
  have hp := sumFin_nonneg d (fun i => (sumFin d fun j => v i j*v i j)-v i i*v i i) fun i => by have := hr i; grind only
  have he : (fun i => (sumFin d fun j => v i j*v i j)-v i i*v i i) =
      (fun i => 1*(sumFin d fun j => v i j*v i j)+(-1)*(v i i*v i i)) := by
    funext i; grind only
  rw [he, sumFin_linear] at hp
  have hd : (0 : Rat) ≤ d := Rat.natCast_nonneg
  apply Rat.le_trans hc
  apply Rat.mul_le_mul_of_nonneg_left _ hd
  unfold siteNorm
  grind only

theorem partialTranspose_nonneg {d : Nat} (hd : 0 < d) (a : Rat) (ha : a ≤ 1/(d : Rat))
    (v : SiteVector d) : 0 ≤ ptForm a v := by
  have hD : (0 : Rat) < d := Rat.natCast_pos.mpr hd
  have hn : (d : Rat) ≠ 0 := by grind only
  have h := diagonal_bound v
  have hi : (0 : Rat) ≤ (d : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hD)
  have h' := Rat.mul_le_mul_of_nonneg_left h hi
  have h'' := Rat.mul_le_mul_of_nonneg_right ha (square_nonneg (omegaPair v))
  have cancel := Rat.div_mul_cancel (a := 1) hn
  have eqr : (d : Rat)⁻¹*((d : Rat)*siteNorm v) = siteNorm v := by grind only
  rw [eqr] at h'
  unfold ptForm
  grind only

def omegaVector (d : Nat) : SiteVector d := fun i j => if j = i then 1 else 0

theorem ptForm_omega (d : Nat) (a : Rat) :
    ptForm a (omegaVector d) = (d : Rat) * (1-a*d) := by
  simp only [ptForm, siteNorm, omegaPair, omegaVector, sumFin_const]
  have h (i : Fin d) : (sumFin d fun j => (if j = i then 1 else 0)*(if j = i then 1 else 0)) = 1 := by
    have he (j : Fin d) : (if j = i then 1 else 0)*(if j = i then 1 else 0) =
        (if j = i then (1 : Rat) else 0) := by split <;> decide +kernel
    rw [show (fun j => _) = _ from funext he]
    exact sumFin_delta d i (fun _ => 1)
  simp only [h, sumFin_const]
  grind only

theorem ppt_iff {d : Nat} (hd : 0 < d) (a : Rat) : IsPPT d a ↔ a ≤ 1/(d : Rat) := by
  constructor
  · intro h
    have hh := h (omegaVector d) (omegaVector d)
    rw [ptForm_omega] at hh
    have hD : (0 : Rat) < d := Rat.natCast_pos.mpr hd
    have hn : (d : Rat) ≠ 0 := by grind only
    have cancel := Rat.div_mul_cancel (a := 1) hn
    apply Classical.byContradiction
    intro hh'
    have h1 : 0 < a-1/(d : Rat) := by grind only
    have h2 := Rat.mul_pos h1 hD
    have h3 : 0 < a*d-1 := by grind only
    have h4 := Rat.mul_pos hD h3
    grind only
  · intro h u v
    exact Rat.add_nonneg (partialTranspose_nonneg hd a h u) (partialTranspose_nonneg hd a h v)

theorem uniformWindow_npt {d : Nat} (hd : 3 ≤ d) {a : Rat} (ha : 1/(d : Rat) < a) :
    ¬ IsPPT d a := fun h => (Rat.not_le.mpr ha) ((ppt_iff (by omega) a).mp h)

end Werner3CopyCertify

end
