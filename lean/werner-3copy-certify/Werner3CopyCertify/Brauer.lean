module

public import Werner3CopyCertify.PartialTranspose

@[expose] public section

namespace Werner3CopyCertify

/-- The partial transpose of the swap contracts a two-site vector onto the
unnormalised maximally entangled vector. -/
def contraction {d : Nat} (v : SiteVector d) : SiteVector d :=
  fun i j => if j = i then omegaPair v else 0

/-- Closing a contraction loop contributes the local dimension. -/
theorem contraction_square {d : Nat} (v : SiteVector d) (i j : Fin d) :
    contraction (contraction v) i j = (d : Rat) * contraction v i j := by
  have h : omegaPair (contraction v) = (d : Rat) * omegaPair v := by
    simp only [omegaPair, contraction, ↓reduceIte, sumFin_const]
  simp only [contraction, h]
  split <;> simp

/-- Matrix entries of the contraction, in the product basis. -/
def contractionEntry {d : Nat} (i j k l : Fin d) : Rat :=
  if j = i ∧ l = k then 1 else 0

/-- Product-basis matrix of the swap. -/
def swapEntry {d : Nat} (i j k l : Fin d) : Rat :=
  if i = l ∧ j = k then 1 else 0

/-- Transposing the second site of the swap gives the contraction matrix. -/
theorem partialTranspose_swap {d : Nat} (i j k l : Fin d) :
    swapEntry i l k j = contractionEntry i j k l := by
  simp only [swapEntry, contractionEntry, eq_comm]

/-- Matrix multiplication by the contraction entry agrees with its vector action. -/
theorem contractionEntry_action {d : Nat} (v : SiteVector d) (i j : Fin d) :
    (sumFin d fun k => sumFin d fun l => contractionEntry i j k l * v k l) =
      contraction v i j := by
  by_cases h : j = i
  · have he (k : Fin d) :
        (sumFin d fun l => contractionEntry i j k l * v k l) = v k k := by
      have hr : (fun l => contractionEntry i j k l * v k l) =
          (fun l => if l = k then v k l else 0) := by
        funext l
        simp only [contractionEntry, h, true_and]
        split <;> simp
      rw [hr, sumFin_delta]
    rw [show (fun k => sumFin d fun l => contractionEntry i j k l * v k l) =
      (fun k => v k k) from funext he]
    simp only [contraction, h, ↓reduceIte, omegaPair]
  · simp only [contractionEntry, h, false_and, ↓reduceIte, Rat.zero_mul,
      contraction]
    have hz : (sumFin d fun _ => (0 : Rat)) = 0 := by
      rw [sumFin_const]
      simp
    simp only [hz]

/-- The contraction is self-adjoint: transposing its matrix leaves it fixed. -/
theorem contractionEntry_transpose {d : Nat} (i j k l : Fin d) :
    contractionEntry i j k l = contractionEntry k l i j := by
  simp only [contractionEntry, and_comm]

/-- The stated simple-block dimensions have the regular algebra dimension. -/
theorem empty_block_dimensions : 1^2 + 3^2 + 2^2 + 3^2 + 1^2 = (24 : Nat) := by
  decide +kernel

theorem singleton_block_dimensions : 1^2 + 2^2 + 1^2 + 3^2 + 3^2 = (24 : Nat) := by
  decide +kernel

theorem pair_block_dimensions : 1^2 + 1^2 + 1^2 + 1^2 + 4^2 + 2^2 = (24 : Nat) := by
  decide +kernel

end Werner3CopyCertify

end
