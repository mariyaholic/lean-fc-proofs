module

public import AmeMdsCertify.Concrete
public import AmeMdsCertify.HermitianMDS

@[expose] public section

namespace AmeMdsCertify

/-- This diagonal matrix has orthogonal systematic-generator rows, but a zero minor. -/
def orthogonalWithZeroMinor (i j : Fin 2) : Elt 5 :=
  if i = j then (2, 0) else (0, 0)

theorem orthogonal_with_zero_minor :
    HermitianIdentity (3 : Fin 5) orthogonalWithZeroMinor ∧
      checkMinorsAt (3 : Fin 5) orthogonalWithZeroMinor 1 = false := by
  unfold HermitianIdentity
  decide +kernel

theorem hermitian_does_not_imply_all_minors :
    ∃ a : Fin 2 → Fin 2 → Elt 5,
      HermitianIdentity (3 : Fin 5) a ∧ ¬ AllMinorsNonzero (3 : Fin 5) a := by
  refine ⟨orthogonalWithZeroMinor, orthogonal_with_zero_minor.1, ?_⟩
  intro h
  have hcheck := h 1 (by decide)
  have hfalse := orthogonal_with_zero_minor.2
  simp [hfalse] at hcheck

/-- The first generator row is a nonzero word of weight two. -/
def sparseMessage (i : Fin 2) : Elt 5 := if i = 0 then (1, 0) else (0, 0)

def sparseCode : (Fin 2 → Elt 5) → Fin 4 → Elt 5 :=
  encodeMatrix (mul (3 : Fin 5)) (systematic orthogonalWithZeroMinor)

theorem sparseMessage_ne_zero : sparseMessage ≠ (fun _ => 0) := by
  intro h
  have h0 := congrFun h (0 : Fin 2)
  have hf : sparseMessage 0 ≠ (0 : Elt 5) := by decide +kernel
  exact hf h0

theorem sparse_word_weight : hammingWeight (sparseCode sparseMessage) = 2 := by
  decide +kernel

theorem orthogonal_does_not_imply_mds : ¬ IsMDS sparseCode := by
  intro h
  have hw := h sparseMessage sparseMessage_ne_zero
  rw [sparse_word_weight] at hw
  omega

/-- The one-by-one all-one matrix has a nonzero minor but fails the Hermitian identity. -/
def nonHermitianWithNonzeroMinor (_ _ : Fin 1) : Elt 5 := (1, 0)

theorem all_minors_do_not_imply_hermitian :
    AllMinorsNonzero (3 : Fin 5) nonHermitianWithNonzeroMinor ∧
      ¬ HermitianIdentity (3 : Fin 5) nonHermitianWithNonzeroMinor := by
  unfold AllMinorsNonzero HermitianIdentity
  decide +kernel

/-- A reducible quadratic relation can create zero divisors. -/
theorem reducible_extension_has_zero_divisors :
    let x : Elt 11 := (5, 1)
    let y : Elt 11 := (5, 10)
    x ≠ zero 11 ∧ y ≠ zero 11 ∧ mul (3 : Fin 11) x y = zero 11 := by
  decide +kernel

end AmeMdsCertify
