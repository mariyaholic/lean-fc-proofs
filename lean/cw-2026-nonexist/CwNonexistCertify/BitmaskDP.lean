module

public import Std

@[expose] public section

namespace CwNonexistCertify

/-- Disjoint positive and negative selections from a list of orbit sizes. -/
inductive SignedSelection : List Nat → Nat → Nat → Prop
  | nil : SignedSelection [] 0 0
  | zero {s ss p q} : SignedSelection ss p q → SignedSelection (s :: ss) p q
  | positive {s ss p q} : SignedSelection ss p q → SignedSelection (s :: ss) (s + p) q
  | negative {s ss p q} : SignedSelection ss p q → SignedSelection (s :: ss) p (s + q)

theorem SignedSelection.swap {ss : List Nat} {p q : Nat} (h : SignedSelection ss p q) :
    SignedSelection ss q p := by
  induction h with
  | nil => exact .nil
  | zero _ ih => exact .zero ih
  | positive _ ih => exact .negative ih
  | negative _ ih => exact .positive ih

/-- A packed table of reachable pairs; the second coordinate occupies one row. -/
def signedTable (stride : Nat) : List Nat → Nat
  | [] => 1
  | s :: ss =>
      let bits := signedTable stride ss
      bits ||| (bits <<< (s * stride)) ||| (bits <<< s)

/-- Every signed selection is represented in the packed table. -/
theorem signedTable_complete (stride : Nat) {ss : List Nat} {p q : Nat}
    (h : SignedSelection ss p q) : (signedTable stride ss).testBit (p * stride + q) = true := by
  induction h with
  | nil => simp [signedTable]
  | @zero s ss p q h ih => simp [signedTable, ih]
  | @positive s ss p q h ih =>
      simp only [signedTable, Nat.testBit_or, Bool.or_eq_true]
      left
      right
      rw [Nat.testBit_shiftLeft]
      simp only [Nat.add_mul]
      have he : s * stride ≤ (s * stride + p * stride) + q := by omega
      simp only [he]
      have ha : (s * stride + p * stride) + q - s * stride = p * stride + q := by omega
      rw [ha]
      exact ih
  | @negative s ss p q h ih =>
      simp only [signedTable, Nat.testBit_or, Bool.or_eq_true]
      right
      rw [Nat.testBit_shiftLeft]
      have he : s ≤ p * stride + (s + q) := by omega
      simp only [he]
      have ha : p * stride + (s + q) - s = p * stride + q := by omega
      rw [ha]
      exact ih

/-- Rejection is sound even if the chosen stride admits extra table bits. -/
theorem no_signedSelection_of_testBit_false (stride : Nat) (ss : List Nat) (p q : Nat)
    (h : (signedTable stride ss).testBit (p * stride + q) = false) :
    ¬ SignedSelection ss p q := by
  intro hs
  have ht := signedTable_complete stride hs
  rw [h] at ht
  contradiction

end CwNonexistCertify
