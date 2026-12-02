module

public import KissingCodesCertify.Basic

@[expose] public section

namespace KissingCodesCertify

section
variable {α : Type} [Zero α] [Add α] [Mul α] [LE α] [LT α]
  {d N : Nat} {R : α} {p : Fin N → Fin d → α}

theorem wrong_norm_refutes (i : Fin N) (h : dot (p i) (p i) ≠ R) :
    ¬ IsKissingCode d R N p := fun code => h (code.norm i)

theorem excessive_inner_product_refutes (i j : Fin N) (hij : i ≠ j)
    (h : ¬ dot (p i) (p j) + dot (p i) (p j) ≤ R) :
    ¬ IsKissingCode d R N p := fun code => h (code.separated i j hij)

theorem duplicate_refutes_of_double (hR : 0 < R → ¬ R + R ≤ R)
    (i j : Fin N) (hij : i ≠ j) (heq : p i = p j) : ¬ IsKissingCode d R N p := by
  intro code
  have hs := code.separated i j hij
  rw [heq, code.norm] at hs
  exact hR code.positive hs

end

theorem duplicate_int_refutes {d N : Nat} {R : Int} {p : Fin N → Fin d → Int}
    (i j : Fin N) (hij : i ≠ j) (heq : p i = p j) : ¬ IsKissingCode d R N p :=
  duplicate_refutes_of_double (by omega) i j hij heq

theorem duplicate_rat_refutes {d N : Nat} {R : Rat} {p : Fin N → Fin d → Rat}
    (i j : Fin N) (hij : i ≠ j) (heq : p i = p j) : ¬ IsKissingCode d R N p :=
  duplicate_refutes_of_double (by intro h; rw [Rat.not_le]; simpa only [Rat.add_zero] using
    (Rat.add_lt_add_left (c := R)).mpr h) i j hij heq

end KissingCodesCertify
