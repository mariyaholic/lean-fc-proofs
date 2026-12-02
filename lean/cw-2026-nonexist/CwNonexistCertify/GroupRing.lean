module

public import Std

@[expose] public section

namespace CwNonexistCertify

/-- Iteration of an endomorphism, with the zeroth iterate equal to the input. -/
def endoIter {R : Type} (F : R → R) : Nat → R → R
  | 0, x => x
  | m + 1, x => F (endoIter F m x)

/-- Product of the first `m` iterates of an element. -/
def orbitProduct {R : Type} [Lean.Grind.CommRing R] (F : R → R) (x : R) : Nat → R
  | 0 => 1
  | m + 1 => orbitProduct F x m * endoIter F m x

section
variable {R : Type} [Lean.Grind.CommRing R]
variable (F : R → R)

theorem endoIter_mul (Fmul : ∀ x y, F (x * y) = F x * F y) (m : Nat) (x y : R) :
    endoIter F m (x * y) = endoIter F m x * endoIter F m y := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [endoIter, ih, Fmul]

omit [Lean.Grind.CommRing R] in
theorem endoIter_shift (m : Nat) (x : R) :
    endoIter F m (F x) = endoIter F (m + 1) x := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [endoIter, ih]

theorem orbitProduct_mul (Fmul : ∀ x y, F (x * y) = F x * F y) (m : Nat) (x y : R) :
    orbitProduct F (x * y) m = orbitProduct F x m * orbitProduct F y m := by
  induction m with
  | zero => simp only [orbitProduct]; grind
  | succ m ih =>
    simp only [orbitProduct, endoIter_mul F Fmul, ih]
    grind

theorem orbitProduct_first (m : Nat) (x : R) :
    orbitProduct F x (m + 1) = x * orbitProduct F (F x) m := by
  induction m with
  | zero => simp only [orbitProduct, endoIter]; grind
  | succ m ih =>
    change orbitProduct F x (m + 1) * endoIter F (m + 1) x =
      x * (orbitProduct F (F x) m * endoIter F m (F x))
    rw [ih, endoIter_shift]
    grind

/-- A periodic orbit has the same product after advancing its starting point. -/
theorem orbitProduct_rotate (m : Nat) (x : R)
    (period : endoIter F (m + 1) x = x) :
    orbitProduct F (F x) (m + 1) = orbitProduct F x (m + 1) := by
  rw [orbitProduct, endoIter_shift, period, orbitProduct_first]
  grind

/-- The product of a fixed element over an orbit is its ordinary power. -/
theorem orbitProduct_fixed (x : R) (fixed : F x = x) (m : Nat) :
    orbitProduct F x m = x ^ m := by
  have iter_fixed : ∀ j, endoIter F j x = x := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => simp only [endoIter, ih, fixed]
  induction m with
  | zero => simp only [orbitProduct, Lean.Grind.Semiring.pow_zero]
  | succ m ih => simp only [orbitProduct, ih, iter_fixed, Lean.Grind.Semiring.pow_succ]

/-- Multiplying a norm identity along a periodic orbit gives a power of the norm. -/
theorem orbitProduct_telescopes (Fmul : ∀ x y, F (x * y) = F x * F y) (m : Nat) (a b k : R)
    (period : endoIter F (m + 1) a = a)
    (norm : a * b = k)
    (fixed : F k = k) :
    orbitProduct F (F a * b) (m + 1) = k ^ (m + 1) := by
  rw [orbitProduct_mul F Fmul, orbitProduct_rotate F m a period,
      ← orbitProduct_mul F Fmul, norm]
  have iter_fixed : ∀ j, endoIter F j k = k := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => simp only [endoIter, ih, fixed]
  have prod_fixed : ∀ j, orbitProduct F k j = k ^ j := by
    intro j
    induction j with
    | zero => simp only [orbitProduct, Lean.Grind.Semiring.pow_zero]
    | succ j ih => simp only [orbitProduct, ih, iter_fixed, Lean.Grind.Semiring.pow_succ]
  exact prod_fixed _

end
end CwNonexistCertify
