module

public import Std

@[expose] public section

namespace KissingCodesCertify

/-- The coordinate inner product, summing from coordinate zero upwards. -/
def dot {α : Type} [Zero α] [Add α] [Mul α] {d : Nat}
    (u v : Fin d → α) : α :=
  match d with
  | 0 => 0
  | n + 1 => dot (fun i : Fin n => u i.castSucc) (fun i => v i.castSucc) +
      u (Fin.last n) * v (Fin.last n)

/-- An indexed spherical code with squared radius R and minimum angle 60 degrees. -/
structure IsKissingCode {α : Type} [Zero α] [Add α] [Mul α] [LE α] [LT α]
    (d : Nat) (R : α) (N : Nat) (pts : Fin N → Fin d → α) : Prop where
  positive : 0 < R
  norm : ∀ i, dot (pts i) (pts i) = R
  separated : ∀ i j, i ≠ j → dot (pts i) (pts j) + dot (pts i) (pts j) ≤ R

end KissingCodesCertify
