module

public import KissingCodesCertify.LeechPartitionE7

@[expose] public section

namespace KissingCodesCertify

/-- Replicating the final three coordinates realizes the weighted Gram matrix
    by integer coordinates in ten dimensions. -/
noncomputable def e7Integral (i : Fin 126) (j : Fin 10) : Int :=
  if h : j.val < 7 then e7Coord i ⟨j.val, h⟩
  else e7Coord i ⟨j.val - 3, by omega⟩

theorem e7Integral_dot (i j : Fin 126) :
    dot (e7Integral i) (e7Integral j) = e7Inner i j := by
  unfold e7Integral e7Inner
  generalize e7Coord i = x, e7Coord j = y
  change 0 + x 0 * y 0 + x 1 * y 1 +
    x 2 * y 2 + x 3 * y 3 +
    x 4 * y 4 + x 5 * y 5 +
    x 6 * y 6 + x 4 * y 4 +
    x 5 * y 5 + x 6 * y 6 = _
  simp only [Int.mul_assoc]
  omega

theorem e7_integral_kissing : IsKissingCode 10 (8 : Int) 126 e7Integral := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i
    rw [e7Integral_dot]
    exact e7_norm i
  · intro i j h
    rw [e7Integral_dot]
    have hdot := e7_separated i j h
    omega

end KissingCodesCertify
