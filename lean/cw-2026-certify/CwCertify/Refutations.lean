module

public import CwCertify.FastChecker

@[expose] public section

namespace CwCertify

theorem invalid_positive_bound {n k : Nat} {pos neg : List Nat} {i : Nat}
    (hi : i ∈ pos) (hb : n ≤ i) : ¬ IsCW n k pos neg := by
  intro h
  have := h.pos_lt i hi
  omega

theorem invalid_negative_bound {n k : Nat} {pos neg : List Nat} {i : Nat}
    (hi : i ∈ neg) (hb : n ≤ i) : ¬ IsCW n k pos neg := by
  intro h
  have := h.neg_lt i hi
  omega

theorem invalid_positive_duplicate {n k : Nat} {pos neg : List Nat}
    (hdup : ¬ pos.Nodup) : ¬ IsCW n k pos neg := by
  intro h
  exact hdup h.pos_nodup

theorem invalid_negative_duplicate {n k : Nat} {pos neg : List Nat}
    (hdup : ¬ neg.Nodup) : ¬ IsCW n k pos neg := by
  intro h
  exact hdup h.neg_nodup

theorem invalid_overlap {n k : Nat} {pos neg : List Nat} {i : Nat}
    (hp : i ∈ pos) (hn : i ∈ neg) : ¬ IsCW n k pos neg := by
  intro h
  exact h.disjoint i hp hn

theorem invalid_weight {n k : Nat} {pos neg : List Nat}
    (hw : pos.length + neg.length ≠ k) : ¬ IsCW n k pos neg := by
  intro h
  exact hw h.weight

theorem invalid_off_diagonal {n k : Nat} {pos neg : List Nat} {d : Nat}
    (hd : d < n) (hd0 : d ≠ 0) (hc : correlation n pos neg d ≠ 0) :
    ¬ IsCW n k pos neg := by
  intro h
  have hc' := h.corr d hd
  simp only [hd0, ite_false] at hc'
  exact hc hc'

theorem invalid_support_checker {n k : Nat} {pos neg : List Nat}
    (bad : ¬ Supports n k pos neg) : checkSupports n k pos neg = false := by
  cases h : checkSupports n k pos neg with
  | false => rfl
  | true => exact False.elim (bad (checkSupports_sound h))

theorem out_of_range_example : ¬ IsCW 4 1 [4] [] := by
  apply invalid_positive_bound (i := 4) <;> decide

theorem duplicate_example : ¬ IsCW 4 2 [1, 1] [] := by
  apply invalid_positive_duplicate
  decide

theorem overlap_example : ¬ IsCW 4 2 [1] [1] := by
  apply invalid_overlap (i := 1) <;> decide

theorem wrong_weight_example : ¬ IsCW 4 2 [1] [] := by
  apply invalid_weight
  decide

theorem nonzero_shift_example : ¬ IsCW 4 2 [0, 1] [] := by
  apply invalid_off_diagonal (d := 1) <;> decide

theorem invalid_zero_order {k : Nat} {pos neg : List Nat} : ¬ IsCW 0 k pos neg := by
  intro h
  have hp := h.positive
  omega

theorem invalid_diagonal {n k : Nat} {pos neg : List Nat}
    (hn : 0 < n) (hc : correlation n pos neg 0 ≠ (k : Int)) :
    ¬ IsCW n k pos neg := by
  intro h
  exact hc (by simpa using h.corr 0 hn)

theorem invalid_proper_support {n : Nat} {pos neg : List Nat} {d r : Nat}
    (hd : 1 < d) (hdiv : d ∣ n) (hc : ∀ i ∈ pos ++ neg, i % d = r) :
    ¬ ProperSupport n pos neg := by
  intro h
  exact h d hd hdiv r hc

theorem invalid_proper_checker {n : Nat} {pos neg : List Nat}
    (bad : ¬ ProperSupport n pos neg) : checkProper n pos neg = false := by
  cases h : checkProper n pos neg with
  | false => rfl
  | true => exact False.elim (bad (checkProper_sound h))

theorem singleton_not_proper : ¬ ProperSupport 4 [1] [] := by
  apply invalid_proper_support (d := 4) (r := 1) <;> decide

theorem singleton_proper_checker : checkProper 4 [1] [] = false :=
  invalid_proper_checker singleton_not_proper

theorem invalid_cw_checker {n k : Nat} {pos neg : List Nat}
    (bad : ¬ IsCW n k pos neg) : checkCW n k pos neg = false := by
  cases h : checkCW n k pos neg with
  | false => rfl
  | true => exact False.elim (bad (checkCW_sound h))

theorem out_of_range_checker : checkCW 4 1 [4] [] = false :=
  invalid_cw_checker out_of_range_example

theorem duplicate_checker : checkCW 4 2 [1, 1] [] = false :=
  invalid_cw_checker duplicate_example

theorem overlap_checker : checkCW 4 2 [1] [1] = false :=
  invalid_cw_checker overlap_example

theorem wrong_weight_checker : checkCW 4 2 [1] [] = false :=
  invalid_cw_checker wrong_weight_example

theorem nonzero_shift_checker : checkCW 4 2 [0, 1] [] = false :=
  invalid_cw_checker nonzero_shift_example

end CwCertify
