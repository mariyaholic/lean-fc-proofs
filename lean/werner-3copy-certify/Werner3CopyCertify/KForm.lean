module

public import Std

@[expose] public section

namespace Werner3CopyCertify

/-- The determinant of the two-dyad Gram form. -/
def detForm (h00 h01 h10 h11 : Int) : Int := h00 * h11 - h01 * h10

/-- Four-replica hand form with the minus sign. -/
def handMinus (a00 a01 a10 a11 b00 b01 b10 b11 : Int) : Int :=
  a00 * b11 + a11 * b00 - (a01 * b10 + a10 * b01)

/-- The symmetric hand form is twice the determinant. -/
theorem handMinus_self (h00 h01 h10 h11 : Int) :
    handMinus h00 h01 h10 h11 h00 h01 h10 h11 =
      2 * detForm h00 h01 h10 h11 := by
  simp only [handMinus, detForm, Int.mul_comm h11 h00, Int.mul_comm h10 h01,
    Int.mul_sub]
  omega

end Werner3CopyCertify

end
