module

public import QhbQubitCertify.PolyCert

@[expose] public section

namespace QhbQubitCertify

theorem p1_identity (x y : Nat) :
    p1 x y + 12 * (x+y+6) * (8*x+3*y+27) * (3*x+2*y+13) * (8*x+6*y+37) =
      (9*x+4*y+33)^2 * (7*x+6*y+35)^2 := by
  unfold p1
  grind

theorem p2_identity (x y : Nat) :
    p2 x y + 864 * (x+y+6)^2 * (7*x+6*y+35)^4 * (8*x+3*y+27)^2 * (5*x+4*y+26)^2 * (3*x+2*y+13)^2 * (x+2) =
      p1 x y ^ 2 * (5*x+4*y+24) * (7*x+6*y+39)^4 := by
  unfold p1 p2
  grind

theorem p3_identity (x y : Nat) :
    p3 x y + 12 * (x+y+10) * (8*x+3*y+44) * (y+8) * (3*x+2*y+22) * (8*x+6*y+63) * (7*x+6*y+62)^2 +
      36 * (x+y+10) * (8*x+3*y+44) * (7*x+6*y+60)^2 * (5*x+4*y+42) * (3*x+2*y+22) =
      (9*x+4*y+54)^2 * (y+8) * (7*x+6*y+60)^2 * (7*x+6*y+62)^2 := by
  unfold p3
  grind

end QhbQubitCertify

end
