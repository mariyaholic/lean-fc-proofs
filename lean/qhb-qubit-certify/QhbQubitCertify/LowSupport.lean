module

public import Std

@[expose] public section

namespace QhbQubitCertify

-- Cross-multiplied forms of the identities in S69, S73, S77 and S81.
theorem lowSupport_s2 (x : Nat) :
    (18*x+7)^2 * ((14*x+9)*(17*x+9)) =
      (8*(x+1)*(16*x+5))*((18*x+9)*(22*x+9)) +
        (26424*x^4+37764*x^3+21526*x^2+6075*x+729) := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_one, Nat.mul_add, Nat.add_mul]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, Nat.reduceMul]
  simp only [← Nat.mul_assoc]
  omega

theorem lowSupport_s3 (x : Nat) :
    (9*x+10)^2 * ((7*x+12)*(47*x+72)) =
      (32*(x+2)*(x+1))*((9*x+12)*(79*x+108)) +
        (3897*x^4+16032*x^3+23828*x^2+15024*x+3456) := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_one, Nat.mul_add, Nat.add_mul]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, Nat.reduceMul]
  simp only [← Nat.mul_assoc]
  omega

theorem lowSupport_s5 (x : Nat) :
    (9*x+32)^2 * (5*(7*x+32)*(5*x+22)*(53*x+214)) =
      (4*(x+5)*(8*x+27))*((3*x+12)*(6451*x^2+51814*x+103744)) +
        (131979*x^5+2477928*x^4+18612008*x^3+69931704*x^2+131509536*x+99097600) := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_add, Nat.add_mul]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, Nat.reduceMul]
  simp only [← Nat.mul_assoc]
  omega

theorem start_one (x : Nat) :
    24*(x+1)*(6*x+5) + (52*x*x+44*x+1) = (14*x+11)^2 := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_one, Nat.mul_add, Nat.add_mul]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, Nat.reduceMul]
  simp only [← Nat.mul_assoc]
  omega

theorem terminal_difference (x : Nat) :
    (2*x+5)^2 = (x+3)*(3*x+8) + (x*x+3*x+1) := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_add, Nat.add_mul]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, Nat.reduceMul]
  simp only [← Nat.mul_assoc]
  omega

theorem start_two (x : Nat) :
    (7*x+11)^4 = 9*(x+2)*(3*x+5)^2*(11*x+19) +
      (1510*x^4+8801*x^3+18951*x^2+17783*x+6091) := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_add, Nat.add_mul]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, Nat.reduceMul]
  simp only [← Nat.mul_assoc]
  omega

theorem start_one_strict (x : Nat) :
    24*(x+1)*(6*x+5) < (14*x+11)^2 := by
  have h := start_one x
  omega

theorem start_two_strict (x : Nat) :
    9*(x+2)*(3*x+5)^2*(11*x+19) < (7*x+11)^4 := by
  have h := start_two x
  omega

theorem lowSupport_s2_strict (x : Nat) :
    (8*(x+1)*(16*x+5))*((18*x+9)*(22*x+9)) <
      (18*x+7)^2 * ((14*x+9)*(17*x+9)) := by
  have h := lowSupport_s2 x
  omega

theorem lowSupport_s3_strict (x : Nat) :
    (32*(x+2)*(x+1))*((9*x+12)*(79*x+108)) <
      (9*x+10)^2 * ((7*x+12)*(47*x+72)) := by
  have h := lowSupport_s3 x
  omega

theorem lowSupport_s5_strict (x : Nat) :
    (4*(x+5)*(8*x+27))*((3*x+12)*(6451*x^2+51814*x+103744)) <
      (9*x+32)^2 * (5*(7*x+32)*(5*x+22)*(53*x+214)) := by
  have h := lowSupport_s5 x
  omega

theorem terminal_difference_strict (x : Nat) :
    (x+3)*(3*x+8) < (2*x+5)^2 := by
  have h := terminal_difference x
  omega

theorem lowSupport_partition (t s r : Nat) (hs : 2 ≤ s) (hr : 1 ≤ r)
    (h : s+r=2*t) :
    s=2 ∨ s=3 ∨ s=5 ∨ (r=1 ∧ 7≤s) ∨
      (4≤s ∧ s%2=0 ∧ 2≤r) ∨ (7≤s ∧ s%2=1 ∧ 3≤r) := by
  omega

end QhbQubitCertify

end
