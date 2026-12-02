module

public import Std

@[expose] public section

namespace MubPhaseCertify

/-- The ring of integer polynomials in i and ω, where i² = -1 and ω² + ω + 1 = 0.
The fields are the coefficients of 1, i, ω, and iω, respectively. -/
structure Cyc where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

namespace Cyc

def ofInt (n : Int) : Cyc := ⟨n, 0, 0, 0⟩

instance cycZero : OfNat Cyc 0 := ⟨ofInt 0⟩
instance cycOne : OfNat Cyc 1 := ⟨ofInt 1⟩
instance cycAdd : Add Cyc := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance cycNeg : Neg Cyc := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
instance cycSub : Sub Cyc := ⟨fun x y => x + -y⟩
instance cycMul : Mul Cyc := ⟨fun x y =>
  ⟨x.a*y.a - x.b*y.b - x.c*y.c + x.d*y.d,
   x.a*y.b + x.b*y.a - x.c*y.d - x.d*y.c,
   x.a*y.c - x.b*y.d + x.c*y.a - x.d*y.b - x.c*y.c + x.d*y.d,
   x.a*y.d + x.b*y.c + x.c*y.b + x.d*y.a - x.c*y.d - x.d*y.c⟩⟩

/-- Complex conjugation sends i to -i and ω to -1-ω. -/
def conj (x : Cyc) : Cyc := ⟨x.a - x.c, -x.b + x.d, -x.c, x.d⟩

/-- The squared complex magnitude, represented exactly in the same ring. -/
def normSq (x : Cyc) : Cyc := conj x * x

def I : Cyc := ⟨0, 1, 0, 0⟩
def omega : Cyc := ⟨0, 0, 1, 0⟩

theorem i_sq : I * I = -1 := by decide
theorem omega_sq : omega * omega + omega + 1 = 0 := by decide

theorem ext (x y : Cyc) (ha : x.a = y.a) (hb : x.b = y.b)
    (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp_all

theorem conj_conj (x : Cyc) : conj (conj x) = x := by
  apply ext <;> simp [conj] <;> omega

theorem conj_add (x y : Cyc) : conj (x + y) = conj x + conj y := by
  apply ext
  · change (x.a + y.a) - (x.c + y.c) = (x.a - x.c) + (y.a - y.c); omega
  · change -(x.b + y.b) + (x.d + y.d) = (-x.b + x.d) + (-y.b + y.d); omega
  · change -(x.c + y.c) = -x.c + -y.c; omega
  · change x.d + y.d = x.d + y.d; rfl

theorem add_comm (x y : Cyc) : x + y = y + x := by
  apply ext
  · change x.a + y.a = y.a + x.a; omega
  · change x.b + y.b = y.b + x.b; omega
  · change x.c + y.c = y.c + x.c; omega
  · change x.d + y.d = y.d + x.d; omega

theorem add_assoc (x y z : Cyc) : (x + y) + z = x + (y + z) := by
  apply ext
  · change (x.a + y.a) + z.a = x.a + (y.a + z.a); omega
  · change (x.b + y.b) + z.b = x.b + (y.b + z.b); omega
  · change (x.c + y.c) + z.c = x.c + (y.c + z.c); omega
  · change (x.d + y.d) + z.d = x.d + (y.d + z.d); omega

theorem zero_add (x : Cyc) : 0 + x = x := by
  apply ext
  · change 0 + x.a = x.a; omega
  · change 0 + x.b = x.b; omega
  · change 0 + x.c = x.c; omega
  · change 0 + x.d = x.d; omega

theorem add_zero (x : Cyc) : x + 0 = x := by
  rw [add_comm, zero_add]

@[simp] theorem add_a (x y : Cyc) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : Cyc) : (x + y).b = x.b + y.b := rfl
@[simp] theorem add_c (x y : Cyc) : (x + y).c = x.c + y.c := rfl
@[simp] theorem add_d (x y : Cyc) : (x + y).d = x.d + y.d := rfl
@[simp] theorem mul_a (x y : Cyc) : (x * y).a = x.a*y.a-x.b*y.b-x.c*y.c+x.d*y.d := rfl
@[simp] theorem mul_b (x y : Cyc) : (x * y).b = x.a*y.b+x.b*y.a-x.c*y.d-x.d*y.c := rfl
@[simp] theorem mul_c (x y : Cyc) : (x * y).c = x.a*y.c-x.b*y.d+x.c*y.a-x.d*y.b-x.c*y.c+x.d*y.d := rfl
@[simp] theorem mul_d (x y : Cyc) : (x * y).d = x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a-x.c*y.d-x.d*y.c := rfl

theorem mul_comm (x y : Cyc) : x * y = y * x := by
  apply ext <;> simp only [mul_a, mul_b, mul_c, mul_d, Int.mul_comm]
  all_goals omega

theorem mul_add (x y z : Cyc) : x * (y + z) = x * y + x * z := by
  apply ext <;> simp only [mul_a, mul_b, mul_c, mul_d, add_a, add_b, add_c, add_d,
    Int.mul_add]
  all_goals omega

theorem add_mul (x y z : Cyc) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem conj_mul (x y : Cyc) : conj (x * y) = conj x * conj y := by
  apply ext <;> simp only [conj, mul_a, mul_b, mul_c, mul_d, Int.mul_add, Int.mul_sub,
    Int.add_mul, Int.sub_mul, Int.neg_mul, Int.mul_neg]
  all_goals omega

theorem mul_assoc (x y z : Cyc) : (x * y) * z = x * (y * z) := by
  apply ext <;> simp only [mul_a, mul_b, mul_c, mul_d, Int.mul_add, Int.mul_sub,
    Int.add_mul, Int.sub_mul, Int.mul_assoc]
  all_goals omega

theorem mul_one (x : Cyc) : x * 1 = x := by
  apply ext
  · change x.a * 1 - x.b * 0 - x.c * 0 + x.d * 0 = x.a; simp
  · change x.a * 0 + x.b * 1 - x.c * 0 - x.d * 0 = x.b; simp
  · change x.a * 0 - x.b * 0 + x.c * 1 - x.d * 0 - x.c * 0 + x.d * 0 = x.c; simp
  · change x.a * 0 + x.b * 0 + x.c * 0 + x.d * 1 - x.c * 0 - x.d * 0 = x.d; simp

theorem one_mul (x : Cyc) : 1 * x = x := by
  rw [mul_comm, mul_one]

theorem mul_zero (x : Cyc) : x * 0 = 0 := by
  apply ext
  · change x.a * 0 - x.b * 0 - x.c * 0 + x.d * 0 = 0; simp
  · change x.a * 0 + x.b * 0 - x.c * 0 - x.d * 0 = 0; simp
  · change x.a * 0 - x.b * 0 + x.c * 0 - x.d * 0 - x.c * 0 + x.d * 0 = 0; simp
  · change x.a * 0 + x.b * 0 + x.c * 0 + x.d * 0 - x.c * 0 - x.d * 0 = 0; simp

theorem zero_mul (x : Cyc) : 0 * x = 0 := by
  rw [mul_comm, mul_zero]

theorem conj_zero : conj 0 = 0 := by decide

theorem conj_one : conj 1 = 1 := by decide

theorem normSq_mul (x y : Cyc) : normSq (x * y) = normSq x * normSq y := by
  unfold normSq
  rw [conj_mul, mul_assoc, ← mul_assoc (conj y) x y, mul_comm (conj y) x,
    mul_assoc x (conj y) y, ← mul_assoc]

theorem normSq_conj (x : Cyc) : normSq (conj x) = normSq x := by
  unfold normSq
  rw [conj_conj, mul_comm]

theorem mul_mul_mul_comm (x y z w : Cyc) : (x * y) * (z * w) = (x * z) * (y * w) := by
  rw [mul_assoc, ← mul_assoc y z w, mul_comm y z, mul_assoc z y w, ← mul_assoc]

theorem ofInt_mul (a b : Int) : ofInt a * ofInt b = ofInt (a * b) := by
  apply ext <;> simp [ofInt, mul_a, mul_b, mul_c, mul_d]

theorem ofInt_one : ofInt 1 = 1 := rfl

theorem conj_ofInt (n : Int) : conj (ofInt n) = ofInt n := by
  apply ext <;> simp [conj, ofInt]

end Cyc
end MubPhaseCertify
