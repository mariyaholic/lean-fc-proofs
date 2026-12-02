module

public import Std

@[expose] public section

namespace AmeMdsCertify

/-- Coordinates in the basis 1, t with t² = d. -/
abbrev Elt (p : Nat) := Fin p × Fin p

def add {p : Nat} (x y : Elt p) : Elt p := (x.1 + y.1, x.2 + y.2)
def neg {p : Nat} (x : Elt p) : Elt p := (-x.1, -x.2)
def sub {p : Nat} (x y : Elt p) : Elt p := (x.1 - y.1, x.2 - y.2)
def mul {p : Nat} (d : Fin p) (x y : Elt p) : Elt p :=
  (x.1 * y.1 + d * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def conj {p : Nat} (x : Elt p) : Elt p := (x.1, -x.2)
def one (p : Nat) [NeZero p] : Elt p := (1, 0)
def zero (p : Nat) [NeZero p] : Elt p := (0, 0)
def pow {p : Nat} [NeZero p] (d : Fin p) (x : Elt p) : Nat → Elt p
  | 0 => one p
  | n + 1 => mul d (pow d x n) x

/-- For t = 2α + 1, the printed element a + bα is
    (a − b/2) + (b/2)t.  The argument inv2 is the inverse of 2. -/
def ofPrinted (p : Nat) [NeZero p] (inv2 a b : Fin p) : Elt p :=
  (a - inv2 * b, inv2 * b)

/-- Inversion through the quadratic norm. -/
def scalarPow {p : Nat} [NeZero p] (x : Fin p) : Nat → Fin p
  | 0 => 1
  | n + 1 => scalarPow x n * x

def inv {p : Nat} [NeZero p] (d : Fin p) (x : Elt p) : Elt p :=
  let s := scalarPow (x.1 * x.1 - d * x.2 * x.2) (p - 2)
  (x.1 * s, -x.2 * s)

/-- The explicit involution agrees with the p-power map in each field. -/
theorem frobenius5 : ∀ a b : Fin 5, pow 3 (a,b) 5 = conj (a,b) := by decide +kernel

theorem frobenius11 : ∀ a b : Fin 11, pow 10 (a,b) 11 = conj (a,b) := by decide +kernel

theorem frobenius13 : ∀ a b : Fin 13, pow 6 (a,b) 13 = conj (a,b) := by decide +kernel

/-- Every nonzero element has the displayed inverse. -/
theorem inverse5 : ∀ a b : Fin 5, (a,b) ≠ zero 5 →
    mul 3 (a,b) (inv 3 (a,b)) = one 5 := by decide +kernel

theorem inverse11 : ∀ a b : Fin 11, (a,b) ≠ zero 11 →
    mul 10 (a,b) (inv 10 (a,b)) = one 11 := by decide +kernel

theorem inverse13 : ∀ a b : Fin 13, (a,b) ≠ zero 13 →
    mul 6 (a,b) (inv 6 (a,b)) = one 13 := by decide +kernel

end AmeMdsCertify
namespace AmeMdsCertify

theorem fin_add_comm {p : Nat} (a b : Fin p) : a+b=b+a := by
  apply Fin.ext
  simp only [Fin.add_def, Fin.val_mk, Nat.add_comm]

theorem fin_add_assoc {p : Nat} (a b c : Fin p) : (a+b)+c=a+(b+c) := by
  apply Fin.ext
  simp only [Fin.add_def, Fin.val_mk, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem fin_add_mul {p : Nat} (a b c : Fin p) : (a+b)*c=a*c+b*c := by
  apply Fin.ext
  simp only [Fin.add_def, Fin.mul_def, Fin.val_mk, Nat.mod_mul_mod, Nat.mod_add_mod,
    Nat.add_mod_mod, Nat.add_mul]

theorem fin_mul_add {p : Nat} (a b c : Fin p) : a*(b+c)=a*b+a*c := by
  rw [Fin.mul_comm, fin_add_mul, Fin.mul_comm b a, Fin.mul_comm c a]

theorem add_assoc {p : Nat} (x y z : Elt p) : add (add x y) z = add x (add y z) := by
  simp only [add, fin_add_assoc]

theorem add_comm {p : Nat} (x y : Elt p) : add x y = add y x := by
  simp only [add, fin_add_comm]

theorem fin_add_left_comm {p : Nat} (a b c : Fin p) : a + (b + c) = b + (a + c) := by
  rw [← fin_add_assoc, fin_add_comm a b, fin_add_assoc]

theorem fin_mul_left_comm {p : Nat} (a b c : Fin p) : a * (b * c) = b * (a * c) := by
  rw [← Fin.mul_assoc, Fin.mul_comm a b, Fin.mul_assoc]

theorem mul_add {p : Nat} (d : Fin p) (x y z : Elt p) :
    mul d x (add y z) = add (mul d x y) (mul d x z) := by
  simp only [mul, add, fin_mul_add, fin_add_assoc, fin_add_left_comm, Fin.mul_assoc]

theorem mul_comm {p : Nat} (d : Fin p) (x y : Elt p) : mul d x y = mul d y x := by
  simp only [mul, fin_add_comm, Fin.mul_comm, fin_mul_left_comm]

theorem mul_assoc {p : Nat} (d : Fin p) (x y z : Elt p) :
    mul d (mul d x y) z = mul d x (mul d y z) := by
  simp only [mul, fin_mul_add, fin_add_assoc,
    fin_add_comm, fin_add_left_comm, Fin.mul_comm, fin_mul_left_comm]

end AmeMdsCertify

namespace AmeMdsCertify

theorem add_zero {p : Nat} [NeZero p] (x : Elt p) : add x (zero p) = x := by
  cases x with
  | mk a b => simp [add, zero, Fin.add_zero]

theorem mul_one {p : Nat} [NeZero p] (d : Fin p) (x : Elt p) : mul d x (one p) = x := by
  cases x with
  | mk a b => simp [mul, one, Fin.mul_zero, Fin.mul_one, Fin.add_zero, Fin.zero_add]

theorem conj_zero {p : Nat} [NeZero p] : conj (zero p) = zero p := by
  simp [conj, zero, Fin.neg_def]

theorem conj_one {p : Nat} [NeZero p] : conj (one p) = one p := by
  simp [conj, one, Fin.neg_def]

theorem printed_root5 : add (add (mul 3 (ofPrinted 5 3 0 1) (ofPrinted 5 3 0 1)) (ofPrinted 5 3 0 1)) (ofPrinted 5 3 2 0) = zero 5 := by decide +kernel

theorem printed_root13 : add (add (mul 6 (ofPrinted 13 7 0 1) (ofPrinted 13 7 0 1)) (ofPrinted 13 7 0 1)) (ofPrinted 13 7 2 0) = zero 13 := by decide +kernel

theorem printed_conj5 : ∀ a b : Fin 5, conj (ofPrinted 5 3 a b) = ofPrinted 5 3 (a-b) (-b) := by decide +kernel

theorem printed_conj13 : ∀ a b : Fin 13, conj (ofPrinted 13 7 a b) = ofPrinted 13 7 (a-b) (-b) := by decide +kernel

theorem nonsquare5 : ∀ x : Fin 5, x*x ≠ 3 := by decide +kernel

theorem nonsquare11 : ∀ x : Fin 11, x*x ≠ 10 := by decide +kernel

theorem nonsquare13 : ∀ x : Fin 13, x*x ≠ 6 := by decide +kernel
end AmeMdsCertify

namespace AmeMdsCertify
instance {p : Nat} : Add (Elt p) := ⟨add⟩
instance {p : Nat} : Neg (Elt p) := ⟨neg⟩
instance {p : Nat} [NeZero p] : Zero (Elt p) := ⟨zero p⟩
instance {p : Nat} [NeZero p] : One (Elt p) := ⟨one p⟩
instance {p : Nat} : Std.Associative (fun x y : Elt p => x + y) := ⟨add_assoc⟩
instance {p : Nat} [NeZero p] : Std.RightIdentity (fun x y : Elt p => x + y) (0 : Elt p) := ⟨⟩
instance {p : Nat} [NeZero p] : Std.LeftIdentity (fun x y : Elt p => x + y) (0 : Elt p) := ⟨⟩
instance {p : Nat} [NeZero p] : Std.LawfulRightIdentity (fun x y : Elt p => x + y) (0 : Elt p) := ⟨add_zero⟩
instance {p : Nat} [NeZero p] : Std.LawfulLeftIdentity (fun x y : Elt p => x + y) (0 : Elt p) :=
  ⟨fun x => by change add (zero p) x = x; rw [add_comm]; exact add_zero x⟩
end AmeMdsCertify

namespace AmeMdsCertify

theorem fin_add_neg {p : Nat} [NeZero p] (a : Fin p) : a + -a = 0 := by
  apply Fin.ext
  simp only [Fin.add_def, Fin.neg_def, Fin.val_mk, Fin.val_zero, Nat.add_mod_mod]
  have h := a.isLt
  have heq : p - a.val + a.val = p := Nat.sub_add_cancel (Nat.le_of_lt h)
  rw [Nat.add_comm, heq, Nat.mod_self]

theorem add_neg {p : Nat} [NeZero p] (x : Elt p) : add x (neg x) = zero p := by
  simp only [add, neg, zero, fin_add_neg]

theorem add_mul {p : Nat} (d : Fin p) (x y z : Elt p) :
    mul d (add x y) z = add (mul d x z) (mul d y z) := by
  rw [mul_comm, mul_add, mul_comm d z x, mul_comm d z y]

end AmeMdsCertify

namespace AmeMdsCertify
instance {p : Nat} [NeZero p] : Std.Identity (fun x y : Elt p => x + y) (0 : Elt p) := ⟨⟩
instance {p : Nat} [NeZero p] : Std.LawfulIdentity (fun x y : Elt p => x + y) (0 : Elt p) := ⟨⟩
end AmeMdsCertify
