module

public import CwNonexistCertify.Basic

@[expose] public section

namespace CwNonexistCertify

/-- Integer coefficients indexed by the powers of a generator of the cyclic group. -/
@[ext] structure Cyclic (n : Nat) where
  coeff : Fin n → Int

namespace Cyclic

variable {n : Nat} [NeZero n]

def single (j : Fin n) (v : Int) : Cyclic n := ⟨fun t => if t = j then v else 0⟩

instance : Add (Cyclic n) := ⟨fun a b => ⟨fun i => a.coeff i + b.coeff i⟩⟩
instance : Neg (Cyclic n) := ⟨fun a => ⟨fun i => -a.coeff i⟩⟩
instance : Sub (Cyclic n) := ⟨fun a b => ⟨fun i => a.coeff i - b.coeff i⟩⟩
instance : Mul (Cyclic n) := ⟨fun a b => ⟨conv a.coeff b.coeff⟩⟩
instance : NatCast (Cyclic n) := ⟨fun v => single 0 v⟩
instance : IntCast (Cyclic n) := ⟨single 0⟩
instance (v : Nat) : OfNat (Cyclic n) v := ⟨single 0 v⟩

def power (a : Cyclic n) : Nat → Cyclic n
  | 0 => 1
  | m+1 => power a m * a

instance : HPow (Cyclic n) Nat (Cyclic n) := ⟨power⟩
instance : SMul Nat (Cyclic n) := ⟨fun v a => ⟨fun i => v * a.coeff i⟩⟩
instance : SMul Int (Cyclic n) := ⟨fun v a => ⟨fun i => v * a.coeff i⟩⟩

omit [NeZero n] in
@[simp] theorem single_coeff (j i : Fin n) (v : Int) :
    (single j v).coeff i = if i = j then v else 0 := rfl
omit [NeZero n] in
@[simp] theorem add_coeff (a b : Cyclic n) (i : Fin n) :
    (a+b).coeff i = a.coeff i + b.coeff i := rfl
omit [NeZero n] in
@[simp] theorem sub_coeff (a b : Cyclic n) (i : Fin n) :
    (a-b).coeff i = a.coeff i - b.coeff i := rfl
omit [NeZero n] in
@[simp] theorem neg_coeff (a : Cyclic n) (i : Fin n) : (-a).coeff i = -a.coeff i := rfl
@[simp] theorem zero_coeff (i : Fin n) : (0 : Cyclic n).coeff i = 0 := by
  change (if i = 0 then (0:Int) else 0) = 0
  simp

omit [NeZero n] in
theorem mul_coeff (a b : Cyclic n) (i : Fin n) :
    (a*b).coeff i = (total fun j => a.coeff j * b.coeff (i-j)) := rfl

omit [NeZero n] in
theorem single_mul_coeff (j : Fin n) (v : Int) (a : Cyclic n) (i : Fin n) :
    (single j v * a).coeff i = v * a.coeff (i-j) := by
  rw [mul_coeff, ← total_single j (v * a.coeff (i-j))]
  apply congrArg total
  funext t
  by_cases h : t = j <;> simp [h]

theorem scalar_mul_coeff (v : Nat) (a : Cyclic n) (i : Fin n) :
    ((v : Cyclic n) * a).coeff i = (v:Int) * a.coeff i := by
  change (single 0 _ * a).coeff i = _
  rw [single_mul_coeff, show i - 0 = i by grind]

theorem mul_comm (a b : Cyclic n) : a*b = b*a := by
  ext t
  rw [mul_coeff, mul_coeff, ← total_reindex (t - ·) (t - ·) (by intro; grind)
    (by intro; grind) (fun i => b.coeff i * a.coeff (t-i))]
  apply congrArg total
  funext i
  rw [show t - (t-i) = i by grind, Int.mul_comm]

theorem mul_assoc (a b c : Cyclic n) : (a*b)*c = a*(b*c) := by
  ext t
  simp only [mul_coeff]
  have expand (u : Fin n) : (total fun i => a.coeff i * b.coeff (u-i)) * c.coeff (t-u) =
      (total fun i => a.coeff i * b.coeff (u-i) * c.coeff (t-u)) := by
    simpa only [Int.mul_comm] using (total_scale (c.coeff (t-u))
      (fun i => a.coeff i * b.coeff (u-i))).symm
  simp only [expand]
  rw [total_swap]
  apply congrArg total
  funext i
  rw [← total_scale, ← total_reindex (· + i) (· - i) (by intro; grind) (by intro; grind)
    (fun u => a.coeff i * b.coeff (u-i) * c.coeff (t-u))]
  apply congrArg total
  funext j
  rw [show j+i-i = j by grind, show t-(j+i) = t-i-j by grind, Int.mul_assoc]

instance : Lean.Grind.CommRing (Cyclic n) where
  add_zero := by intros; ext; simp
  add_comm := by intros; ext; simp [Int.add_comm]
  add_assoc := by intros; ext; simp [Int.add_assoc]
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  mul_one := by
    intro a; rw [mul_comm]; ext i
    change (single 0 1 * a).coeff i = _
    rw [single_mul_coeff, Int.one_mul, show i-0 = i by grind]
  one_mul := by
    intro a; ext i
    change (single 0 1 * a).coeff i = _
    rw [single_mul_coeff, Int.one_mul, show i-0 = i by grind]
  right_distrib := by intros; ext; simp [mul_coeff, Int.add_mul, total_add]
  mul_zero := by intros; ext; simp [mul_coeff, total_zero]
  left_distrib := by intros; ext; simp [mul_coeff, Int.mul_add, total_add]
  zero_mul := by intros; ext; simp [mul_coeff, total_zero]
  pow_zero := by intros; rfl
  pow_succ := by intros; rfl
  ofNat_succ := by
    intro m; ext i
    change (if i = 0 then ((m+1:Nat):Int) else 0) =
      (if i = 0 then (m:Int) else 0) + (if i = 0 then 1 else 0)
    split <;> simp
  nsmul_eq_natCast_mul := by intro m a; ext i; exact (scalar_mul_coeff m a i).symm
  neg_add_cancel := by intros; ext; simp; omega
  sub_eq_add_neg := by intros; ext; simp [Int.sub_eq_add_neg]
  neg_zsmul := by intro m a; ext i; exact Int.neg_mul _ _
  intCast_neg := by
    intro m; ext i
    change (if i = 0 then -m else 0) = -(if i = 0 then m else 0)
    split <;> simp

end Cyclic
end CwNonexistCertify
