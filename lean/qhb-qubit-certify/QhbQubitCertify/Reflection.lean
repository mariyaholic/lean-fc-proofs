module

public import Std

@[expose] public section

namespace QhbQubitCertify

def padd (add : α → α → α) : List α → List α → List α
  | [], q => q
  | p, [] => p
  | a::p, b::q => add a b :: padd add p q

def shift (z : α) : List α → List α
  | [] => []
  | p => z :: p

def pmul (z : α) (add mul : α → α → α) : List α → List α → List α
  | [], _ => []
  | a::p, q => padd add (q.map (mul a)) (shift z (pmul z add mul p q))

def peval (f : α → Nat) (x : Nat) : List α → Nat
  | [] => 0
  | a::p => f a + x * peval f x p

theorem peval_add (f : α → Nat) (add : α → α → α)
    (h : ∀ a b, f (add a b) = f a + f b) (x : Nat) (p q : List α) :
    peval f x (padd add p q) = peval f x p + peval f x q := by
  induction p generalizing q with
  | nil => simp [padd, peval]
  | cons a p ih =>
    cases q with
    | nil => simp [padd, peval]
    | cons b q => simp [padd, peval, h, ih]; grind

theorem peval_map_mul (f : α → Nat) (mul : α → α → α)
    (h : ∀ a b, f (mul a b) = f a * f b) (x : Nat) (a : α) (p : List α) :
    peval f x (p.map (mul a)) = f a * peval f x p := by
  induction p with
  | nil => simp [peval]
  | cons b p ih => simp [peval, h, ih]; grind

theorem peval_shift (f : α → Nat) (z : α) (hz : f z = 0) (x : Nat) (p : List α) :
    peval f x (shift z p) = x * peval f x p := by
  cases p <;> simp [shift, peval, hz]

theorem peval_mul (f : α → Nat) (z : α) (add mul : α → α → α)
    (hz : f z = 0) (ha : ∀ a b, f (add a b) = f a + f b)
    (hm : ∀ a b, f (mul a b) = f a * f b) (x : Nat) (p q : List α) :
    peval f x (pmul z add mul p q) = peval f x p * peval f x q := by
  induction p with
  | nil => simp [pmul, peval]
  | cons a p ih =>
    simp [pmul, peval_add f add ha, peval_map_mul f mul hm, peval_shift f z hz, ih, peval]
    grind

abbrev UPoly := List Nat
abbrev BPoly := List UPoly

def uadd : UPoly → UPoly → UPoly := padd Nat.add
def umul : UPoly → UPoly → UPoly := pmul 0 Nat.add Nat.mul
def badd : BPoly → BPoly → BPoly := padd uadd
def bmul : BPoly → BPoly → BPoly := pmul [] uadd umul

def bpow (p : BPoly) : Nat → BPoly
  | 0 => [[1]]
  | n+1 => bmul p (bpow p n)
def beval (x y : Nat) (p : BPoly) : Nat := peval (peval id y) x p

theorem beval_add (x y : Nat) (p q : BPoly) : beval x y (badd p q) = beval x y p + beval x y q := by
  exact peval_add _ _ (by intros; exact peval_add id Nat.add (by simp) y _ _) x p q

theorem beval_mul (x y : Nat) (p q : BPoly) : beval x y (bmul p q) = beval x y p * beval x y q := by
  apply @peval_mul UPoly (peval id y) [] uadd umul
  · rfl
  · intro a b
    exact peval_add id Nat.add (by simp) y a b
  · intro a b
    exact peval_mul id 0 Nat.add Nat.mul rfl (by simp) (by simp) y a b

theorem beval_pow (x y : Nat) (p : BPoly) (n : Nat) : beval x y (bpow p n) = beval x y p ^ n := by
  induction n with
  | zero => simp [bpow, beval, peval]
  | succ n ih => simp [bpow, beval_mul, ih, Nat.pow_succ, Nat.mul_comm]

end QhbQubitCertify

end
