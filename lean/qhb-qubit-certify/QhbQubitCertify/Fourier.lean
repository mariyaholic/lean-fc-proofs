module

public import QhbQubitCertify.Basic
public import Std

@[expose] public section

namespace QhbQubitCertify
namespace Fourier

inductive Symbol where
  | zero | a | b | c
  deriving DecidableEq

open Symbol

/-- Addition of Pauli labels modulo phase. -/
def plus : Symbol → Symbol → Symbol
  | zero, j => j
  | i, zero => i
  | a, a | b, b | c, c => zero
  | a, b | b, a => c
  | a, c | c, a => b
  | b, c | c, b => a

def Word : Nat → Type
  | 0 => Unit
  | n+1 => Word n × Symbol

def weight : {n : Nat} → Word n → Nat
  | 0, _ => 0
  | _+1, (w, j) => weight w + (if j = zero then 0 else 1)

def indicator (n t : Nat) (w : Word n) : Int := if weight w ≤ t then 1 else 0

/-- Four entries of the trace-symplectic character transform. -/
def characterSum (f : Symbol → Int) : Symbol → Int
  | zero => f zero + f a + f b + f c
  | a => f zero + f a - f b - f c
  | b => f zero - f a + f b - f c
  | c => f zero - f a - f b + f c

def transform : {n : Nat} → (Word n → Int) → Word n → Int
  | 0, f, w => f w
  | n+1, f, (w,j) => characterSum (fun k => transform (n := n) (fun u => f (u,k)) w) j

/-- Sum of f(u)g(u+z) over words u, split by their last coordinate. -/
def correlation : {n : Nat} → (Word n → Int) → (Word n → Int) → Word n → Int
  | 0, f, g, w => f w * g w
  | n+1, f, g, (w,j) =>
    characterSum (fun k => correlation (n := n) (fun u => f (u,k))
      (fun u => g (u,plus k j)) w) zero

theorem transform_add {n : Nat} (f g : Word n → Int) (z : Word n) :
    transform (fun w => f w + g w) z = transform f z + transform g z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨w,j⟩ := z
    simp only [transform, ih]
    cases j <;> simp [characterSum] <;> omega

private theorem transform_sub {n : Nat} (f g : Word n → Int) (z : Word n) :
    transform (fun w => f w - g w) z = transform f z - transform g z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨w,j⟩ := z
    simp only [transform, ih]
    cases j <;> simp [characterSum] <;> omega

private theorem character_inversion (f : Symbol → Int) (j : Symbol) :
    characterSum (characterSum f) j = 4 * f j := by
  cases j <;> simp [characterSum] <;> omega

theorem inversion {n : Nat} (f : Word n → Int) (z : Word n) :
    transform (transform f) z = (4 : Int)^n * f z := by
  induction n with
  | zero => simp [transform]
  | succ n ih =>
    obtain ⟨w,j⟩ := z
    let values (k : Symbol) := f (w,k)
    have atSymbol (k : Symbol) :
        transform (n := n) (fun u => transform (n := n+1) f (u,k)) w =
          (4 : Int)^n * characterSum values k := by
      cases k <;> simp only [transform, characterSum, transform_add, transform_sub, ih, values] <;> grind only
    change characterSum _ j = _
    rw [show (fun k => _) = _ from funext atSymbol]
    have h : characterSum (fun k => (4 : Int)^n * characterSum values k) j =
        (4 : Int)^n * characterSum (characterSum values) j := by
      cases j <;> simp [characterSum] <;> grind only
    rw [h, character_inversion, Int.pow_succ]
    dsimp [values]
    grind only

private theorem character_convolution (f g : Symbol → Int) (j : Symbol) :
    characterSum (fun i => characterSum (fun k => f k * g (plus k i)) zero) j =
      characterSum f j * characterSum g j := by
  cases j <;> simp [characterSum, plus] <;> grind only

theorem transform_correlation {n : Nat} (f g : Word n → Int) (z : Word n) :
    transform (correlation f g) z = transform f z * transform g z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨w,j⟩ := z
    change characterSum _ j = _
    have atSymbol (i : Symbol) :
        transform (n := n) (fun u => correlation (n := n+1) f g (u,i)) w =
          characterSum (fun k => transform (n := n) (fun u => f (u,k)) w *
            transform (n := n) (fun u => g (u,plus k i)) w) zero := by
      simp only [correlation, characterSum, transform_add, ih]
    rw [show (fun k => _) = _ from funext atSymbol]
    exact character_convolution (fun k => transform (n := n) (fun u => f (u,k)) w)
      (fun k => transform (n := n) (fun u => g (u,k)) w) j

/-- Unnormalized Fourier–intersection identity in the word basis (S4). -/
theorem ball_intersection_transform (n t : Nat) (z : Word n) :
    transform (fun u => transform (indicator n t) u ^ 2) z =
      (4 : Int)^n * correlation (indicator n t) (indicator n t) z := by
  have h (u : Word n) := transform_correlation (indicator n t) (indicator n t) u
  rw [← inversion]
  apply congrArg (fun f => transform f z)
  funext u
  simp [h, Int.pow_succ]

end Fourier
end QhbQubitCertify

end
