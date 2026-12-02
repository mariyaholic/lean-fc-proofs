module

public import Std

@[expose] public section

namespace SidonC1a

def sumUp (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumUp f n + f n

def convolution (f : Nat → Nat) (m : Nat) : Nat :=
  sumUp (fun i => f i * f (m - i)) (m + 1)

def packed (base n : Nat) (f : Nat → Nat) : Nat :=
  sumUp (fun i => f i * base ^ i) n

theorem sumUp_congr {f g : Nat → Nat} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : sumUp f n = sumUp g n := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih =>
    simp only [sumUp]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumUp_add (f g : Nat → Nat) (n : Nat) :
    sumUp (fun i => f i + g i) n = sumUp f n + sumUp g n := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih => simp only [sumUp, ih]; omega

theorem sumUp_mul_left (a : Nat) (f : Nat → Nat) (n : Nat) :
    sumUp (fun i => a * f i) n = a * sumUp f n := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih => simp only [sumUp, ih, Nat.mul_add]

theorem sumUp_mul_right (a : Nat) (f : Nat → Nat) (n : Nat) :
    sumUp (fun i => f i * a) n = sumUp f n * a := by
  simpa only [Nat.mul_comm] using sumUp_mul_left a f n

theorem packed_square_expansion (base n : Nat) (f : Nat → Nat) :
    packed base n f * packed base n f =
      sumUp (fun i => sumUp (fun j => f i * f j * base ^ (i+j)) n) n := by
  unfold packed
  rw [← sumUp_mul_right]
  apply sumUp_congr
  intro i hi
  rw [← sumUp_mul_left]
  apply sumUp_congr
  intro j hj
  rw [Nat.pow_add]
  simp only [Nat.mul_assoc, Nat.mul_left_comm]


theorem sumUp_le (f g : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → f i ≤ g i) : sumUp f n ≤ sumUp g n := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih =>
    simp only [sumUp]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem sumUp_const (a n : Nat) : sumUp (fun _ => a) n = n * a := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih => simp [sumUp, ih, Nat.succ_mul]

theorem convolution_le (f : Nat → Nat) (m bound : Nat)
    (h : ∀ i, f i ≤ bound) : convolution f m ≤ (m + 1) * (bound * bound) := by
  unfold convolution
  rw [← sumUp_const (bound * bound) (m + 1)]
  apply sumUp_le
  intro i _
  exact Nat.mul_le_mul (h i) (h (m - i))

theorem sumUp_zero (f : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → f i = 0) : sumUp f n = 0 := by
  rw [sumUp_congr (g := fun _ => 0) h, sumUp_const]
  simp

theorem convolution_outside (f : Nat → Nat) (n m : Nat)
    (support : ∀ i, n ≤ i → f i = 0) (hm : 2 * n ≤ m) :
    convolution f m = 0 := by
  unfold convolution
  apply sumUp_zero
  intro i hi
  by_cases h : n ≤ i
  · simp [support i h]
  · have h' : n ≤ m - i := by omega
    simp [support (m - i) h']

end SidonC1a
