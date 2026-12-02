module

public import SidonC1a.PackedSquare

@[expose] public section

namespace SidonC1a

def pairCoefficient (f : Nat → Nat) (n m : Nat) : Nat :=
  sumUp (fun i => sumUp (fun j => if i + j = m then f i * f j else 0) n) n

theorem sumUp_delta (f : Nat → Nat) (k n : Nat) :
    sumUp (fun i => if i = k then f i else 0) n =
      if k < n then f k else 0 := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih =>
    simp only [sumUp, ih]
    by_cases h : k < n
    · have hne : n ≠ k := by omega
      simp [h, hne, show k < n + 1 by omega]
    · by_cases he : n = k
      · subst k
        simp [h]
      · have h' : ¬ k < n + 1 := by omega
        simp [h, he, h']

theorem sumUp_truncate (f : Nat → Nat) {n m : Nat} (h : m ≤ n)
    (hz : ∀ i, m ≤ i → f i = 0) : sumUp f n = sumUp f m := by
  induction n with
  | zero =>
    have he : m = 0 := by omega
    subst m
    rfl
  | succ n ih =>
    by_cases he : m = n + 1
    · subst m; rfl
    · have hm : m ≤ n := by omega
      simp only [sumUp, ih hm, hz n (by omega), Nat.add_zero]

theorem pairCoefficient_eq_convolution (f : Nat → Nat) (n m : Nat)
    (support : ∀ i, n ≤ i → f i = 0) :
    pairCoefficient f n m = convolution f m := by
  unfold pairCoefficient convolution
  have inner (i : Nat) :
      sumUp (fun j => if i + j = m then f i * f j else 0) n =
      if i ≤ m ∧ m - i < n then f i * f (m - i) else 0 := by
    by_cases h : i ≤ m
    · have heq : ∀ j, i + j = m ↔ j = m - i := by intro j; omega
      simp only [heq]
      rw [sumUp_delta]
      simp [h]
    · have hz : ∀ j, i + j ≠ m := by intro j; omega
      simp [hz, h, sumUp_const]
  rw [sumUp_congr (fun i _ => inner i)]
  have outer : ∀ i, (if i ≤ m ∧ m - i < n then f i * f (m - i) else 0) =
      (if i ≤ m then f i * f (m - i) else 0) := by
    intro i
    by_cases h : i ≤ m
    · by_cases hs : m - i < n
      · simp [h, hs]
      · simp [h, hs, support (m - i) (by omega)]
    · simp [h]
  rw [sumUp_congr (fun i _ => outer i)]
  by_cases h : n ≤ m + 1
  · rw [← sumUp_truncate (fun i => if i ≤ m then f i * f (m-i) else 0) h]
    · apply sumUp_congr
      intro i hi
      simp [show i ≤ m by omega]
    · intro i hi
      simp [support i hi]
  · have h' : m + 1 ≤ n := by omega
    rw [sumUp_truncate (fun i => if i ≤ m then f i * f (m-i) else 0) h']
    · apply sumUp_congr
      intro i hi
      simp [show i ≤ m by omega]
    · intro i hi
      simp [show ¬ i ≤ m by omega]

end SidonC1a

namespace SidonC1a

theorem sumUp_swap (f : Nat → Nat → Nat) (n m : Nat) :
    sumUp (fun i => sumUp (fun j => f i j) m) n =
      sumUp (fun j => sumUp (fun i => f i j) n) m := by
  induction n with
  | zero => simp [sumUp, sumUp_const]
  | succ n ih =>
    simp only [sumUp, ih]
    rw [sumUp_add]

theorem pair_polynomial (f : Nat → Nat) (base n : Nat) :
    sumUp (fun m => pairCoefficient f n m * base ^ m) (2 * n) =
      sumUp (fun i => sumUp (fun j => f i * f j * base ^ (i+j)) n) n := by
  have dist (m : Nat) :
      pairCoefficient f n m * base ^ m =
        sumUp (fun i => sumUp (fun j =>
          if i + j = m then f i * f j * base ^ m else 0) n) n := by
    unfold pairCoefficient
    rw [← sumUp_mul_right]
    apply sumUp_congr
    intro i hi
    rw [← sumUp_mul_right]
    apply sumUp_congr
    intro j hj
    split <;> simp_all
  rw [sumUp_congr (fun m _ => dist m), sumUp_swap]
  apply sumUp_congr
  intro i hi
  rw [sumUp_swap]
  apply sumUp_congr
  intro j hj
  rw [sumUp_congr (g := fun m => if m = i + j then f i * f j * base ^ m else 0)
    (by intro m hm; simp [eq_comm])]
  rw [sumUp_delta]
  simp [show i + j < 2 * n by omega]

end SidonC1a
