module

public import QhbQubitCertify.Basic
public import Std

@[expose] public section

namespace QhbQubitCertify
open Lean.Grind Std

section
variable {R : Type} [CommRing R]

private theorem sum_add (m : Nat) (f g : Nat → R) :
    sumBelow m (fun i => f i + g i) = sumBelow m f + sumBelow m g := by
  induction m with
  | zero => simp [sumBelow, AddCommMonoid.zero_add]
  | succ m ih => simp only [sumBelow, ih]; grind only

private theorem mul_sum (m : Nat) (a : R) (f : Nat → R) :
    a * sumBelow m f = sumBelow m (fun i => a * f i) := by
  induction m with
  | zero => simp [sumBelow, Semiring.mul_zero]
  | succ m ih => simp [sumBelow, Semiring.left_distrib, ih]

private theorem sum_swap (m n : Nat) (f : Nat → Nat → R) :
    sumBelow m (fun i => sumBelow n (f i)) =
      sumBelow n (fun j => sumBelow m (fun i => f i j)) := by
  induction m with
  | zero =>
    induction n with
    | zero => rfl
    | succ n ih => simpa [sumBelow, AddCommMonoid.zero_add, Semiring.add_zero] using ih
  | succ m ih => simp only [sumBelow, ih, sum_add]

attribute [local instance] Ring.intCast Semiring.natCast

private theorem cast_sum (m : Nat) (f : Nat → Int) :
    ((sumBelow m f : Int) : R) = sumBelow m (fun i => (f i : R)) := by
  induction m with
  | zero => simp [sumBelow, Ring.intCast_zero]
  | succ m ih => simp [sumBelow, Ring.intCast_add, ih]

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- Normalized Shor–Laflamme enumerators with the inverse MacWilliams transform.
The scalar ring can in particular be the real numbers. -/
structure WeightEnumerators (R : Type) [CommRing R] [LE R] (n K d : Nat) where
  A : Nat → R
  B : Nat → R
  atZero : A 0 = 1
  nonneg : ∀ i, i ≤ n → 0 ≤ A i
  dominates : ∀ i, i ≤ n → A i ≤ B i
  distance : ∀ i, i ≤ n → i < d → A i = B i
  macWilliams : ∀ j, j ≤ n →
    ((K * 2^n : Nat) : R) * A j =
      sumBelow (n+1) (fun i => (krawtchouk n i j : R) * B i)

omit [LawfulOrderLT R] in
private theorem sum_le (m : Nat) (f g : Nat → R) (h : ∀ i, i < m → f i ≤ g i) :
    sumBelow m f ≤ sumBelow m g := by
  induction m with
  | zero => exact Std.le_refl _
  | succ m ih => exact OrderedAdd.add_le_add (ih fun i hi => h i (by omega)) (h m (by omega))

private theorem sum_pos (n : Nat) (f : Nat → R) (h : ∀ i, i ≤ n → 0 ≤ f i)
    (h0 : 0 < f 0) : 0 < sumBelow (n+1) f := by
  induction n with
  | zero => simpa [sumBelow, AddCommMonoid.zero_add] using h0
  | succ n ih =>
    have pos := ih fun i hi => h i (by omega)
    have le := OrderedAdd.add_le_right (sumBelow (n+1) f) (h (n+1) (by omega))
    change 0 < sumBelow (n+1) f + f (n+1)
    exact Std.lt_of_lt_of_le pos (by simpa [Semiring.add_zero] using le)

def lpValue (n : Nat) (f : Nat → Int) (s : Nat) : Int :=
  sumBelow (n+1) (fun j => f j * krawtchouk n s j)

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
private theorem weighted_transform {n K d : Nat} (E : WeightEnumerators R n K d)
    (f : Nat → Int) :
    ((K * 2^n : Nat) : R) * sumBelow (n+1) (fun j => (f j : R) * E.A j) =
    sumBelow (n+1) (fun i => (lpValue n f i : R) * E.B i) := by
  rw [mul_sum]
  have inner (j : Nat) (hj : j ≤ n) :
      ((K * 2^n : Nat) : R) * ((f j : R) * E.A j) =
      sumBelow (n+1) (fun i => (f j : R) * ((krawtchouk n i j : R) * E.B i)) := by
    rw [← mul_sum, ← E.macWilliams j hj]
    grind only
  have sum_congr (m : Nat) (a b : Nat → R) (h : ∀ i, i < m → a i = b i) :
      sumBelow m a = sumBelow m b := by
    induction m with
    | zero => rfl
    | succ m ih => rw [sumBelow, sumBelow, ih fun i hi => h i (by omega), h m (by omega)]
  rw [sum_congr _ _ _ (fun j hj => inner j (by omega)), sum_swap]
  apply congrArg (sumBelow (n+1))
  funext i
  simp only [lpValue, cast_sum, Ring.intCast_mul]
  rw [CommSemiring.mul_comm _ (E.B i), mul_sum]
  congr 1
  funext j
  grind only

/-- Division-free Li–Xing bound for a supplied Krawtchouk polynomial. -/
theorem liXing_bound {n K d V : Nat} (E : WeightEnumerators R n K d)
    (f : Nat → Int) (f0 : 0 < f 0) (hf : ∀ i, i ≤ n → 0 ≤ f i)
    (inside : ∀ i, i ≤ n → i < d → (V : Int) * lpValue n f i ≤ (2^n : Int)^2 * f i)
    (outside : ∀ i, i ≤ n → d ≤ i → lpValue n f i ≤ 0) :
    K * V ≤ 2^n := by
  let D := 2^n
  let W := sumBelow (n+1) (fun j => (f j : R) * E.A j)
  have posW : 0 < W := by
    apply sum_pos
    · intro i hi
      exact OrderedRing.mul_nonneg (OrderedRing.nonneg_intCast_of_nonneg _ (hf i hi)) (E.nonneg i hi)
    · rw [E.atZero, Semiring.mul_one]
      exact OrderedRing.pos_intCast_of_pos _ f0
  have point (i : Nat) (hi : i ≤ n) :
      (V : R) * ((lpValue n f i : R) * E.B i) ≤
      ((D : R)*(D : R)) * ((f i : R) * E.A i) := by
    by_cases hd : i < d
    · rw [← E.distance i hi hd]
      have hi' := inside i hi hd
      have hint : 0 ≤ (D : Int)*(D : Int)*f i - (V : Int)*lpValue n f i := by
        simpa only [Int.sub_nonneg, D, Int.natCast_pow, Int.cast_ofNat_Int, Semiring.pow_two] using hi'
      have h' := OrderedRing.nonneg_intCast_of_nonneg (R := R) _ hint
      rw [Ring.intCast_sub, OrderedAdd.sub_nonneg_iff] at h'
      simp only [Ring.intCast_mul, Ring.intCast_natCast] at h'
      simpa only [Semiring.mul_assoc] using OrderedRing.mul_le_mul_of_nonneg_right h' (E.nonneg i hi)
    · have h' := OrderedRing.nonpos_intCast_of_nonpos (R := R) _ (outside i hi (by omega))
      have b := Std.le_trans (E.nonneg i hi) (E.dominates i hi)
      have fn' := OrderedRing.nonneg_intCast_of_nonneg (R := R) _ (hf i hi)
      exact Std.le_trans (OrderedRing.mul_nonpos_of_nonneg_of_nonpos OrderedRing.natCast_nonneg
        (OrderedRing.mul_nonpos_of_nonpos_of_nonneg h' b)) (OrderedRing.mul_nonneg
          (OrderedRing.mul_nonneg OrderedRing.natCast_nonneg OrderedRing.natCast_nonneg)
          (OrderedRing.mul_nonneg fn' (E.nonneg i hi)))
  have bound : (V : R) * (((K * D : Nat) : R) * W) ≤ ((D : R)*(D : R))*W := by
    rw [show ((K * D : Nat) : R) * W = _ from weighted_transform E f]
    unfold W
    rw [mul_sum, mul_sum]
    exact sum_le _ _ _ fun i hi => point i (by omega)
  have pd : (0:R) < (D : R) := OrderedRing.pos_natCast_of_pos _ (Nat.pow_pos (by decide))
  apply OrderedRing.le_of_natCast_le_natCast (R := R)
  apply Classical.byContradiction
  intro hn
  have gt := OrderedRing.mul_lt_mul_of_pos_right
    (OrderedRing.mul_lt_mul_of_pos_right (Std.not_le.mp hn) pd) posW
  rw [Semiring.natCast_mul] at gt bound
  have eq' : (V : R) * ((K * (D : R)) * W) = ((K : R) * (V : R) * (D : R)) * W := by grind only
  exact (Std.not_lt.mpr (eq' ▸ bound)) gt

end
end QhbQubitCertify

end
