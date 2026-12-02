module

public import QhbQubitCertify.Radial
public import QhbQubitCertify.BallIntersection

@[expose] public section

namespace QhbQubitCertify
namespace Fourier

private theorem sum_eq (n : Nat) (f g : Nat → Int)
    (h : ∀ i, i < n → f i = g i) : sumBelow n f = sumBelow n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumBelow, sumBelow, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem mul_sum_int (n : Nat) (a : Int) (f : Nat → Int) :
    sumBelow n (fun i => a * f i) = a * sumBelow n f := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih => simp [sumBelow, ih, Int.mul_add]

private theorem add_sum_int (n : Nat) (f g : Nat → Int) :
    sumBelow n (fun i => f i + g i) = sumBelow n f + sumBelow n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumBelow, ih]; omega

private theorem first_sum_int (n : Nat) (f : Nat → Int) :
    sumBelow (n+1) f = f 0 + sumBelow n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih => change sumBelow (n+1) f + _ = _ + (sumBelow n _ + _)
                 rw [ih, Int.add_assoc]

private theorem choose_large (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [choose]
  | succ n ih => cases k with
    | zero => omega
    | succ k => simp [choose, ih k (by omega), ih (k+1) (by omega)]

/-- Weighted binomial sum over two complementary coordinate counts. -/
private def mix (n : Nat) (a : Int) (f : Nat → Nat → Int) : Int :=
  sumBelow (n+1) fun i => (choose n i : Int) * a^i * f i (n-i)

private theorem mix_succ (n : Nat) (a : Int) (f : Nat → Nat → Int) :
    mix (n+1) a f = mix n a (fun i j => f i (j+1)) + a*mix n a (fun i j => f (i+1) j) := by
  unfold mix
  rw [← mul_sum_int]
  let left (i : Nat) := (choose n i : Int) * a^i * f i ((n+1)-i)
  let right (i : Nat) := match i with
    | 0 => 0
    | j+1 => a * ((choose n j : Int)*a^j * f (j+1) (n-j))
  have splitSum (i : Nat) : (choose (n+1) i : Int)*a^i*f i (n+1-i) = left i + right i := by
    cases i with
    | zero => simp [left, right, choose]
    | succ i => simp [left, right, choose, Int.natCast_add, Int.pow_succ]; grind only
  rw [sum_eq _ _ _ (fun i _ => splitSum i), add_sum_int]
  congr 1
  · rw [sumBelow]
    simp only [left, choose_large n (n+1) (by omega), Int.natCast_zero, Int.zero_mul, Int.add_zero]
    apply sum_eq
    intro i hi
    rw [show n+1-i = n-i+1 by omega]
  · rw [first_sum_int]
    simp only [right, Int.zero_add]

private theorem mix_add (n : Nat) (a : Int) (f g : Nat → Nat → Int) :
    mix n a (fun i j => f i j + g i j) = mix n a f + mix n a g := by
  simp only [mix, Int.mul_add, add_sum_int]

private theorem mix_scale (n : Nat) (a b : Int) (f : Nat → Nat → Int) :
    mix n a (fun i j => b * f i j) = b * mix n a f := by
  simp only [mix, Int.mul_left_comm (_ * _) b, mul_sum_int]

/-- Sum over differing symbols at both centers and over the common outside support. -/
private def types (s N : Nat) (f : Nat → Nat → Int) :=
  mix s 2 fun c m => mix m 1 fun b a => mix N 3 fun k _ => f (b+c+k) (a+c+k)

private theorem types_same (s N : Nat) (f : Nat → Nat → Int) :
    types s (N+1) f = types s N f + 3*types s N (fun p q => f (p+1) (q+1)) := by
  simp only [types, mix_succ N, Nat.add_succ, mix_add, mix_scale]

private theorem types_diff (s N : Nat) (f : Nat → Nat → Int) :
    types (s+1) N f = types s N (fun p q => f p (q+1)) +
      types s N (fun p q => f (p+1) q) + 2*types s N (fun p q => f (p+1) (q+1)) := by
  unfold types
  rw [mix_succ]
  simp only [mix_succ, Int.one_mul, Nat.add_succ, Nat.succ_add, mix_add]

/-- Translate a local symbol by its center and count the two resulting distances. -/
private def distanceSum : {n : Nat} → (Nat → Nat → Int) → Word n → Int
  | 0, f, _ => f 0 0
  | n+1, f, (w,j) => characterSum (fun k => distanceSum (n := n)
      (fun p q => f (p + (if k = Symbol.zero then 0 else 1))
        (q + (if plus k j = Symbol.zero then 0 else 1))) w) Symbol.zero

private theorem distanceSum_types {n : Nat} (z : Word n) (f : Nat → Nat → Int) :
    distanceSum f z = types (weight z) (n-weight z) f := by
  induction n generalizing f with
  | zero => simp [weight, distanceSum, types, mix, sumBelow, choose]
  | succ n ih =>
    obtain ⟨z,j⟩ := z
    have hw := weight_le z
    cases j <;> simp only [distanceSum, characterSum, ih, plus, weight] <;>
      simp [show n+1-weight z = n-weight z+1 by omega, types_same, types_diff] <;> grind only

private theorem correlation_distances {n : Nat} (z : Word n) (f g : Nat → Int) :
    correlation (fun w => f (weight w)) (fun w => g (weight w)) z =
      distanceSum (fun p q => f p * g q) z := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    obtain ⟨w,j⟩ := z
    simp only [correlation, distanceSum, characterSum, weight]
    have h (k : Symbol) := ih w (fun p => f (p + (if k = Symbol.zero then 0 else 1)))
        (fun q => g (q + (if plus k j = Symbol.zero then 0 else 1)))
    exact congrArg (fun values => characterSum values Symbol.zero) (funext h)

private theorem cast_nat_sum (n : Nat) (f : Nat → Nat) :
    ((sumBelow n f : Nat) : Int) = sumBelow n (fun i => (f i : Int)) := by
  induction n with
  | zero => rfl
  | succ n h => simp [sumBelow, h]

theorem correlation_eq_intersection {n : Nat} (z : Word n) (t : Nat) :
    correlation (indicator n t) (indicator n t) z = intersection n (weight z) t := by
  unfold indicator
  rw [correlation_distances z (fun p => if p ≤ t then 1 else 0)
    (fun q => if q ≤ t then 1 else 0), distanceSum_types]
  have hw : weight z ≤ n := weight_le z
  simp only [types, mix, intersection, ite_eq_left hw, cast_nat_sum, Int.one_pow, Int.mul_one]
  apply sum_eq
  intro c hc
  rw [← mul_sum_int]
  apply sum_eq
  intro b hb
  simp only [← mul_sum_int, Int.mul_assoc]
  apply sum_eq
  intro k _
  have d : weight z - c - b + c + k = weight z - b + k := by omega
  rw [d]
  by_cases hp : b+c+k ≤ t <;> by_cases hq : weight z-b+k ≤ t <;>
    simp [hp, hq, typeMultiplicity, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

private def ballPair (t p q : Nat) : Int := if p ≤ t ∧ q ≤ t then 1 else 0
private def shellPair (t p q : Nat) : Int := if p = t ∧ q = t then 1 else 0

private theorem types_ball (n s t : Nat) (hs : s ≤ n) :
    types s (n-s) (ballPair t) = intersection n s t := by
  simp only [types, mix, intersection, ite_eq_left hs, cast_nat_sum, Int.one_pow, Int.mul_one]
  apply sum_eq
  intro c hc
  rw [← mul_sum_int]
  apply sum_eq
  intro b hb
  simp only [← mul_sum_int, Int.mul_assoc]
  apply sum_eq
  intro k _
  have d : s - c - b + c + k = s - b + k := by omega
  rw [d]
  by_cases hp : b+c+k ≤ t <;> by_cases hq : s-b+k ≤ t <;>
    simp [hp, hq, ballPair, typeMultiplicity, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

private theorem types_shell (n s t : Nat) (hs : s ≤ n) :
    types s (n-s) (shellPair t) = shellIntersection n s t := by
  simp only [types, mix, shellIntersection, ite_eq_left hs, cast_nat_sum, Int.one_pow, Int.mul_one]
  apply sum_eq
  intro c hc
  rw [← mul_sum_int]
  apply sum_eq
  intro b hb
  simp only [← mul_sum_int, Int.mul_assoc]
  apply sum_eq
  intro k _
  have d : s - c - b + c + k = s - b + k := by omega
  rw [d]
  by_cases hp : b+c+k = t <;> by_cases hq : s-b+k = t <;>
    simp [hp, hq, shellPair, typeMultiplicity, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

private theorem types_add (s N : Nat) (f g : Nat → Nat → Int) :
    types s N (fun p q => f p q + g p q) = types s N f + types s N g := by
  simp only [types, mix_add]

private theorem types_scale (s N : Nat) (a : Int) (f : Nat → Nat → Int) :
    types s N (fun p q => a * f p q) = a * types s N f := by
  simp only [types, mix_scale]

private theorem pair_separation (t p q : Nat) :
    ballPair t p q + 3*ballPair t (p+1) (q+1) =
      ballPair t p (q+1) + ballPair t (p+1) q +
        2*ballPair t (p+1) (q+1) + shellPair t p q := by
  unfold ballPair shellPair
  split <;> split <;> split <;> split <;> split <;> omega

/-- Adding a differing coordinate instead of a common coordinate removes
exactly the points on both radius-`t` shells. -/
theorem intersection_separation (n s t : Nat) (hs : s ≤ n) :
    intersection (n+1) s t = intersection (n+1) (s+1) t + shellIntersection n s t := by
  have h : types s (n-s+1) (ballPair t) =
      types (s+1) (n-s) (ballPair t) + types s (n-s) (shellPair t) := by
    rw [types_same, types_diff]
    rw [← types_scale, ← types_scale, ← types_add, ← types_add, ← types_add, ← types_add]
    apply congrArg (types s (n-s))
    funext p q
    exact pair_separation t p q
  have he : n+1-s = n-s+1 := by omega
  have hf : n+1-(s+1) = n-s := by omega
  rw [types_shell n s t hs, ← he, types_ball (n+1) s t (by omega), ← hf,
    types_ball (n+1) (s+1) t (by omega)] at h
  exact_mod_cast h

private theorem step_separation_sum (p : Nat → Int) (t : Nat) :
    sumBelow (t+1) (step (-1) p) + 4 * sumBelow t p =
      sumBelow (t+1) (step 3 p) := by
  induction t with
  | zero => simp [sumBelow, step, shift]
  | succ t ih =>
    simp only [sumBelow, step, shift] at ih ⊢
    omega

/-- The first separation difference of the Lloyd polynomial. -/
theorem lloyd_separation (n s t : Nat) (hs : s ≤ n) :
    lloyd (n+1) (s+1) (t+1) + 4*lloyd n s t = lloyd (n+1) s (t+1) := by
  unfold lloyd
  rw [(kraw_extend n s hs).1, (kraw_extend n s hs).2]
  exact step_separation_sum _ (t+1)

/-- Clearing the spectral denominators in the separation comparison. -/
theorem separation_ratio_algebra (C I L M : Int) :
    (C-I)*L^2 ≤ C*(L-4*M)^2 ↔ C*(8*L*M-16*M^2) ≤ I*L^2 := by
  constructor <;> intro h <;> grind only

/-- Adjacent normalized intersection ratios compare exactly by the
cross-multiplied boundary-shell decrement. -/
theorem separation_ratio_decrement (n s t : Nat) (hs : s ≤ n) :
    (intersection (n+1) (s+1) (t+1) : Int) * lloyd (n+1) s (t+1)^2 ≤
      (intersection (n+1) s (t+1) : Int) * lloyd (n+1) (s+1) (t+1)^2 ↔
    (intersection (n+1) s (t+1) : Int) *
        (8*lloyd (n+1) s (t+1)*lloyd n s t - 16*lloyd n s t^2) ≤
      (shellIntersection n s (t+1) : Int) * lloyd (n+1) s (t+1)^2 := by
  have hc := intersection_separation n s (t+1) hs
  have hl := lloyd_separation n s t hs
  have hci : (intersection (n+1) (s+1) (t+1) : Int) =
      (intersection (n+1) s (t+1) : Int) - shellIntersection n s (t+1) := by
    have hcint := congrArg (fun x : Nat => (x : Int)) hc
    simp only [Int.natCast_add] at hcint
    omega
  rw [hci, show lloyd (n+1) (s+1) (t+1) =
    lloyd (n+1) s (t+1) - 4*lloyd n s t by omega]
  exact separation_ratio_algebra _ _ _ _

end Fourier
end QhbQubitCertify

end
