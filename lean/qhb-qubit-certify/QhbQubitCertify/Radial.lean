module

public import QhbQubitCertify.Fourier

@[expose] public section

namespace QhbQubitCertify
namespace Fourier

private def binom (a : Int) (n j : Nat) : Int := a^j * (choose n j : Int)
def shift (f : Nat → Int) : Nat → Int
  | 0 => 0
  | j+1 => f j
def step (a : Int) (f : Nat → Int) (j : Nat) : Int := f j + a * shift f j
private def conv (f g : Nat → Int) (j : Nat) : Int :=
  sumBelow (j+1) (fun i => f i * g (j-i))

private theorem binom_succ (a : Int) (n : Nat) : binom a (n+1) = step a (binom a n) := by
  funext j
  cases j with
  | zero => simp [binom, step, shift, choose]
  | succ j =>
    simp only [binom, step, shift, choose, Int.natCast_add, Int.pow_succ]
    grind only

private theorem sum_head (n : Nat) (f : Nat → Int) :
    sumBelow (n+1) f = f 0 + sumBelow n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih => change sumBelow (n+1) f + _ = _ + (sumBelow n _ + _)
                 rw [ih, Int.add_assoc]

private theorem sum_add (n : Nat) (f g : Nat → Int) :
    sumBelow n (fun i => f i + g i) = sumBelow n f + sumBelow n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumBelow, ih]; omega

private theorem sum_mul (n : Nat) (a : Int) (f : Nat → Int) :
    sumBelow n (fun i => a * f i) = a * sumBelow n f := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih => simp [sumBelow, ih, Int.mul_add]

private theorem sum_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumBelow n f = sumBelow n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumBelow, sumBelow, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem conv_step_left (f g : Nat → Int) (a : Int) :
    conv (step a f) g = step a (conv f g) := by
  funext j
  simp only [conv, step, Int.add_mul, Int.mul_assoc, sum_add, sum_mul]
  congr 2
  cases j with
  | zero => simp [sumBelow, shift]
  | succ j =>
    rw [sum_head]
    simp [shift, conv]

private theorem conv_step_right (f g : Nat → Int) (a : Int) :
    conv f (step a g) = step a (conv f g) := by
  funext j
  simp only [conv, step, Int.mul_add, Int.mul_left_comm (f _) a, sum_add, sum_mul]
  congr 2
  cases j with
  | zero => simp [sumBelow, shift]
  | succ j =>
    rw [sumBelow]
    simp only [Nat.sub_self, shift, Int.mul_zero, Int.add_zero, conv]
    apply sum_congr
    intro i hi
    rw [show j+1-i = (j-i)+1 by omega]

private theorem kraw_conv (n s j : Nat) :
    krawtchouk n s j = conv (binom (-1) s) (binom 3 (n-s)) j := by
  unfold krawtchouk conv
  apply sum_congr
  intro i _
  unfold binom
  grind only

theorem weight_le {n : Nat} (w : Word n) : weight w ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨w,j⟩ := w
    have := ih w
    simp [weight]
    split <;> omega

theorem kraw_extend (n s : Nat) (h : s ≤ n) :
    krawtchouk (n+1) s = step 3 (krawtchouk n s) ∧
    krawtchouk (n+1) (s+1) = step (-1) (krawtchouk n s) := by
  have hext (n s : Nat) := funext (kraw_conv n s)
  simp only [hext, Nat.succ_sub_succ, show n+1-s = n-s+1 by omega,
    binom_succ 3 (n-s), binom_succ (-1) s, conv_step_right, conv_step_left, and_self]

def sphere (n j : Nat) (w : Word n) : Int := if weight w = j then 1 else 0

private theorem transform_zero {n : Nat} (w : Word n) : transform (fun _ => 0) w = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨w,k⟩ := w
    cases k <;> simp [transform, characterSum, ih]

/-- The character sum over a shell equals its quaternary Krawtchouk value (S2). -/
theorem transform_sphere {n : Nat} (z : Word n) (j : Nat) :
    transform (sphere n j) z = krawtchouk n (weight z) j := by
  induction n generalizing j with
  | zero =>
    rw [show weight z = 0 by rfl, krawtchouk_at_zero]
    cases j <;> simp [transform, sphere, weight, shell, choose]
  | succ n ih =>
    obtain ⟨z,k⟩ := z
    have ⟨hz,hs⟩ := kraw_extend n (weight z) (weight_le z)
    have bz : (fun u => sphere (n+1) j (u,Symbol.zero)) = sphere n j := by
      funext u; simp [sphere, weight]
    have bn (l : Symbol) (hl : l ≠ Symbol.zero) :
        transform (n := n) (fun u => sphere (n+1) j (u,l)) z = shift (krawtchouk n (weight z)) j := by
      cases j with
      | zero =>
        have e : (fun u => sphere (n+1) 0 (u,l)) = fun _ => 0 := by
          funext u; simp [sphere, weight, hl]
        rw [e, transform_zero]; rfl
      | succ j =>
        have e : (fun u => sphere (n+1) (j+1) (u,l)) = sphere n j := by
          funext u; simp [sphere, weight, hl]
        rw [e, ih]; rfl
    cases k <;> simp [transform, characterSum, bz, bn, ih, weight, hz, hs, step] <;> omega

private theorem transform_scale {n : Nat} (a : Int) (f : Word n → Int) (w : Word n) :
    transform (fun u => a * f u) w = a * transform f w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨w,k⟩ := w
    cases k <;> simp only [transform, characterSum, ih] <;> grind only

private theorem transform_sum {n : Nat} (m : Nat) (f : Nat → Word n → Int) (w : Word n) :
    transform (fun u => sumBelow m (fun j => f j u)) w =
      sumBelow m (fun j => transform (f j) w) := by
  induction m with
  | zero => exact transform_zero _
  | succ m ih => simp only [sumBelow, transform_add, ih]

private theorem weighted_spheres {n : Nat} (m : Nat) (f : Nat → Int) (u : Word n) :
    sumBelow m (fun j => f j * sphere n j u) =
      if weight u < m then f (weight u) else 0 := by
  induction m with
  | zero => simp [sumBelow]
  | succ m ih =>
    rw [sumBelow, ih]
    by_cases h : weight u = m
    · simp [sphere, h]
    · simp [sphere, h, show weight u < m+1 ↔ weight u < m by omega]

theorem transform_ball (n t : Nat) (w : Word n) :
    transform (indicator n t) w = lloyd n (weight w) t := by
  have h : indicator n t = fun u => sumBelow (t+1) (fun j => (1 : Int) * sphere n j u) := by
    funext u; rw [weighted_spheres (t+1) (fun _ => 1)]; simp [indicator, Nat.lt_succ_iff]
  rw [h, transform_sum]
  simp [transform_sphere, lloyd]

/-- Radial form of the character transform, for arbitrary integer shell weights. -/
theorem transform_radial (n : Nat) (f : Nat → Int) (w : Word n) :
    transform (fun u => f (weight (n := n) u)) w =
      sumBelow (n+1) (fun j => f j * krawtchouk n (weight w) j) := by
  have h : (fun u => f (weight (n := n) u)) =
      fun u => sumBelow (n+1) (fun j => f j * sphere n j u) := by
    funext u; rw [weighted_spheres, ite_eq_left (Nat.lt_succ_of_le (weight_le u))]
  rw [h, transform_sum]
  simp only [transform_scale, transform_sphere]

/-- Equation S4, including the factor 4^n and the squared Lloyd coefficients.
The right side counts common points by their individual quaternary coordinates. -/
theorem liXing_intersection (n t : Nat) (w : Word n) :
    sumBelow (n+1) (fun j => lloyd n j t ^ 2 * krawtchouk n (weight w) j) =
      (4 : Int)^n * correlation (indicator n t) (indicator n t) w := by
  have h := ball_intersection_transform n t w
  simp only [transform_ball] at h
  rw [← transform_radial n (fun j => lloyd n j t ^ 2)]
  exact h

end Fourier
end QhbQubitCertify

end
