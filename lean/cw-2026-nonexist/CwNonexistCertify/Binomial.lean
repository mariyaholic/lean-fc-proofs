module

public import Std

@[expose] public section

namespace CwNonexistCertify

/-- The coprimality characterization of prime natural numbers. -/
def IsPrime (p : Nat) : Prop := 1 < p ∧ ∀ i, 0 < i → i < p → Nat.Coprime p i

instance (p : Nat) : Decidable (IsPrime p) :=
  decidable_of_iff (1 < p ∧ ∀ i : Fin p, i.val ≠ 0 → Nat.Coprime p i.val) (by
    constructor
    · rintro ⟨hp, h⟩; exact ⟨hp, fun i hi hl => h ⟨i, hl⟩ (Nat.ne_of_gt hi)⟩
    · rintro ⟨hp, h⟩; exact ⟨hp, fun i hi => h _ (by omega) i.isLt⟩)

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, j+1 => choose n j + choose n (j+1)

private theorem choose_above (n j : Nat) (h : n < j) : choose n j = 0 := by
  induction n generalizing j with
  | zero => cases j <;> simp_all [choose]
  | succ n ih => cases j <;> simp_all [choose, show ∀ k, n+1 < k+1 → n < k by omega] <;> apply ih <;> omega

private theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [choose, ih, choose_above n (n+1) (by omega)]

private theorem choose_scale (n j : Nat) :
    (j+1) * choose (n+1) (j+1) = (n+1) * choose n j := by
  induction n generalizing j with
  | zero => cases j <;> simp [choose]
  | succ n ih =>
    cases j with
    | zero =>
      have h := ih 0
      simp only [choose, Nat.mul_one] at h ⊢
      omega
    | succ j =>
      have h := ih j
      have h' := ih (j+1)
      have hc : choose (n+1) (j+1) = choose n j + choose n (j+1) := rfl
      change (j+2) * (choose (n+1) (j+1) + choose (n+1) (j+2)) =
        (n+2) * choose (n+1) (j+1)
      grind

private theorem choose_divisible {p : Nat} (hp : IsPrime p) (i : Nat) (hi : 0 < i) (hlt : i < p) :
    p ∣ choose p i := by
  cases p with
  | zero => omega
  | succ n =>
    cases i with
    | zero => omega
    | succ j =>
      apply (hp.2 _ hi hlt).dvd_of_dvd_mul_left
      rw [choose_scale]
      exact Nat.dvd_mul_right _ _

section
open Lean.Grind
attribute [local instance] Semiring.natCast
variable {R : Type} [CommRing R]

private def prefixSum (f : Nat → R) : Nat → R
  | 0 => 0
  | m+1 => prefixSum f m + f m

private theorem prefix_ext (f g : Nat → R) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    prefixSum f n = prefixSum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prefixSum, prefixSum, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem prefix_add (f g : Nat → R) (n : Nat) :
    prefixSum (fun i => f i + g i) n = prefixSum f n + prefixSum g n := by
  induction n with
  | zero => simp only [prefixSum]; grind
  | succ n ih => simp only [prefixSum, ih]; grind

private theorem prefix_mul (f : Nat → R) (n : Nat) (a : R) :
    prefixSum (fun i => f i * a) n = prefixSum f n * a := by
  induction n with
  | zero => simp only [prefixSum]; grind
  | succ n ih => simp only [prefixSum, ih]; grind

private theorem prefix_shift (f : Nat → R) (n : Nat) :
    prefixSum f (n+1) = f 0 + prefixSum (fun i => f (i+1)) n := by
  induction n with
  | zero => simp only [prefixSum]; grind
  | succ n ih => change prefixSum f (n+1) + _ = _; rw [ih, prefixSum]; grind

private def term (a b : R) (n i : Nat) : R := (choose n i : R) * a^i * b^(n-i)

private theorem term_step (a b : R) (n i : Nat) (h : i < n) :
    term a b (n+1) (i+1) = term a b n i * a + term a b n (i+1) * b := by
  simp only [term, choose, Semiring.natCast_add, Nat.add_sub_add_right]
  have hb : b^(n-i) = b^(n-(i+1))*b := by
    conv => lhs; rw [show n-i = n-(i+1)+1 by omega, Semiring.pow_succ]
  rw [Semiring.pow_succ a, hb]
  grind

private theorem term_last (a b : R) (n : Nat) : term a b n n = a^n := by
  simp only [term, choose_self, Nat.sub_self, Semiring.pow_zero]
  grind

private theorem term_first (a b : R) (n : Nat) : term a b n 0 = b^n := by
  simp only [term, choose, Nat.sub_zero, Semiring.pow_zero]
  grind

private theorem binomial (a b : R) (n : Nat) :
    prefixSum (term a b n) (n+1) = (a+b)^n := by
  induction n with
  | zero => simp only [prefixSum, term_last, Semiring.pow_zero]; grind
  | succ n ih =>
    let f := term a b n
    let g := term a b (n+1)
    have hm : prefixSum (fun i => g (i+1)) n =
        prefixSum (fun i => f i * a) n + prefixSum (fun i => f (i+1)*b) n := by
      rw [← prefix_add]
      exact prefix_ext _ _ _ (fun i hi => term_step a b n i hi)
    have h0 : f 0 = b^n := term_first ..
    have h0' : g 0 = b^(n+1) := term_first ..
    have hl : f n = a^n := term_last ..
    have hl' : g (n+1) = a^(n+1) := term_last ..
    change prefixSum g (n+1) + g (n+1) = _
    rw [prefix_shift, hm, prefix_mul, prefix_mul, h0', hl', Semiring.pow_succ,
      Semiring.pow_succ, Semiring.pow_succ, ← ih]
    change _ = prefixSum f (n+1) * (a+b)
    have e₁ : prefixSum f (n+1) = prefixSum f n + f n := rfl
    have e₂ := prefix_shift f n
    grind

/-- All interior coefficients of the binomial expansion are multiples of the prime. -/
theorem freshman_add {p : Nat} (hp : IsPrime p) (a b : R) :
    ∃ q : R, (a+b)^p = a^p + b^p + (p:R)*q := by
  have hp0 := hp.1
  obtain ⟨m, rfl⟩ : ∃ m, p = m+1 := ⟨p-1, by omega⟩
  let f := term a b (m+1)
  have hm (i : Nat) (hi : i < m) : ∃ q : R, f (i+1) = q * ((m+1:Nat):R) := by
    obtain ⟨c, hc⟩ := choose_divisible hp (i+1) (by omega) (by omega)
    refine ⟨(c:R)*a^(i+1)*b^(m+1-(i+1)), ?_⟩
    simp only [f, term, hc, Semiring.natCast_mul]
    grind
  have hs (j : Nat) (hj : j ≤ m) : ∃ q : R, prefixSum (fun i => f (i+1)) j = q * ((m+1:Nat):R) := by
    induction j with
    | zero => exact ⟨0, by simp only [prefixSum]; grind⟩
    | succ j ih =>
      obtain ⟨u,hu⟩ := ih (by omega)
      obtain ⟨v,hv⟩ := hm j (by omega)
      exact ⟨u+v, by rw [prefixSum, hu, hv]; grind⟩
  obtain ⟨q,hq⟩ := hs m (by omega)
  refine ⟨q, ?_⟩
  rw [← binomial]
  change prefixSum f (m+1) + f (m+1) = _
  rw [prefix_shift, hq, show f 0 = b^(m+1) from term_first ..,
    show f (m+1) = a^(m+1) from term_last ..]
  grind

end
end CwNonexistCertify
