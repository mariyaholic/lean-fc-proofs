module

public import CwNonexistCertify.Frobenius
public import CwNonexistCertify.Multiplier

@[expose] public section

namespace CwNonexistCertify.Cyclic
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
variable {n : Nat} [NeZero n]

private theorem subst_star (q : Fin n) (a : Cyclic n) :
    substInv q (star a) = star (substInv q a) := by
  ext i
  change a.coeff (-(q*i)) = a.coeff (q*(-i))
  congr 1
  grind

private theorem star_scalar (v : Nat) : star (v : Cyclic n) = (v : Cyclic n) := by
  ext i
  change (if -i = 0 then (v:Int) else 0) = if i = 0 then (v:Int) else 0
  have h : -i = 0 ↔ i = 0 := by constructor <;> intro <;> grind
  simp only [h]

private theorem scalar_cancel_local (v : Nat) (hv : v ≠ 0) (a b : Cyclic n)
    (h : (v : Cyclic n) * a = (v : Cyclic n) * b) : a = b := by
  ext i
  have hi := congrArg (fun x : Cyclic n => x.coeff i) h
  rw [scalar_mul_coeff, scalar_mul_coeff] at hi
  exact Int.eq_of_mul_eq_mul_left (Int.natCast_ne_zero.mpr hv) hi

private theorem unit_norm_squares (c : Cyclic n) (h : c * star c = 1) :
    total (fun i => c.coeff i * c.coeff i) = 1 := by
  have h0 := congrArg (fun x : Cyclic n => x.coeff 0) h
  change (total fun i => c.coeff i * c.coeff (-(0-i))) = (1:Int) at h0
  simpa only [show ∀ i : Fin n, -(0-i) = i by intro; grind] using h0

/-- A cyclic integer group-ring element of norm one is a signed group element. -/
theorem norm_one_signed_monomial (c : Cyclic n) (h : c * star c = 1) :
    ∃ j : Fin n, ∃ v : Int, (v = 1 ∨ v = -1) ∧ c = single j v := by
  obtain ⟨j, hj, hrest⟩ := unit_sum_squares_monomial c.coeff (unit_norm_squares c h)
  refine ⟨j, c.coeff j, hj, ?_⟩
  ext i
  simp only [single_coeff]
  by_cases hi : i = j
  · subst i; simp
  · simp [hi, hrest i hi]

/-- Divisibility of the Frobenius cross-product forces a signed shift. -/
theorem divided_norm_signed_shift {p q : Fin n} (hq : p*q = 1)
    (k : Nat) (hk : k ≠ 0) (a c : Cyclic n)
    (norm : a * star a = (k : Cyclic n))
    (divide : substInv q a * star a = (k : Cyclic n) * c) :
    ∃ j : Fin n, ∃ v : Int, (v = 1 ∨ v = -1) ∧
      substInv q a = single j v * a := by
  have normF : substInv q a * star (substInv q a) = (k : Cyclic n) := by
    rw [← subst_star, ← subst_mul p q hq, norm, subst_scalar hq]
  have normcross : (substInv q a * star a) * star (substInv q a * star a) =
      (k : Cyclic n) * (k : Cyclic n) := by
    rw [star_mul]
    have starstar : star (star a) = a := by ext i; change a.coeff (-(-i)) = a.coeff i; congr 1; grind
    rw [starstar]
    calc
      (substInv q a * star a) * (star (substInv q a) * a) =
          (substInv q a * star (substInv q a)) * (a * star a) := by grind
      _ = (k : Cyclic n) * (k : Cyclic n) := by rw [normF, norm]
  rw [divide, star_mul, star_scalar] at normcross
  have hunit : c * star c = 1 := by
    apply scalar_cancel_local k hk
    apply scalar_cancel_local k hk
    have he : (k : Cyclic n) * ((k : Cyclic n) * (c * star c)) =
        (k : Cyclic n) * ((k : Cyclic n) * 1) := by grind
    exact he
  obtain ⟨j, v, hv, hc⟩ := norm_one_signed_monomial c hunit
  refine ⟨j, v, hv, ?_⟩
  apply scalar_cancel_local k hk
  have he := congrArg (fun x : Cyclic n => x * a) divide
  rw [hc] at he
  grind

end CwNonexistCertify.Cyclic

namespace CwNonexistCertify
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-- For a prime-power weight coprime to the order, multiplying indices by the prime
preserves the row up to a cyclic shift. -/
theorem prime_power_multiplier {n p e : Nat} [NeZero n] {a : Fin n → Int}
    (hp : IsPrime p) (coprime : Nat.Coprime p n) (h : IsCW n (p^e) a) :
    ∃ u : Fin n, ∀ i, a ((p : Fin n)*i + u) = a i := by
  obtain ⟨q, hq⟩ := inverse_multiplier coprime
  have hk : p^e ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by have := hp.1; omega))
  have norm := Cyclic.cw_norm h
  obtain ⟨c, hc⟩ := Cyclic.multiplier_divides hp hq _ _ norm
  obtain ⟨j, v, hv, shift⟩ := Cyclic.divided_norm_signed_shift hq _ hk _ c norm hc
  have coeff (i : Fin n) : a i = v * a ((p : Fin n)*i-j) := by
    have he := congrArg (fun x : Cyclic n => x.coeff ((p : Fin n)*i)) shift
    change a (q*((p : Fin n)*i)) = (Cyclic.single j v * (⟨a⟩ : Cyclic n)).coeff _ at he
    rwa [Cyclic.single_mul_coeff, show q*((p : Fin n)*i) = i by grind] at he
  have sum := congrArg total (funext coeff)
  rw [total_scale, total_reindex (fun i => (p : Fin n)*i-j) (fun t => q*(t+j))
    (by intro; grind) (by intro; grind)] at sum
  have aug := augmentation h
  have hsign : v = 1 := by
    rcases hv with hpos | hneg
    · exact hpos
    · rw [hneg, Int.neg_one_mul] at sum
      have hz : total a = 0 := by omega
      simp only [hz, Int.reducePow] at aug
      exact False.elim (Int.natCast_ne_zero.mpr hk aug.symm)
  refine ⟨-j, fun i => ?_⟩
  simpa only [hsign, Int.one_mul, Lean.Grind.AddCommGroup.sub_eq_add_neg] using (coeff i).symm

end CwNonexistCertify
