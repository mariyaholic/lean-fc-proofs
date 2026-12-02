module

public import CwNonexistCertify.Substitution
public import CwNonexistCertify.Binomial
public import CwNonexistCertify.Multiplier

@[expose] public section

namespace CwNonexistCertify.Cyclic
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
variable {n : Nat} [NeZero n]

private theorem single_product (i j : Fin n) : single i 1 * single j 1 = single (i+j) 1 := by
  ext t; rw [single_mul_coeff]; simp only [single_coeff, Int.one_mul]
  have h : t-i = j ↔ t = i+j := by constructor <;> intro <;> grind
  simp only [h]

private theorem single_power (i : Fin n) (m : Nat) : (single i 1)^m = single ((m:Fin n)*i) 1 := by
  induction m with
  | zero => rw [Semiring.pow_zero, Semiring.natCast_zero, Semiring.zero_mul]; rfl
  | succ m ih => rw [Semiring.pow_succ, ih, single_product, Semiring.natCast_add]
                 congr 1; grind

omit [NeZero n] in
private theorem single_add (i : Fin n) (v w : Int) :
    single i (v+w) = single i v + single i w := by
  ext t; simp only [add_coeff, single_coeff]; split <;> simp

omit [NeZero n] in
private theorem single_neg (i : Fin n) (v : Int) : single i (-v) = -single i v := by
  ext t; simp only [neg_coeff, single_coeff]; split <;> simp

private def linearSum (a : Cyclic n) : List (Fin n) → Cyclic n
  | [] => 0
  | j::js => single j (a.coeff j) + linearSum a js

private theorem expansion (a : Cyclic n) : linearSum a (List.finRange n) = a := by
  have eval (xs : List (Fin n)) (i : Fin n) (hx : xs.Nodup) :
      (linearSum a xs).coeff i = if i ∈ xs then a.coeff i else 0 := by
    induction xs with
    | nil => simp [linearSum]
    | cons x xs ih =>
      obtain ⟨hn, ht⟩ := List.nodup_cons.mp hx
      by_cases h : i = x
      · subst i; simp [linearSum, ih ht, hn]
      · simp [linearSum, ih ht, h]
  ext i; simp [eval _ i (List.nodup_finRange _), List.mem_finRange]

/-- Polynomial Frobenius is substitution modulo p on every integral coefficient row. -/
theorem frobenius {p : Nat} (hp : IsPrime p) {q : Fin n} (hq : (p:Fin n)*q = 1)
    (a : Cyclic n) : ∃ z : Cyclic n, substInv q a = a^p + (p:Cyclic n)*z := by
  let good (b : Cyclic n) := ∃ z : Cyclic n, substInv q b = b^p + (p:Cyclic n)*z
  have Fadd (b c : Cyclic n) : substInv q (b+c) = substInv q b + substInv q c := rfl
  have Fzero : substInv q (0 : Cyclic n) = 0 := subst_scalar hq 0
  have gz : good 0 := by
    refine ⟨0, ?_⟩
    have hp0 : p ≠ 0 := by have := hp.1; omega
    obtain ⟨k,rfl⟩ : ∃ k, p = k+1 := ⟨p-1, by omega⟩
    rw [Fzero, Semiring.pow_succ, Semiring.mul_zero, Semiring.mul_zero, Semiring.add_zero]
  have ga {b c} (hb : good b) (hc : good c) : good (b+c) := by
    obtain ⟨x,hx⟩ := hb; obtain ⟨y,hy⟩ := hc
    obtain ⟨w,hw⟩ := freshman_add hp b c
    exact ⟨x+y-w, by rw [Fadd, hx, hy, hw]; grind⟩
  have gn {b} (hb : good b) : good (-b) := by
    obtain ⟨x,hx⟩ := hb
    obtain ⟨y,hy⟩ := gz
    obtain ⟨w,hw⟩ := freshman_add hp b (-b)
    have hneg : substInv q (-b) = -substInv q b := rfl
    rw [show b + -b = 0 by grind] at hw
    refine ⟨w+y-x, ?_⟩
    rw [Fzero] at hy
    rw [hneg, hx]
    grind
  have g1 (i : Fin n) : good (single i 1) :=
    ⟨0, by rw [subst_single hq, single_power, Semiring.mul_zero, Semiring.add_zero]⟩
  have gnat (i : Fin n) (v : Nat) : good (single i v) := by
    induction v with
    | zero =>
      have hzero : single i 0 = 0 := by ext t; simp
      simpa only [Int.natCast_zero, hzero] using gz
    | succ v ih => rw [Int.natCast_add_one, single_add]; exact ga ih (g1 i)
  have gint (i : Fin n) (v : Int) : good (single i v) := by
    cases v with
    | ofNat v => exact gnat i v
    | negSucc v =>
      change good (single i (-((v+1:Nat):Int)))
      rw [single_neg]
      exact gn (gnat i (v+1))
  have gl (xs : List (Fin n)) : good (linearSum a xs) := by
    induction xs with
    | nil => exact gz
    | cons i xs ih => exact ga (gint i _) ih
  exact expansion a ▸ gl (List.finRange n)

theorem scalar_cancel (v : Nat) (hv : 0 < v) (a b : Cyclic n)
    (h : (v:Cyclic n)*a = (v:Cyclic n)*b) : a = b := by
  ext i
  have hc := congrArg (fun t : Cyclic n => t.coeff i) h
  change ((v:Cyclic n)*a).coeff i = ((v:Cyclic n)*b).coeff i at hc
  rw [scalar_mul_coeff, scalar_mul_coeff] at hc
  exact Int.eq_of_mul_eq_mul_left (by omega) hc

theorem multiplier_divides {p e : Nat} (hp : IsPrime p) {q : Fin n} (hq : (p:Fin n)*q=1)
    (a b : Cyclic n) (norm : a*b = ((p^e:Nat):Cyclic n)) :
    ∃ c, substInv q a * b = ((p^e:Nat):Cyclic n)*c := by
  obtain ⟨m, hm⟩ := unit_period _ _ hq
  let rel (x y : Cyclic n) := ∃ z : Cyclic n, x = y + (p:Cyclic n)*z
  rw [Semiring.natCast_pow] at norm ⊢
  refine frobenius_divisibility_lift (substInv q) (p:Cyclic n) a b p m e hp.1
    (subst_scalar hq 1) (subst_mul _ _ hq) (subst_scalar hq p) ?_ norm ?_ rel ?_ ?_ ?_ ?_ ?_ ?_
  · intro x; rw [subst_iter, hm]; ext i
    change x.coeff (1*i) = x.coeff i
    rw [Semiring.one_mul]
  · intro j x y hc; rw [← Semiring.natCast_pow] at hc
    exact scalar_cancel _ (Nat.pow_pos (by have := hp.1; omega)) x y hc
  · intro x; exact ⟨0, by grind⟩
  · rintro x y ⟨z,hz⟩; exact ⟨-z, by rw [hz]; grind⟩
  · rintro x y z ⟨u,hu⟩ ⟨v,hv⟩; exact ⟨u+v, by rw [hu,hv]; grind⟩
  · rintro x y w z ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u*w+y*v, by rw [hu,hv]; grind⟩
  · exact frobenius hp hq
  · rintro x y ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨v-u, by rw [hu] at hv; grind⟩

end CwNonexistCertify.Cyclic
