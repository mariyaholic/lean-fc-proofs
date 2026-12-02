module

public import CwNonexistCertify.Algebra
public import CwNonexistCertify.GroupRing

@[expose] public section

namespace CwNonexistCertify
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

private theorem gcd_combination (a b : Nat) :
    ∃ x y : Int, (a.gcd b : Int) = x * a + y * b := by
  by_cases ha : a = 0
  · subst a; exact ⟨0, 1, by simp⟩
  · obtain ⟨x, y, h⟩ := gcd_combination (b%a) a
    refine ⟨y - x*(b/a:Nat), x, ?_⟩
    rw [Nat.gcd_rec, h]
    have hm := congrArg (fun v : Nat => (v:Int)) (Nat.mod_add_div b a)
    simp only [Int.natCast_add, Int.natCast_mul] at hm
    grind
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

theorem inverse_multiplier {p n : Nat} [NeZero n] (h : Nat.Coprime p n) :
    ∃ q : Fin n, (p : Fin n) * q = 1 := by
  obtain ⟨x,y,hx⟩ := gcd_combination p n
  rw [h.gcd_eq_one] at hx
  have eqn := congrArg (fun z : Int => (z : Fin n)) hx
  have hn : (n : Fin n) = 0 := by apply Fin.ext; change n % n = 0; simp
  refine ⟨(x : Fin n), ?_⟩
  simp only [Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_mul,
    Lean.Grind.Ring.intCast_natCast] at eqn
  grind

private theorem powers_repeat (q : Fin n) [NeZero n] :
    ∃ i j : Nat, i < j ∧ q^i = q^j := by
  let xs := (List.range (n+1)).map (fun k => q^k)
  have hf : ¬ xs.Nodup := by
    intro h
    have hl := h.length_le_of_subset (l₂ := List.finRange n) (fun i _ => List.mem_finRange i)
    simp [xs] at hl
    omega
  apply Classical.byContradiction
  intro he
  apply hf
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij eqn
  apply he
  exact ⟨i,j,hij,by simpa [xs] using eqn⟩

theorem unit_period {n : Nat} [NeZero n] (p q : Fin n) (h : p*q = 1) :
    ∃ m : Nat, q^(m+1) = 1 := by
  obtain ⟨i,j,hij,he⟩ := powers_repeat q
  have cancel : p^i * q^i = 1 := by rw [← Lean.Grind.CommSemiring.mul_pow, h,
    Lean.Grind.Semiring.one_pow]
  have ej : j = i+(j-i-1+1) := by omega
  rw [ej, Lean.Grind.Semiring.pow_add] at he
  refine ⟨j-i-1, ?_⟩
  have hm := congrArg (fun v => p^i * v) he
  rw [← Lean.Grind.Semiring.mul_assoc, cancel] at hm
  grind

namespace Cyclic
variable {n : Nat} [NeZero n]

/-- Pullback by the inverse multiplier. If p*q=1, this sends x^i to x^(p*i). -/
def substInv (q : Fin n) (a : Cyclic n) : Cyclic n := ⟨fun i => a.coeff (q*i)⟩

def star (a : Cyclic n) : Cyclic n := ⟨fun i => a.coeff (-i)⟩

theorem subst_mul (p q : Fin n) (h : p*q = 1) (a b : Cyclic n) :
    substInv q (a*b) = substInv q a * substInv q b := by
  ext t
  change (total fun j => a.coeff j * b.coeff (q*t-j)) =
    (total fun j => a.coeff (q*j) * b.coeff (q*(t-j)))
  rw [← total_reindex (q * ·) (p * ·) (by intro; grind) (by intro; grind)
    (fun j => a.coeff j * b.coeff (q*t-j))]
  apply congrArg total; funext i
  rw [show q*(t-i) = q*t-q*i by grind]

theorem subst_single {p q : Fin n} (h : p*q = 1) (j : Fin n) (v : Int) :
    substInv q (single j v) = single (p*j) v := by
  ext t
  change (if q*t = j then v else 0) = if t = p*j then v else 0
  have e : q*t = j ↔ t = p*j := by constructor <;> intro <;> grind
  simp only [e]

theorem subst_scalar {p q : Fin n} (h : p*q = 1) (v : Nat) :
    substInv q (v : Cyclic n) = (v : Cyclic n) := by
  change substInv q (single 0 v) = single 0 v
  rw [subst_single h, Lean.Grind.Semiring.mul_zero]

theorem subst_iter (q : Fin n) (a : Cyclic n) (m : Nat) :
    endoIter (substInv q) m a = substInv (q^m) a := by
  induction m with
  | zero => ext i; change a.coeff i = a.coeff (q^0*i); grind
  | succ m ih =>
    change substInv q (endoIter (substInv q) m a) = _
    rw [ih]; ext i; change a.coeff (q^m*(q*i)) = a.coeff (q^(m+1)*i)
    rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.mul_assoc]

theorem star_mul (a b : Cyclic n) : star (a*b) = star a * star b := by
  ext t
  change (total fun j => a.coeff j * b.coeff (-t-j)) =
    (total fun j => a.coeff (-j) * b.coeff (-(t-j)))
  rw [← total_reindex (- ·) (- ·) (by intro; grind) (by intro; grind)
    (fun j => a.coeff j * b.coeff (-t-j))]
  apply congrArg total; funext i
  rw [show -t - -i = -(t-i) by grind]

theorem cw_norm {k : Nat} {a : Fin n → Int} (h : IsCW n k a) :
    (⟨a⟩ : Cyclic n) * star ⟨a⟩ = (k : Cyclic n) := by
  ext t
  change (total fun i => a i * a (-(t-i))) = if t = 0 then (k:Int) else 0
  rw [← total_reindex (· + t) (· - t) (by intro; grind) (by intro; grind)
    (fun i => a i * a (-(t-i)))]
  have he (i : Fin n) : a (i+t) * a (-(t-(i+t))) = a i * a (i+t) := by
    rw [show -(t-(i+t)) = i by grind, Int.mul_comm]
  simp only [he]
  simpa only [correlation, Fin.ext_iff, Fin.val_zero] using h.corr t

end Cyclic
end CwNonexistCertify
