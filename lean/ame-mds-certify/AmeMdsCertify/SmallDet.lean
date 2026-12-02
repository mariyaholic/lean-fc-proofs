module

public import AmeMdsCertify.HalfMinorMDS

@[expose] public section

namespace AmeMdsCertify

open Fin.IntCast Fin.NatCast in
/-- The commutative ring used in the polynomial cofactor identities.
Its multiplication uses the chosen quadratic relation. -/
@[instance_reducible] def quadraticRing {p : Nat} [NeZero p] (d : Fin p) : Lean.Grind.CommRing (Elt p) where
  add := add
  mul := mul d
  neg := neg
  sub := sub
  natCast := ⟨fun n => (Fin.ofNat p n, 0)⟩
  intCast := ⟨fun n => ((n : Fin p), 0)⟩
  ofNat := fun n => ⟨Fin.ofNat p n, 0⟩
  nsmul := ⟨fun n x => mul d (Fin.ofNat p n, 0) x⟩
  zsmul := ⟨fun n x => mul d ((n : Fin p), 0) x⟩
  npow := ⟨pow d⟩
  add_zero := add_zero
  add_comm := add_comm
  add_assoc := add_assoc
  mul_assoc := mul_assoc d
  mul_one := mul_one d
  one_mul := fun x => (mul_comm d _ x).trans (mul_one d x)
  left_distrib := mul_add d
  right_distrib := add_mul d
  zero_mul := field_zero_mul d
  mul_zero := field_mul_zero d
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := by
    intro n
    change (Fin.ofNat p (n+1), (0 : Fin p)) = add (Fin.ofNat p n, 0) (1, 0)
    apply Prod.ext
    · exact Lean.Grind.Semiring.ofNat_succ (α := Fin p) n
    · simp [add]
  neg_add_cancel := fun x => (add_comm _ x).trans (add_neg x)
  sub_eq_add_neg := by intro x y; change sub x y = add x (neg y); simp [sub, neg, add, Fin.sub_eq_add_neg]
  neg_zsmul := by
    intro i x
    change mul d (((-i : Int) : Fin p), 0) x = neg (mul d ((i : Fin p), 0) x)
    apply Prod.ext <;> simp [mul, neg, Lean.Grind.Fin.intCast_neg] <;> grind
  intCast_neg := by
    intro i
    change (((-i : Int) : Fin p), (0 : Fin p)) = neg ((i : Fin p), 0)
    apply Prod.ext <;> simp [neg, Lean.Grind.Fin.intCast_neg] <;> grind
  mul_comm := mul_comm d


section Determinants

variable {R : Type} [Lean.Grind.CommRing R]

/-- The formulas read the leading square of the indicated size. -/
def det1 (M : Nat → Nat → R) := M 0 0

def block2 (M : Nat → Nat → R) (a b i j : Nat) :=
  M a i * M b j - M a j * M b i

def det2 (M : Nat → Nat → R) := block2 M 0 1 0 1

def det3 (M : Nat → Nat → R) :=
  M 0 0 * block2 M 1 2 1 2 - M 0 1 * block2 M 1 2 0 2 + M 0 2 * block2 M 1 2 0 1

/-- Laplace expansion along the first two rows. -/
def det4 (M : Nat → Nat → R) :=
  block2 M 0 1 0 1 * block2 M 2 3 2 3 + block2 M 0 1 0 3 * block2 M 2 3 1 2 +
  block2 M 0 1 1 2 * block2 M 2 3 0 3 + block2 M 0 1 2 3 * block2 M 2 3 0 1 -
  (block2 M 0 1 0 2 * block2 M 2 3 1 3 + block2 M 0 1 1 3 * block2 M 2 3 0 2)

def smallDet (n : Nat) (M : Nat → Nat → R) : R :=
  match n with
  | 0 => 1
  | 1 => det1 M
  | 2 => det2 M
  | 3 => det3 M
  | 4 => det4 M
  | _ => 0

private def skipIndex (t i : Nat) := if i < t then i else i+1

private def cofactor (n : Nat) (M : Nat → Nat → R) (i j : Nat) :=
  let x := smallDet (n-1) (fun a b => M (skipIndex i a) (skipIndex j b))
  if (i+j)%2 = 0 then x else -x

private def sumN (n : Nat) (f : Nat → R) : R :=
  match n with
  | 0 => 0
  | n + 1 => sumN n f + f n

/-- The cofactor expansion gives the coefficient of each row times the determinant. -/
private theorem cramer (n : Nat) (M : Nat → Nat → R) (u : Nat → R) (i : Nat)
    (hn : 1 ≤ n ∧ n ≤ 4) (hi : i < n) :
    u i * smallDet n M = sumN n (fun j => cofactor n M i j *
      sumN n (fun a => u a * M a j)) := by
  have sizes : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases sizes with rfl | rfl | rfl | rfl <;>
    have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals rcases indices with rfl | rfl | rfl | rfl <;> first | omega | skip
  all_goals
    simp (config := { decide := true }) only [sumN, smallDet, det1, det2, det3, det4, block2,
      cofactor, skipIndex, ite_true, ite_false, Nat.reduceAdd, Nat.reduceSub]
    grind only

theorem smallDet_transpose (n : Nat) (M : Nat → Nat → R) :
    smallDet n (fun i j => M j i) = smallDet n M := by
  match n with
  | 0 | 1 => rfl
  | 2 | 3 | 4 => unfold smallDet; simp only [det2, det3, det4, block2] <;> grind only
  | _ + 5 => rfl

end Determinants

end AmeMdsCertify

namespace AmeMdsCertify

variable {p k : Nat} [NeZero p] [NeZero k] (d : Fin p)


/-- The determinant of the submatrix in the listed row and column order. -/
def selectedDet (A : Fin k → Fin k → Elt p) (r c : List (Fin k)) : Elt p :=
  @smallDet (Elt p) (quadraticRing d) r.length (fun a b => A r[a]! c[b]!)

private theorem sumN_eq_ofFn (n : Nat) (f : Nat → Elt p) :
    @sumN (Elt p) (quadraticRing d) n f = (List.ofFn (fun i : Fin n => f i.val)).sum := by
  letI := quadraticRing d
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN, List.ofFn_succ_last, List.sum_append, ih]
    exact congrArg (_ + ·) (add_zero (f n)).symm

private theorem sumN_list (r : List (Fin k)) (f : Fin k → Elt p) :
    @sumN (Elt p) (quadraticRing d) r.length (fun a => f r[a]!) = sumOver r f := by
  rw [sumN_eq_ofFn d]
  unfold sumOver
  congr 1
  exact List.ext_getElem (by simp) (by intros; simp [getElem!_pos])

private theorem sumN_vanishes (n : Nat) (f : Nat → Elt p)
    (hf : ∀ i < n, f i = zero p) : @sumN (Elt p) (quadraticRing d) n f = zero p := by
  letI := quadraticRing d
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN, ih (fun i hi => hf i (by omega)), hf n (by omega)]
    exact add_zero _

theorem smallDet_leftKernel (hinv : ∀ x : Elt p, x ≠ zero p → mul d x (inv d x) = one p)
    (A : Fin k → Fin k → Elt p) (r c : List (Fin k))
    (hn : 1 ≤ r.length ∧ r.length ≤ 4) (hlen : r.length = c.length)
    (hdet : selectedDet d A r c ≠ zero p) : LeftKernelOn d A r c := by
  letI := quadraticRing d
  intro u hker i hi
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hi
  let M := fun x y : Nat => A r[x]! c[y]!
  have e := cramer r.length M (fun x => u r[x]!) a hn ha
  have hz (j : Nat) (hj : j < r.length) :
      @sumN (Elt p) (quadraticRing d) r.length (fun x => mul d (u r[x]!) (M x j)) = zero p := by
    refine (sumN_list d r (fun i => mul d (u i) (A i c[j]!))).trans ?_
    apply hker
    rw [getElem!_pos c j (by omega)]
    exact List.getElem_mem _
  have rhs := sumN_vanishes d r.length _ (fun j hj =>
    (congrArg (mul d (cofactor r.length M a j)) (hz j hj)).trans (field_mul_zero ..))
  have he : mul d (u r[a]!) (selectedDet d A r c) = zero p := e.trans rhs
  have h := congrArg (fun z => mul d z (inv d (selectedDet d A r c))) he
  rw [mul_assoc, hinv _ hdet, mul_one, getElem!_pos r a ha] at h
  exact h.trans (field_zero_mul ..)

theorem smallDet_rightKernel (hinv : ∀ x : Elt p, x ≠ zero p → mul d x (inv d x) = one p)
    (A : Fin k → Fin k → Elt p) (r c : List (Fin k))
    (hn : 1 ≤ r.length ∧ r.length ≤ 4) (hlen : r.length = c.length)
    (hdet : selectedDet d A r c ≠ zero p) : LeftKernelOn d (fun j i => A i j) c r := by
  letI := quadraticRing d
  apply smallDet_leftKernel d hinv _ c r (hlen ▸ hn) hlen.symm
  unfold selectedDet at *
  rw [← hlen, smallDet_transpose r.length (fun a b => A r[a]! c[b]!)]
  exact hdet

end AmeMdsCertify
