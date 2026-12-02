module

public import CwCertify.Definitions

@[expose] public section

namespace CwCertify

/-- Evaluate the signed first row against a weight function on its support. -/
def sparseEval (weight : Nat → Int) (pos neg : List Nat) : Int :=
  (pos.map weight).sum - (neg.map weight).sum

private abbrev total (xs : List Nat) (f : Nat → Int) := (xs.map f).sum

private theorem total_congr {xs : List Nat} {f g : Nat → Int}
    (h : ∀ i ∈ xs, f i = g i) : total xs f = total xs g :=
  congrArg List.sum (List.map_congr_left h)

private theorem total_add (xs : List Nat) (f g : Nat → Int) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [total, List.map_cons, List.sum_cons] at *; omega

private theorem total_sub (xs : List Nat) (f g : Nat → Int) :
    total xs (fun i => f i - g i) = total xs f - total xs g := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [total, List.map_cons, List.sum_cons] at *; omega

private theorem total_scale (xs : List Nat) (a : Int) (f : Nat → Int) :
    total xs (fun i => a * f i) = a * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    simp only [total, List.map_cons, List.sum_cons, Int.mul_add] at *
    rw [ih]

private theorem total_zero (xs : List Nat) : total xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all [total]

private theorem total_swap (xs ys : List Nat) (f : Nat → Nat → Int) :
    total xs (fun i => total ys (f i)) = total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil => simpa [total] using (total_zero ys).symm
  | cons i xs ih =>
    change total ys (f i) + total xs (fun a => total ys (f a)) =
      total ys (fun j => f i j + total xs (fun a => f a j))
    rw [total_add, ih]

private theorem total_delta (xs : List Nat) (i : Nat) (a : Int) (h : xs.Nodup) :
    total xs (fun j => if j = i then a else 0) = if i ∈ xs then a else 0 := by
  induction xs with
  | nil => simp [total]
  | cons j xs ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp h
    change (if j = i then a else 0) + total xs _ = _
    rw [ih hd]
    by_cases e : j = i
    · subst j; simp [hn]
    · simp [e, Ne.symm e]

private theorem dense_support (n : Nat) (xs : List Nat) (f : Nat → Int)
    (hn : xs.Nodup) (hr : ∀ i ∈ xs, i < n) :
    total (List.range n) (fun i => if i ∈ xs then f i else 0) = total xs f := by
  induction xs with
  | nil => simpa [total] using total_zero (List.range n)
  | cons j xs ih =>
    obtain ⟨hj, hd⟩ := List.nodup_cons.mp hn
    have hjn := hr j (by simp)
    have heq (i : Nat) : (if i ∈ j :: xs then f i else 0) =
        (if i = j then f j else 0) + (if i ∈ xs then f i else 0) := by
      by_cases e : i = j
      · subst i; simp [hj]
      · simp [e]
    rw [total_congr (fun i _ => heq i), total_add, total_delta _ _ _ List.nodup_range,
        ih hd (fun i hi => hr i (List.mem_cons_of_mem _ hi))]
    simp [List.mem_range.mpr hjn, total]

private theorem dense_eval {n k : Nat} {pos neg : List Nat} (h : Supports n k pos neg)
    (f : Nat → Int) :
    total (List.range n) (fun i => f i * entry pos neg i) = sparseEval f pos neg := by
  change _ = total pos f - total neg f
  rw [← dense_support n pos f h.pos_nodup h.pos_lt, ← dense_support n neg f h.neg_nodup h.neg_lt,
      ← total_sub]
  apply total_congr
  intro i _
  simp only [entry, Int.mul_sub]
  split <;> split <;> simp

private theorem total_emod_congr (xs : List Nat) (m : Int) {f g : Nat → Int}
    (h : ∀ i ∈ xs, f i % m = g i % m) : total xs f % m = total xs g % m := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (f a + total xs f) % m = (g a + total xs g) % m
    rw [Int.add_emod, Int.add_emod (g a), h a (by simp), ih (fun i hi => h i (by simp [hi]))]

private theorem mul_emod_congr {a b c d m : Int} (hab : a % m = b % m)
    (hcd : c % m = d % m) : (a*c) % m = (b*d) % m := by
  rw [Int.mul_emod, Int.mul_emod b, hab, hcd]

private theorem power_wrap (B : Int) {n i d : Nat} (hi : i < n) (hd : d < n) :
    (B^(n-i) * B^((i+d)%n)) % (B^n-1) = B^d % (B^n-1) := by
  rw [← Int.pow_add]
  by_cases e : i+d < n
  · rw [Nat.mod_eq_of_lt e, show n-i+(i+d) = d+n by omega, Int.pow_add]
    have he : B^d * B^n = B^d + B^d * (B^n-1) := by simp [Int.mul_sub]; omega
    rw [he, Int.add_mul_emod_self_right]
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ i+d), Nat.mod_eq_of_lt (by omega)]
    congr 2
    omega

/-- Multiplying the forward and reversed signed rows evaluates their cyclic correlation
polynomial modulo the value of the period relation. -/
theorem correlation_product {n k : Nat} {pos neg : List Nat}
    (h : Supports n k pos neg) (B : Int) :
    ((List.range n).map (fun d => B^d * correlation n pos neg d)).sum % (B^n-1) =
    (sparseEval (fun i => B^i) pos neg * sparseEval (fun i => B^(n-i)) pos neg) % (B^n-1) := by
  let xs := List.range n
  let m := B^n-1
  let v := entry pos neg
  let f := fun i => B^i * v i
  let r := fun i => B^(n-i) * v i
  have expand (d : Nat) : B^d * correlation n pos neg d =
      total xs (fun i => B^d * (v i * v ((i+d)%n))) :=
    (total_scale _ _ _).symm
  have replaceTerm (i d : Nat) (hi : i ∈ xs) (hd : d ∈ xs) :
      (B^d * (v i * v ((i+d)%n))) % m = (r i * f ((i+d)%n)) % m := by
    have hw := (power_wrap B (List.mem_range.mp hi) (List.mem_range.mp hd)).symm
    have hm := mul_emod_congr hw (c := v i * v ((i+d)%n)) rfl
    simpa only [r, f, m, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using hm
  have inner (i : Nat) : total xs (fun d => r i * f ((i+d)%n)) = r i * total xs f := by
    rw [total_scale]
    exact congrArg (r i * ·) (cyclic_sum n i h.positive f)
  change total xs _ % m = _
  rw [total_congr (fun d _ => expand d), total_swap]
  calc
    _ = total xs (fun i => total xs (fun d => r i * f ((i+d)%n))) % m := by
      apply total_emod_congr
      intro i hi
      exact total_emod_congr xs m (fun d hd => replaceTerm i d hi hd)
    _ = total xs (fun i => total xs f * r i) % m := by
      apply congrArg (· % m)
      exact total_congr (fun i _ => (inner i).trans (Int.mul_comm ..))
    _ = _ := by
      rw [total_scale, dense_eval h, dense_eval h]

end CwCertify
