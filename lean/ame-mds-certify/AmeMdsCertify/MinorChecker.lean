module

public import AmeMdsCertify.HermitianMDS

@[expose] public section

namespace AmeMdsCertify

/-- A finite sum indexed by a list. -/
def sumOver {p : Nat} [NeZero p] {α : Type} (xs : List α) (f : α → Elt p) : Elt p :=
  (xs.map f).sum

theorem sumOver_add {p : Nat} [NeZero p] {α : Type} (xs : List α)
    (f g : α → Elt p) : sumOver xs (fun i => add (f i) (g i)) =
      add (sumOver xs f) (sumOver xs g) := by
  induction xs with
  | nil =>
    change zero p = add (zero p) (zero p)
    exact (add_zero (zero p)).symm
  | cons a xs ih =>
    simp only [sumOver, List.map_cons, List.sum_cons] at *
    change add (add (f a) (g a)) _ = add (add (f a) _) (add (g a) _)
    rw [ih]
    rw [add_assoc, ← add_assoc (g a), add_comm (g a), add_assoc, ← add_assoc (f a)]

theorem sumOver_mul_left {p : Nat} [NeZero p] {α : Type} (d : Fin p)
    (xs : List α) (x : Elt p) (f : α → Elt p) :
    mul d x (sumOver xs f) = sumOver xs (fun i => mul d x (f i)) := by
  induction xs with
  | nil =>
    change mul d x (zero p) = zero p
    cases x with
    | mk a b => simp [mul, zero, Fin.mul_zero, Fin.add_zero]
  | cons a xs ih =>
    simp only [sumOver, List.map_cons, List.sum_cons] at *
    change mul d x (add (f a) _) = add (mul d x (f a)) _
    rw [mul_add, ih]

theorem sumOver_mul_right {p : Nat} [NeZero p] {α : Type} (d : Fin p)
    (xs : List α) (x : Elt p) (f : α → Elt p) :
    mul d (sumOver xs f) x = sumOver xs (fun i => mul d (f i) x) := by
  simp only [mul_comm d, sumOver_mul_left]

theorem sumOver_swap {p : Nat} [NeZero p] {α β : Type} (xs : List α) (ys : List β)
    (f : α → β → Elt p) :
    sumOver xs (fun i => sumOver ys (fun j => f i j)) =
      sumOver ys (fun j => sumOver xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    have hz : ∀ ys : List β, sumOver ys (fun _ => zero p) = zero p := by
      intro ys
      induction ys with
      | nil => rfl
      | cons b ys ih =>
        change add (zero p) (sumOver ys (fun _ => zero p)) = zero p
        rw [ih, add_zero]
    exact (hz ys).symm
  | cons a xs ih =>
    change add (sumOver ys (f a)) (sumOver xs (fun i => sumOver ys (f i))) =
      sumOver ys (fun j => add (f a j) (sumOver xs (fun i => f i j)))
    rw [sumOver_add, ih]

/-- Checks a proposed right inverse for a square matrix. -/
def inverseCheck {p n : Nat} [NeZero p] (d : Fin p)
    (M W : Fin n → Fin n → Elt p) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    decide (sumOver (List.finRange n) (fun t => mul d (M i t) (W t j)) =
      if i = j then one p else zero p)


theorem sumOver_zero {p : Nat} [NeZero p] {α : Type} (xs : List α) :
    sumOver xs (fun _ => zero p) = zero p := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change add (zero p) (sumOver xs (fun _ => zero p)) = zero p
    rw [ih, add_zero]

theorem sumOver_congr {p : Nat} [NeZero p] {α : Type} (xs : List α)
    (f g : α → Elt p) (h : ∀ i ∈ xs, f i = g i) : sumOver xs f = sumOver xs g := by
  unfold sumOver
  congr 1
  exact List.map_congr_left h

theorem sumOver_single {p : Nat} [NeZero p] {α : Type} [DecidableEq α]
    (xs : List α) (hn : xs.Nodup) (t : α) (ht : t ∈ xs) (u : α → Elt p) :
    sumOver xs (fun i => if i = t then u i else zero p) = u t := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    have hn' := List.nodup_cons.mp hn
    have hm := List.mem_cons.mp ht
    change add (if a = t then u a else zero p)
      (sumOver xs (fun i => if i = t then u i else zero p)) = u t
    cases hm with
    | inl h =>
      subst a
      have hz : sumOver xs (fun i => if i = t then u i else zero p) = zero p := by
        rw [sumOver_congr xs _ (fun _ => zero p) (by
          intro i hi
          have : i ≠ t := by
            intro he
            subst i
            exact hn'.1 hi
          simp [this])]
        exact sumOver_zero xs
      simp only [ite_true, hz, add_zero]
    | inr h =>
      have hne : a ≠ t := by
        intro he
        subst a
        exact hn'.1 h
      rw [if_neg hne, ih hn'.2 h, add_comm, add_zero]

/-- A checked inverse certifies that the matrix has trivial left kernel. -/
theorem inverseCheck_sound {p n : Nat} [NeZero p] (d : Fin p)
    (M W : Fin n → Fin n → Elt p) (hcheck : inverseCheck d M W = true)
    (u : Fin n → Elt p)
    (hk : ∀ j, sumOver (List.finRange n) (fun i => mul d (u i) (M i j)) = zero p) :
    ∀ i, u i = zero p := by
  intro t
  have hinv : ∀ i j, sumOver (List.finRange n) (fun x => mul d (M i x) (W x j)) =
      if i = j then one p else zero p := by
    intro i j
    apply of_decide_eq_true
    exact List.all_eq_true.mp (List.all_eq_true.mp hcheck i (List.mem_finRange i)) j (List.mem_finRange j)
  have hmulzero : ∀ x : Elt p, mul d x (zero p) = zero p := by
    intro x
    cases x with
    | mk a b => simp [mul, zero, Fin.mul_zero, Fin.add_zero]
  have hs : sumOver (List.finRange n) (fun i => mul d (u i)
      (sumOver (List.finRange n) (fun j => mul d (M i j) (W j t)))) = zero p := by
    calc
      _ = sumOver (List.finRange n) (fun i => sumOver (List.finRange n)
          (fun j => mul d (mul d (u i) (M i j)) (W j t))) := by
            apply sumOver_congr
            intro i hi
            rw [sumOver_mul_left]
            apply sumOver_congr
            intro j hj
            exact (mul_assoc d _ _ _).symm
      _ = sumOver (List.finRange n) (fun j => sumOver (List.finRange n)
          (fun i => mul d (mul d (u i) (M i j)) (W j t))) := sumOver_swap _ _ _
      _ = sumOver (List.finRange n) (fun j => mul d
          (sumOver (List.finRange n) (fun i => mul d (u i) (M i j))) (W j t)) := by
            apply sumOver_congr
            intro j hj
            exact (sumOver_mul_right d _ _ _).symm
      _ = sumOver (List.finRange n) (fun _ => zero p) := by
            apply sumOver_congr
            intro j hj
            rw [hk j, mul_comm, hmulzero]
      _ = zero p := sumOver_zero _
  have heq : sumOver (List.finRange n) (fun i => mul d (u i)
      (sumOver (List.finRange n) (fun j => mul d (M i j) (W j t)))) = u t := by
    calc
      _ = sumOver (List.finRange n) (fun i => if i = t then u i else zero p) := by
        apply sumOver_congr
        intro i hi
        rw [hinv]
        split
        · exact mul_one d (u i)
        · exact hmulzero (u i)
      _ = u t := sumOver_single _ (List.nodup_finRange n) t (List.mem_finRange t) u
  exact heq.symm.trans hs

/-- The checker's sum is the matrix encoder's coordinate sum. -/
theorem sumOver_eq_encodeMatrix {p k n : Nat} [NeZero p] (d : Fin p)
    (G : Fin k → Fin n → Elt p) (u : Fin k → Elt p) (j : Fin n) :
    sumOver (List.finRange k) (fun i => mul d (u i) (G i j)) =
      encodeMatrix (mul d) G u j := by
  simp [sumOver, encodeMatrix, List.finRange, List.map_ofFn, Function.comp_def]

end AmeMdsCertify
