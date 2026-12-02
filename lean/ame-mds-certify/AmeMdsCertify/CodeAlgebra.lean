module

public import AmeMdsCertify.HermitianMDS

@[expose] public section

namespace AmeMdsCertify

variable {p : Nat} [NeZero p]

theorem field_mul_zero (d : Fin p) (x : Elt p) : mul d x 0 = 0 := by
  change mul d x (zero p) = zero p
  apply Prod.ext <;> simp [mul, zero, Fin.mul_zero, Fin.add_zero]

theorem field_zero_mul (d : Fin p) (x : Elt p) : mul d 0 x = 0 := by
  rw [mul_comm, field_mul_zero]

omit [NeZero p] in
private theorem add_interchange (a b c e : Elt p) :
    (a + b) + (c + e) = (a + c) + (b + e) := by
  change add (add a b) (add c e) = add (add a c) (add b e)
  rw [add_assoc, ← add_assoc b c, add_comm b c, add_assoc, ← add_assoc]

/-- Finite sums in the coordinate representation of the field. -/
abbrev fieldSum {n : Nat} (f : Fin n → Elt p) := (List.ofFn f).sum

private theorem sum_succ {n : Nat} (f : Fin (n+1) → Elt p) :
    fieldSum f = f 0 + fieldSum (fun i => f i.succ) := by
  simp [fieldSum, List.ofFn_succ]

private theorem plus_zero (a : Elt p) : a + 0 = a := add_zero a
private theorem zero_plus (a : Elt p) : 0 + a = a := (add_comm ..).trans (add_zero _)

theorem fieldSum_zero (n : Nat) : fieldSum (fun _ : Fin n => (0 : Elt p)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [sum_succ, zero_plus] using ih

theorem fieldSum_add {n : Nat} (f g : Fin n → Elt p) :
    fieldSum (fun i => f i + g i) = fieldSum f + fieldSum g := by
  induction n with
  | zero => exact (plus_zero _).symm
  | succ n ih =>
    simp only [sum_succ]
    rw [ih (fun i => f i.succ) (fun i => g i.succ), add_interchange]

theorem fieldSum_scale (d : Fin p) {n : Nat} (c : Elt p) (f : Fin n → Elt p) :
    fieldSum (fun i => mul d c (f i)) = mul d c (fieldSum f) := by
  induction n with
  | zero => exact (field_mul_zero ..).symm
  | succ n ih =>
    simp only [sum_succ]
    rw [ih (fun i => f i.succ)]
    exact (mul_add ..).symm

theorem fieldSum_comm {m n : Nat} (f : Fin m → Fin n → Elt p) :
    fieldSum (fun i => fieldSum (f i)) = fieldSum (fun j => fieldSum (fun i => f i j)) := by
  induction m with
  | zero => exact (fieldSum_zero n).symm
  | succ m ih =>
    simp only [sum_succ]
    rw [fieldSum_add, ← ih (fun i => f i.succ)]

theorem fieldSum_delta {n : Nat} (f : Fin n → Elt p) (i : Fin n) :
    fieldSum (fun j => if j = i then f j else 0) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun t => ?_) i
    · simp only [sum_succ, ite_true, Fin.succ_ne_zero,
        ite_false, fieldSum_zero, plus_zero]
    · simp only [sum_succ, Ne.symm (Fin.succ_ne_zero _),
        ite_false, Fin.succ_inj, zero_plus]
      exact ih (fun j => f j.succ) t

theorem encode_zero {k n : Nat} (d : Fin p) (G : Fin k → Fin n → Elt p) :
    encodeMatrix (mul d) G (fun _ => 0) = (fun _ => 0) := by
  funext j
  simp only [encodeMatrix, field_zero_mul, fieldSum_zero]

theorem encode_add {k n : Nat} (d : Fin p) (G : Fin k → Fin n → Elt p)
    (u v : Fin k → Elt p) :
    encodeMatrix (mul d) G (fun i => u i + v i) =
      fun j => encodeMatrix (mul d) G u j + encodeMatrix (mul d) G v j := by
  funext j
  unfold encodeMatrix
  change fieldSum (fun i => mul d (add (u i) (v i)) (G i j)) = _
  simp only [add_mul]
  exact fieldSum_add _ _

theorem encode_scale {k n : Nat} (d : Fin p) (G : Fin k → Fin n → Elt p)
    (c : Elt p) (u : Fin k → Elt p) :
    encodeMatrix (mul d) G (fun i => mul d c (u i)) =
      fun j => mul d c (encodeMatrix (mul d) G u j) := by
  funext j
  simp only [encodeMatrix, mul_assoc, fieldSum_scale]

theorem encode_neg {k n : Nat} (d : Fin p) (G : Fin k → Fin n → Elt p)
    (u : Fin k → Elt p) :
    encodeMatrix (mul d) G (fun i => -u i) = fun j => -encodeMatrix (mul d) G u j := by
  funext j
  apply (elt_add_eq_zero_iff ..).mp
  rw [← congrFun (encode_add d G u (fun i => -u i)) j]
  change encodeMatrix (mul d) G (fun i => add (u i) (neg (u i))) j = 0
  simp only [add_neg]
  exact congrFun (encode_zero d G) j

theorem encode_systematic_left {k : Nat} (d : Fin p) (A : Fin k → Fin k → Elt p)
    (u : Fin k → Elt p) (i : Fin k) :
    encodeMatrix (mul d) (systematic A) u (Fin.castAdd k i) = u i := by
  have h1 (x : Elt p) : mul d x 1 = x := mul_one ..
  simp only [encodeMatrix, systematic, Fin.addCases_left, apply_ite, h1, field_mul_zero]
  exact fieldSum_delta u i

theorem conj_sum {n : Nat} (f : Fin n → Elt p) :
    conj (fieldSum f) = fieldSum (fun j => conj (f j)) := by
  have hadd (a b : Elt p) : conj (a + b) = conj a + conj b := by
    change conj (add a b) = add (conj a) (conj b)
    apply Prod.ext <;> simp [conj, add] <;> grind
  induction n with
  | zero => exact conj_zero
  | succ n ih =>
    simp only [sum_succ, hadd, ih (fun j => f j.succ)]

theorem conj_mul (d : Fin p) (x y : Elt p) :
    conj (mul d x y) = mul d (conj x) (conj y) := by
  apply Prod.ext <;> simp [conj, mul] <;> grind

theorem inner_sum_left {k n : Nat} (d : Fin p)
    (G : Fin k → Fin n → Elt p) (u : Fin k → Elt p) (w : Fin n → Elt p) :
    hermitianProduct (mul d) conj (encodeMatrix (mul d) G u) w =
      fieldSum (fun i => mul d (u i) (hermitianProduct (mul d) conj (G i) w)) := by
  change fieldSum (fun j => mul d (fieldSum (fun i => mul d (u i) (G i j))) (conj (w j))) =
    fieldSum (fun i => mul d (u i) (fieldSum (fun j => mul d (G i j) (conj (w j)))))
  have hs (a : Fin k → Elt p) (b : Elt p) :
      mul d (fieldSum a) b = fieldSum (fun i => mul d (a i) b) := by
    rw [mul_comm, ← fieldSum_scale]
    exact congrArg fieldSum (funext fun _ => mul_comm ..)
  simp only [hs, mul_assoc, ← fieldSum_scale]
  exact fieldSum_comm _

private theorem inner_sum_right {k n : Nat} (d : Fin p)
    (w : Fin n → Elt p) (G : Fin k → Fin n → Elt p) (v : Fin k → Elt p) :
    hermitianProduct (mul d) conj w (encodeMatrix (mul d) G v) =
      fieldSum (fun i => mul d (conj (v i)) (hermitianProduct (mul d) conj w (G i))) := by
  change fieldSum (fun j => mul d (w j) (conj (fieldSum (fun i => mul d (v i) (G i j))))) =
    fieldSum (fun i => mul d (conj (v i)) (fieldSum (fun j => mul d (w j) (conj (G i j)))))
  have swap (a b c : Elt p) : mul d a (mul d b c) = mul d b (mul d a c) := by
    rw [← mul_assoc, mul_comm d a, mul_assoc]
  simp only [conj_sum, conj_mul, ← fieldSum_scale]
  calc
    _ = fieldSum (fun j => fieldSum (fun i => mul d (conj (v i)) (mul d (w j) (conj (G i j))))) :=
      congrArg fieldSum (funext fun _ => congrArg fieldSum (funext fun _ => swap ..))
    _ = _ := fieldSum_comm _

/-- Orthogonality of every generator pair gives orthogonality of all codewords. -/
theorem encoded_orthogonal {k n : Nat} (d : Fin p) (G : Fin k → Fin n → Elt p)
    (hrows : ∀ i j, hermitianProduct (mul d) conj (G i) (G j) = 0)
    (u v : Fin k → Elt p) :
    hermitianProduct (mul d) conj (encodeMatrix (mul d) G u) (encodeMatrix (mul d) G v) = 0 := by
  rw [inner_sum_left]
  simp only [inner_sum_right, hrows, field_mul_zero, fieldSum_zero]

private theorem nodup_cover {α : Type} (xs : List α) :
    ∃ ys : List α, ys.Nodup ∧ xs ⊆ ys := by
  induction xs with
  | nil => exact ⟨[], List.nodup_nil, fun _ h => h⟩
  | cons a xs ih =>
    obtain ⟨ys, hn, hs⟩ := ih
    by_cases ha : a ∈ ys
    · exact ⟨ys, hn, List.cons_subset.mpr ⟨ha, hs⟩⟩
    · exact ⟨a :: ys, List.nodup_cons.mpr ⟨ha, hn⟩, List.cons_subset_cons _ hs⟩

/-- The finite message space has a duplicate-free exhaustive enumeration.
The proof never materializes this list during certificate checking. -/
theorem message_enumeration (p k : Nat) :
    ∃ xs : List (Fin k → Elt p), xs.Nodup ∧ ∀ u, u ∈ xs := by
  induction k with
  | zero =>
    refine ⟨[Fin.elim0], by simp, fun u => ?_⟩
    exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ k ih =>
    obtain ⟨xs, _, hx⟩ := ih
    let ys := (List.finRange p).flatMap fun a => (List.finRange p).flatMap fun b =>
      xs.map fun u => Fin.cases (motive := fun _ => Elt p) (a,b) u
    obtain ⟨zs, hn, hs⟩ := nodup_cover ys
    refine ⟨zs, hn, fun u => hs ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨(u 0).1, List.mem_finRange _, List.mem_flatMap.mpr ?_⟩
    refine ⟨(u 0).2, List.mem_finRange _, List.mem_map.mpr ?_⟩
    refine ⟨fun i => u i.succ, hx _, funext ?_⟩
    exact Fin.cases rfl (fun _ => rfl)

end AmeMdsCertify
