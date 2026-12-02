module

public import AmeMdsCertify.CodeAlgebra
public import AmeMdsCertify.MinorChecker

@[expose] public section

namespace AmeMdsCertify

/-- Every square submatrix of the parity block has trivial left kernel. -/
def MinorKernels {p k : Nat} [NeZero p] (d : Fin p)
    (A : Fin k → Fin k → Elt p) : Prop :=
  ∀ (r c : List (Fin k)), r.Sublist (List.finRange k) → c.Sublist (List.finRange k) →
    r.length = c.length → ∀ (u : Fin k → Elt p),
    (∀ j ∈ c, sumOver r (fun i => mul d (u i) (A i j)) = 0) → ∀ i ∈ r, u i = 0

theorem mem_selections_of_sublist {α : Type} {r xs : List α} (h : r.Sublist xs) :
    r ∈ selections r.length xs := by
  induction h with
  | slnil => simp [selections]
  | cons a h ih =>
    cases rlen : List.length _ with
    | zero => simp_all [selections]
    | succ n => simp [selections, ← rlen, ih]
  | cons_cons a h ih =>
    simp [selections, List.mem_map, ih]

theorem weight_partition {F : Type} [Zero F] [DecidableEq F] {n : Nat}
    (w : Fin n → F) :
    n = ((List.finRange n).filter (fun i => decide (w i = 0))).length + hammingWeight w := by
  have h := List.length_eq_countP_add_countP (fun i => decide (w i = 0)) (l := List.finRange n)
  simpa [List.countP_eq_length_filter, hammingWeight] using h

theorem weight_split {F : Type} [Zero F] [DecidableEq F] {k n : Nat}
    (w : Fin (k+n) → F) :
    hammingWeight w = hammingWeight (fun i => w (Fin.castAdd n i)) +
      hammingWeight (fun i => w (Fin.natAdd k i)) := by
  have h : List.finRange (k+n) = (List.finRange k).map (Fin.castAdd n) ++
      (List.finRange n).map (Fin.natAdd k) := by
    unfold List.finRange
    rw [List.ofFn_add]
    simp [List.map_ofFn, Function.comp_def, Fin.castAdd, Fin.castLE]
  simp [hammingWeight, h, List.filter_map, Function.comp_def]

theorem support_sum {p : Nat} [NeZero p] {α : Type} (d : Fin p)
    (xs : List α) (u v : α → Elt p) :
    sumOver (xs.filter (fun i => decide (u i ≠ 0))) (fun i => mul d (u i) (v i)) =
      sumOver xs (fun i => mul d (u i) (v i)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : u a = 0
    · simp only [List.filter_cons, ha, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ite_false]
      rw [ih]
      change _ = mul d (u a) (v a) + _
      rw [ha, field_zero_mul]
      exact (add_comm ..).trans (add_zero _) |>.symm
    · simp only [List.filter_cons, decide_eq_true ha, ite_true]
      exact congrArg (fun x => mul d (u a) (v a) + x) ih

/-- A word of weight at most k would have at least as many vanishing parity
coordinates as nonzero message coordinates. They give a singular square minor. -/
theorem minorKernels_mds {p k : Nat} [NeZero p] (d : Fin p)
    (A : Fin k → Fin k → Elt p) (h : MinorKernels d A) :
    IsMDS (encodeMatrix (mul d) (systematic A)) := by
  intro u hu
  let w := encodeMatrix (mul d) (systematic A) u
  let r := (List.finRange k).filter fun i => decide (u i ≠ 0)
  let z := (List.finRange k).filter fun j => decide (w (Fin.natAdd k j) = 0)
  have hsplit := weight_split w
  have hl : (fun i => w (Fin.castAdd k i)) = u := funext (encode_systematic_left d A u)
  rw [hl] at hsplit
  have hz := weight_partition (fun j => w (Fin.natAdd k j))
  change k = z.length + _ at hz
  change hammingWeight w = r.length + _ at hsplit
  change k+k-k+1 ≤ hammingWeight w
  apply Classical.byContradiction
  intro hsmall
  have hlen : r.length ≤ z.length := by omega
  let c := z.take r.length
  have hrc : r.length = c.length := by simp [c, Nat.min_eq_left hlen]
  have hk := h r c List.filter_sublist ((List.take_sublist ..).trans List.filter_sublist) hrc u
  apply hu
  funext i
  by_cases hi : u i = 0
  · exact hi
  · apply hk _ i (List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hi⟩)
    intro j hj
    have hj' := of_decide_eq_true (List.mem_filter.mp ((List.take_sublist _ z).subset hj)).2
    rw [support_sum, sumOver_eq_encodeMatrix]
    change _ = 0
    simpa only [w, encodeMatrix, systematic, Fin.addCases_right] using hj'

/-- A linear MDS encoder separates messages on every k-coordinate restriction. -/
theorem mds_informationSets {p k n : Nat} [NeZero p] (d : Fin p)
    (G : Fin k → Fin n → Elt p) (hmds : IsMDS (encodeMatrix (mul d) G)) :
    InformationSets (encodeMatrix (mul d) G) := by
  intro s u v he
  let t := fun i => u i + -v i
  let w := encodeMatrix (mul d) G t
  have hz (i : Fin k) : w (s.val i) = 0 := by
    have h := congrFun he i
    change encodeMatrix (mul d) G u (s.val i) = encodeMatrix (mul d) G v (s.val i) at h
    simp only [w, t, encode_add, encode_neg, h]
    exact add_neg _
  have hn : ((List.finRange k).map s.val).Nodup :=
    (List.nodup_finRange k).map _ (fun _ _ hne hEq => hne (s.property hEq))
  have hs : ((List.finRange k).map s.val) ⊆
      ((List.finRange n).filter (fun j => decide (w j = 0))) := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
    exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (hz _)⟩
  have hlen := hn.length_le_of_subset hs
  simp only [List.length_map, List.length_finRange] at hlen
  have hw := weight_partition w
  have ht : t = (fun _ => 0) := by
    apply Classical.byContradiction
    intro ht
    have bound := hmds t ht
    change n-k+1 ≤ hammingWeight w at bound
    omega
  funext i
  have h := congrFun ht i
  change add (u i) (neg (v i)) = zero p at h
  apply Prod.ext
  · have hr := congrArg Prod.fst h
    change (u i).1 + -(v i).1 = 0 at hr
    grind
  · have hr := congrArg Prod.snd h
    change (u i).2 + -(v i).2 = 0 at hr
    grind

end AmeMdsCertify
