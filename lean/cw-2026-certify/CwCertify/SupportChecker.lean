module

public import CwCertify.Definitions

@[expose] public section

namespace CwCertify

/-- Check strict increase using adjacent elements. -/
def increasing : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: xs => decide (x < y) && increasing (y :: xs)

theorem increasing_sound (xs : List Nat) (h : increasing xs = true) :
    xs.Pairwise (· < ·) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
      have htail := ih h.2
      apply List.pairwise_cons.mpr
      constructor
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact h.1
        · exact Nat.lt_trans h.1 ((List.pairwise_cons.mp htail).1 z hz)
      · exact htail

/-- Merge two lists with explicit fuel. It remains a permutation for any fuel. -/
def mergeSupport : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
      if x ≤ y then x :: mergeSupport fuel xs (y :: ys)
      else y :: mergeSupport fuel (x :: xs) ys

theorem mergeSupport_perm (fuel : Nat) (xs ys : List Nat) :
    (mergeSupport fuel xs ys).Perm (xs ++ ys) := by
  induction fuel generalizing xs ys with
  | zero => simp [mergeSupport]
  | succ fuel ih =>
    cases xs with
    | nil => simp [mergeSupport]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeSupport]
      | cons y ys =>
        simp only [mergeSupport]
        split
        · exact (ih xs (y :: ys)).cons x
        · exact ((ih (x :: xs) ys).cons y).trans List.perm_middle.symm

/-- Check bounds, uniqueness, disjointness, and weight of the supports. -/
def checkSupports (n k : Nat) (pos neg : List Nat) : Bool :=
  decide (0 < n) && pos.all (fun i => decide (i < n)) &&
    neg.all (fun i => decide (i < n)) &&
    (increasing (mergeSupport (pos.length + neg.length) pos neg) ||
      decide (pos ++ neg).Nodup) &&
    decide (pos.length + neg.length = k)

theorem checkSupports_sound {n k : Nat} {pos neg : List Nat}
    (h : checkSupports n k pos neg = true) : Supports n k pos neg := by
  simp only [checkSupports, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨hn, hp⟩, hm⟩, hi⟩, hw⟩
  have hnodup : (pos ++ neg).Nodup := by
    rcases (show increasing (mergeSupport (pos.length + neg.length) pos neg) = true ∨ (pos ++ neg).Nodup from by simpa only [Bool.or_eq_true, decide_eq_true_eq] using hi) with hsorted | hnodup
    · have hsorted := increasing_sound _ hsorted
      exact (mergeSupport_perm (pos.length + neg.length) pos neg).nodup_iff.mp
        (hsorted.imp (fun hlt => Nat.ne_of_lt hlt))
    · exact hnodup
  have hs := List.nodup_append.mp hnodup
  exact ⟨hn, hp, hm, hs.1, hs.2.1, (fun i hip hin => hs.2.2 i hip i hin rfl), hw⟩

/-- Test that no nontrivial divisor of n places the support in one residue class. -/
def checkProper (n : Nat) (pos neg : List Nat) : Bool :=
  decide (0 < n) && (List.range (n + 1)).all (fun d =>
    decide (¬(1 < d ∧ d ∣ n)) ||
      (pos ++ neg).any (fun i => decide (i % d ≠ (pos ++ neg).headD 0 % d)))

theorem checkProper_sound {n : Nat} {pos neg : List Nat}
    (h : checkProper n pos neg = true) : ProperSupport n pos neg := by
  simp only [checkProper, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hn, hall⟩ := h
  intro d hd hdiv r hclass
  have hdn : d ≤ n := Nat.le_of_dvd hn hdiv
  have ht := hall d (List.mem_range.mpr (by omega : d < n + 1))
  simp only [Bool.or_eq_true,
    List.any_eq_true, decide_eq_true_eq] at ht
  have hex : ∃ i ∈ pos ++ neg, i % d ≠ (pos ++ neg).headD 0 % d := by
    rcases ht with hbad | hex
    · exact False.elim (hbad ⟨hd, hdiv⟩)
    · exact hex
  obtain ⟨i, hi, hne⟩ := hex
  have hs : pos ++ neg ≠ [] := by
    intro he
    simp [he] at hi
  have hhead : (pos ++ neg).headD 0 ∈ pos ++ neg := by
    cases hlist : pos ++ neg with
    | nil => exact False.elim (hs hlist)
    | cons a l => simp
  exact hne ((hclass i hi).trans (hclass _ hhead).symm)

end CwCertify
