module

public import CubicAcuteSets.SevenOrbitMembership

@[expose] public section

namespace CubicAcuteSets

private def orbitSorted7 (xs : List Nat) : Prop :=
  List.Pairwise (fun a b : Nat => decide (a ≤ b) = true) xs

private def orbitRunsSorted7 (rs : List (List Nat)) : Prop :=
  ∀ run, run ∈ rs → orbitSorted7 run

private theorem orbitMergeF_eq_merge7 (fuel : Nat) (xs ys : List Nat)
    (hlen : xs.length + ys.length ≤ fuel) :
    orbitMergeF fuel xs ys = List.merge xs ys (fun a b => decide (a ≤ b)) := by
  induction fuel generalizing xs ys with
  | zero =>
    have hx : xs = [] := by cases xs <;> simp_all
    have hy : ys = [] := by cases ys <;> simp_all
    subst xs
    subst ys
    simp [orbitMergeF]
  | succ fuel ih =>
    cases xs with
    | nil => simp [orbitMergeF]
    | cons x xs =>
      cases ys with
      | nil => simp [orbitMergeF]
      | cons y ys =>
        simp only [List.length_cons] at hlen
        by_cases hxy : x ≤ y
        · have hr : xs.length + (y :: ys).length ≤ fuel := by
            simp only [List.length_cons]
            omega
          simp [orbitMergeF, hxy, ih xs (y :: ys) hr]
        · have hr : (x :: xs).length + ys.length ≤ fuel := by
            simp only [List.length_cons]
            omega
          simp [orbitMergeF, hxy, ih (x :: xs) ys hr]

private theorem orbitMergeF_sorted7 (xs ys : List Nat)
    (hx : orbitSorted7 xs) (hy : orbitSorted7 ys) :
    orbitSorted7 (orbitMergeF (xs.length + ys.length) xs ys) := by
  rw [orbitMergeF_eq_merge7 _ _ _ (Nat.le_refl _)]
  apply List.pairwise_merge
    (fun a b c hab hbc => by
      have hab' : a ≤ b := of_decide_eq_true hab
      have hbc' : b ≤ c := of_decide_eq_true hbc
      exact decide_eq_true_eq.mpr (Nat.le_trans hab' hbc'))
    (fun a b => by
      rcases Nat.le_total a b with h | h
      · simp [h]
      · simp [h])
    xs ys hx hy

private theorem orbitMergePassRunsSorted7 : ∀ rs,
    orbitRunsSorted7 rs → orbitRunsSorted7 (orbitMergePass rs)
  | [] => by simp [orbitRunsSorted7, orbitMergePass]
  | [a] => by
    intro h run hr
    simpa [orbitMergePass] using h run hr
  | a :: b :: rest => by
    intro h run hr
    simp only [orbitMergePass, List.mem_cons] at hr
    rcases hr with heq | hrest
    · subst run
      exact orbitMergeF_sorted7 a b (h a (by simp)) (h b (by simp))
    · exact orbitMergePassRunsSorted7 rest
        (by intro x hx; exact h x (by simp [hx])) run hrest
termination_by rs => rs.length
decreasing_by simp_wf; omega

private theorem orbitMergePass_length7 : ∀ rs,
    (orbitMergePass rs).length = (rs.length + 1) / 2
  | [] => by simp [orbitMergePass]
  | [a] => by simp [orbitMergePass]
  | a :: b :: rest => by
    simp only [orbitMergePass, List.length_cons]
    have hr := orbitMergePass_length7 rest
    omega
termination_by rs => rs.length
decreasing_by simp_wf; omega

private theorem orbitMergeAll_sorted7 : ∀ fuel rs,
    rs.length ≤ 2 ^ fuel → orbitRunsSorted7 rs → orbitSorted7 (orbitMergeAll fuel rs)
  | 0, rs, hlen, hs => by
    have hlen1 : rs.length ≤ 1 := by simpa using hlen
    cases rs with
    | nil => simp [orbitSorted7, orbitMergeAll]
    | cons a rest =>
      cases rest with
      | nil => simpa [orbitMergeAll, orbitSorted7] using hs a (by simp)
      | cons b rest => simp at hlen1
  | fuel + 1, rs, hlen, hs => by
    cases rs with
    | nil => simp [orbitSorted7, orbitMergeAll]
    | cons a rest =>
      cases rest with
      | nil => simpa [orbitMergeAll, orbitSorted7] using hs a (by simp)
      | cons b rest =>
        have hpass : orbitRunsSorted7 (orbitMergePass (a :: b :: rest)) :=
          orbitMergePassRunsSorted7 (a :: b :: rest) hs
        have hlenpass : (orbitMergePass (a :: b :: rest)).length ≤ 2 ^ fuel := by
          rw [orbitMergePass_length7]
          rw [Nat.div_le_iff_le_mul (by decide)]
          simp only [List.length_cons] at hlen
          rw [Nat.pow_succ] at hlen
          simp only [List.length_cons]
          omega
        have hrec := orbitMergeAll_sorted7 fuel
          (orbitMergePass (a :: b :: rest)) hlenpass hpass
        simpa [orbitMergeAll] using hrec
termination_by fuel _rs => fuel
decreasing_by omega

private theorem orbitPerms_length7 :
    (orbitPerms 7 (List.finRange 7)).length = 5040 := by decide +kernel

private def orbitRawCodes7 (xs : List Nat) : List (List Nat) :=
  (orbitPerms 7 (List.finRange 7)).map (fun p => [orbitCode7 p xs])

private theorem orbitRawCodes7_length (xs : List Nat) :
    (orbitRawCodes7 xs).length = 5040 := by
  simp [orbitRawCodes7, orbitPerms_length7]

private theorem orbitRawCodes7_sorted (xs : List Nat) :
    orbitRunsSorted7 (orbitRawCodes7 xs) := by
  intro run hr
  change run ∈ (orbitPerms 7 (List.finRange 7)).map (fun p => [orbitCode7 p xs]) at hr
  rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
  simp [orbitSorted7]

private theorem orbitMergeAll_raw_sorted7 (xs : List Nat) :
    orbitSorted7 (orbitMergeAll 13 (orbitRawCodes7 xs)) := by
  apply orbitMergeAll_sorted7
  · have hle : 5040 ≤ 2 ^ 13 := by decide
    rw [orbitRawCodes7_length]
    exact hle
  · exact orbitRawCodes7_sorted xs

private theorem eraseRepsLoopNodup7 : ∀ xs, ∀ a acc,
    orbitSorted7 (a :: xs) → acc.Nodup → (∀ x, x ∈ acc → x < a) →
    (List.eraseRepsBy.loop (fun x y : Nat => decide (x = y)) a xs acc).Nodup
  | [], a, acc, hs, hacc, hlt => by
      rw [List.eraseRepsBy.loop.eq_1]
      apply (List.reverse_perm (a :: acc)).nodup_iff.mpr
      apply List.nodup_cons.mpr
      constructor
      · intro hm
        exact (Nat.lt_irrefl a) (hlt a hm)
      · exact hacc
  | b :: xs, a, acc, hs, hacc, hlt => by
      have hpair := List.pairwise_cons.mp hs
      have habT : decide (a ≤ b) = true := hpair.1 b (by simp)
      have hab : a ≤ b := of_decide_eq_true habT
      have htail : orbitSorted7 (b :: xs) := hpair.2
      by_cases heq : a = b
      · subst b
        simp only [List.eraseRepsBy.loop.eq_2]
        exact eraseRepsLoopNodup7 xs a acc htail hacc hlt
      · have altb : a < b := Nat.lt_of_le_of_ne hab heq
        have hnot : a ∉ acc := by
          intro hm
          exact (Nat.lt_irrefl a) (hlt a hm)
        have hcons : (a :: acc).Nodup := List.nodup_cons.mpr ⟨hnot, hacc⟩
        have hlt' : ∀ x, x ∈ a :: acc → x < b := by
          intro x hx
          rcases List.mem_cons.mp hx with hexa | hxacc
          · subst x
            exact altb
          · exact Nat.lt_trans (hlt x hxacc) altb
        have hdec : decide (a = b) = false := decide_eq_false_iff_not.mpr heq
        rw [List.eraseRepsBy.loop.eq_2, hdec]
        exact eraseRepsLoopNodup7 xs b (a :: acc) htail hcons hlt'
termination_by xs => xs.length
decreasing_by simp_wf; simp [List.length_cons]

private theorem eraseReps_nodup_of_sorted7 : ∀ xs,
    orbitSorted7 xs → (List.eraseReps xs).Nodup
  | [], hs => by simp [List.eraseReps, List.eraseRepsBy]
  | a :: xs, hs => by
      change (List.eraseRepsBy (fun x y : Nat => decide (x = y)) (a :: xs)).Nodup
      rw [List.eraseRepsBy.eq_2]
      exact eraseRepsLoopNodup7 xs a [] hs (by simp) (by simp)

/-- The seven-dimensional orbit computation sorts the complete coordinate
permutation image before removing adjacent duplicates, so the resulting list
has no repeated codes. -/
theorem orbitCodes7_nodup (xs : List Nat) : (orbitCodes7 xs).Nodup := by
  unfold orbitCodes7
  apply eraseReps_nodup_of_sorted7
  exact orbitMergeAll_raw_sorted7 xs

/-- The direct coordinate-action code list also has no repeated elements. -/
theorem orbitDirectCodes7_nodup (xs : List Nat) : (orbitDirectCodes7 xs).Nodup := by
  rw [← orbitCodes7_eq_orbitDirectCodes7]
  exact orbitCodes7_nodup xs

end CubicAcuteSets

end
