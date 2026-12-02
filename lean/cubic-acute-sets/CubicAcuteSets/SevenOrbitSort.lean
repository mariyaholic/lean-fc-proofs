module

public import CubicAcuteSets.SevenClassification

@[expose] public section

namespace CubicAcuteSets

/-- A fuel-bounded merge used by the finite S₇ orbit-code computation. -/
def orbitMergeF : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | k + 1, x :: xs, y :: ys =>
      if x ≤ y then x :: orbitMergeF k xs (y :: ys)
      else y :: orbitMergeF k (x :: xs) ys

private theorem orbitMergeHeadMove (a : Nat) (xs ys : List Nat) :
    (a :: (xs ++ ys)).Perm (xs ++ a :: ys) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      change (a :: x :: (xs ++ ys)).Perm (x :: (xs ++ a :: ys))
      exact (List.Perm.swap x a (xs ++ ys)).trans
        (List.Perm.cons x (by simpa [List.cons_append] using ih))

/-- With enough fuel, `orbitMergeF` preserves every input entry, including repeats. -/
theorem orbitMergeF_perm (fuel : Nat) (xs ys : List Nat)
    (hlen : xs.length + ys.length ≤ fuel) :
    (orbitMergeF fuel xs ys).Perm (xs ++ ys) := by
  induction fuel generalizing xs ys with
  | zero =>
      have h0 : xs = [] := by cases xs <;> simp_all
      have h1 : ys = [] := by cases ys <;> simp_all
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
          · simp only [orbitMergeF, hxy]
            have hrec : xs.length + (y :: ys).length ≤ fuel := by
              simp only [List.length_cons]
              omega
            exact (ih xs (y :: ys) hrec).cons x
          · simp only [orbitMergeF, hxy]
            have hrec : (x :: xs).length + ys.length ≤ fuel := by
              simp only [List.length_cons]
              omega
            exact ((ih (x :: xs) ys hrec).cons y).trans
              (orbitMergeHeadMove y (x :: xs) ys)

/-- One pass merges adjacent sorted runs; this lemma records its multiset semantics. -/
def orbitMergePass : List (List Nat) → List (List Nat)
  | a :: b :: rest => orbitMergeF (a.length + b.length) a b :: orbitMergePass rest
  | xs => xs

theorem orbitMergePass_flat_perm : ∀ xs,
    (orbitMergePass xs).flatten.Perm xs.flatten
  | [] => by simp [orbitMergePass]
  | [a] => by simp [orbitMergePass]
  | a :: b :: rest => by
      simp only [orbitMergePass, List.flatten_cons]
      have hm : (orbitMergeF (a.length + b.length) a b).Perm (a ++ b) :=
        orbitMergeF_perm _ _ _ (Nat.le_refl _)
      have hr := orbitMergePass_flat_perm rest
      simpa [List.append_assoc] using hm.append hr

/-- Repeated merge passes preserve the flattened input list up to permutation. -/
def orbitMergeAll : Nat → List (List Nat) → List Nat
  | 0, xs => xs.flatten
  | _ + 1, [] => []
  | _ + 1, [xs] => xs
  | k + 1, xs => orbitMergeAll k (orbitMergePass xs)

theorem orbitMergeAll_perm (fuel : Nat) (xs : List (List Nat)) :
    (orbitMergeAll fuel xs).Perm xs.flatten := by
  induction fuel generalizing xs with
  | zero => simp [orbitMergeAll]
  | succ fuel ih =>
      cases xs with
      | nil => simp [orbitMergeAll]
      | cons a rest =>
        cases rest with
        | nil => simp [orbitMergeAll]
        | cons b rest =>
          simp only [orbitMergeAll]
          exact (ih (orbitMergePass (a :: b :: rest))).trans
            (orbitMergePass_flat_perm (a :: b :: rest))

/-- Enumerate ordered choices without replacement from an available coordinate list. -/
def orbitPerms : Nat → List (Fin 7) → List (List (Fin 7))
  | 0, _ => [[]]
  | k + 1, avail => avail.flatMap fun a =>
      (orbitPerms k (avail.filter (fun b => b != a))).map (fun xs => a :: xs)
termination_by structural k _ => k

/-- Removing one known member from a nodup list, then placing it at the front,
    preserves the list up to permutation. -/
private theorem cons_filter_ne_perm {α : Type} [DecidableEq α] (b : α) :
    ∀ (avail : List α), avail.Nodup → b ∈ avail →
      (b :: avail.filter (fun x => x != b)).Perm avail := by
  intro avail
  induction avail with
  | nil => intro hn hm; simp at hm
  | cons a as ih =>
      intro hn hb
      by_cases hab : a = b
      · subst b
        have hnot : a ∉ as := (List.nodup_cons.mp hn).1
        have hfilter : as.filter (fun x => x != a) = as := by
          apply List.filter_eq_self.mpr
          intro x hx
          simp only [bne_iff_ne]
          intro heq
          exact hnot (heq ▸ hx)
        simp [hfilter]
      · have hmem : b ∈ as := by
          rcases List.mem_cons.mp hb with heq | hm
          · exact False.elim (hab heq.symm)
          · exact hm
        have hnd : as.Nodup := (List.nodup_cons.mp hn).2
        have htail := ih hnd hmem
        have hleft : (b :: (a :: (as.filter (fun x => x != b)))).Perm
            (a :: b :: (as.filter (fun x => x != b))) :=
          List.Perm.swap a b (as.filter (fun x => x != b))
        have hright : (a :: b :: (as.filter (fun x => x != b))).Perm (a :: as) := by
          exact List.Perm.cons a htail
        simpa [List.filter_cons, hab] using hleft.trans hright

/-- Every generated tuple is a permutation of the original available list when
    its requested length equals that list's length. -/
theorem orbitPerms_perm_of_length (k : Nat) : ∀ (avail : List (Fin 7)),
    avail.Nodup → avail.length = k → ∀ p, p ∈ orbitPerms k avail → p.Perm avail := by
  induction k with
  | zero =>
      intro avail hnd hlen p hp
      cases avail with
      | nil =>
          change p ∈ ([[]] : List (List (Fin 7))) at hp
          simp only [List.mem_singleton] at hp
          subst p
          simp
      | cons a as => simp at hlen
  | succ k ih =>
      intro avail hnd hlen p hp
      cases avail with
      | nil => simp at hlen
      | cons a as =>
        change p ∈ (a :: as).flatMap (fun b =>
          (orbitPerms k ((a :: as).filter (fun x => x != b))).map (fun xs => b :: xs)) at hp
        rcases List.mem_flatMap.mp hp with ⟨b, hb, hmap⟩
        rcases List.mem_map.mp hmap with ⟨tail, htail, heq⟩
        subst p
        have hremNodup : ((a :: as).filter (fun x => x != b)).Nodup :=
          (List.filter_sublist).nodup hnd
        have hsplit := cons_filter_ne_perm b (a :: as) hnd hb
        have hremLength : ((a :: as).filter (fun x => x != b)).length = k := by
          have heqLen := hsplit.length_eq
          simp only [List.length_cons] at heqLen
          have havailLen := hlen
          simp only [List.length_cons] at havailLen
          omega
        have htailPerm := ih _ hremNodup hremLength tail htail
        exact (htailPerm.cons b).trans hsplit

/-- Conversely, all orderings of a nodup availability list occur in the
    generated tuple list. -/
theorem orbitPerms_complete_of_perm (k : Nat) :
    ∀ (avail p : List (Fin 7)), avail.Nodup → avail.length = k →
      p.Perm avail → p ∈ orbitPerms k avail := by
  induction k with
  | zero =>
      intro avail p hnd hlen hp
      cases avail with
      | nil =>
          have hpLen := hp.length_eq
          simp at hpLen
          subst p
          simp [orbitPerms]
      | cons a as => simp at hlen
  | succ k ih =>
      intro avail p hnd hlen hp
      cases p with
      | nil =>
          have hpLen := hp.length_eq
          simp at hpLen
          omega
      | cons b tail =>
        have hb : b ∈ avail := hp.mem_iff.mp (by simp)
        have hsplit := cons_filter_ne_perm b avail hnd hb
        have htailPerm : tail.Perm (avail.filter (fun x => x != b)) :=
          (hp.trans hsplit.symm).cons_inv
        have hremNodup : (avail.filter (fun x => x != b)).Nodup :=
          (List.filter_sublist).nodup hnd
        have hremLength : (avail.filter (fun x => x != b)).length = k := by
          have heqLen := hsplit.length_eq
          simp only [List.length_cons] at heqLen
          omega
        have htailMem := ih _ _ hremNodup hremLength htailPerm
        change b :: tail ∈ avail.flatMap (fun a =>
          (orbitPerms k (avail.filter (fun x => x != a))).map (fun xs => a :: xs))
        apply List.mem_flatMap.mpr
        refine ⟨b, hb, ?_⟩
        apply List.mem_map.mpr
        exact ⟨tail, htailMem, rfl⟩

/-- Turn a list permutation of `Fin 7` into the corresponding coordinate
    permutation by lookup and `idxOf`. -/
noncomputable def coordPermOfTuple (p : List (Fin 7))
    (hp : p.Perm (List.finRange 7)) : CoordPerm 7 where
  toFun i := p.getD i.val 0
  invFun j := ⟨p.idxOf j, by
    have hmem : j ∈ p := hp.mem_iff.mpr (List.mem_finRange j)
    have hidx : p.idxOf j < p.length := (List.idxOf_lt_length_iff).2 hmem
    simpa [hp.length_eq] using hidx⟩
  left_inv i := by
    apply Fin.ext
    have hi : i.val < p.length := by simp [hp.length_eq]
    have hnodup : p.Nodup := hp.symm.nodup (List.nodup_finRange 7)
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.Nodup.idxOf_getElem hnodup i.val hi]
  right_inv j := by
    apply Fin.ext
    have hmem : j ∈ p := hp.mem_iff.mpr (List.mem_finRange j)
    have hidx : p.idxOf j < p.length := (List.idxOf_lt_length_iff).2 hmem
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx,
      List.getElem_idxOf hidx]

end CubicAcuteSets

end
