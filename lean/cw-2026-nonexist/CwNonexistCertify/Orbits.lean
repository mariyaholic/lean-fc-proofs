module

public import CwNonexistCertify.BitmaskDP
public import CwNonexistCertify.Basic

@[expose] public section

namespace CwNonexistCertify

/-- The first `length` points in the forward orbit of `start`. -/
def orbitWalk {α : Type} (step : α → α) : α → Nat → List α
  | _, 0 => []
  | x, k + 1 => x :: orbitWalk step (step x) k

/-- Sort by binary digits; the empty and singleton cases need no further splitting. -/
def radixSort {n : Nat} : Nat → List (Fin n) → List (Fin n)
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | k + 1, x :: y :: xs =>
      let p := fun (z : Fin n) => !z.val.testBit k
      radixSort k ((x :: y :: xs).filter p) ++
        radixSort k ((x :: y :: xs).filter (fun z => !p z))

theorem radixSort_perm {n : Nat} (bits : Nat) (xs : List (Fin n)) :
    (radixSort bits xs).Perm xs := by
  induction bits generalizing xs with
  | zero => exact List.Perm.refl _
  | succ k ih =>
      cases xs with
      | nil => exact List.Perm.refl _
      | cons x xs =>
        cases xs with
        | nil => exact List.Perm.refl _
        | cons y xs =>
          simp only [radixSort]
          exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

/-- Explicit orbit segments are checked for disjointness and full coverage. -/
def orbitPoints {n : Nat} [NeZero n] (p t : Nat) (parts : List (Nat × Nat)) : List (Fin n) :=
  parts.flatMap fun part => orbitWalk (fun x : Fin n => ⟨(p * x.val + t) % n,
    Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩) (Fin.ofNat n part.1) part.2

def orbitSizes (parts : List (Nat × Nat)) : List Nat := parts.map Prod.snd

def orbitPartition {n : Nat} [NeZero n] (p t : Nat) (parts : List (Nat × Nat)) : Prop :=
  (radixSort (Nat.log2 n + 1) (orbitPoints p t parts)) = List.finRange n

instance {n : Nat} [NeZero n] (p t : Nat) (parts : List (Nat × Nat)) :
    Decidable (orbitPartition (n := n) p t parts) := inferInstanceAs
      (Decidable ((radixSort (Nat.log2 n + 1) (orbitPoints p t parts)) = List.finRange n))

private theorem filter_orbitWalk_length {α : Type} (step : α → α) (label : α → Int)
    (h : ∀ x, label (step x) = label x) (x : α) (k : Nat) (v : Int) :
    ((orbitWalk step x k).filter (fun i => label i == v)).length =
      if label x = v then k else 0 := by
  induction k generalizing x with
  | zero => simp [orbitWalk]
  | succ k ih =>
      simp only [orbitWalk, List.filter_cons]
      split <;> simp_all

private theorem walks_selection {α : Type} (step : α → α) (label : α → Int)
    (h : ∀ x, label (step x) = label x)
    (entries : ∀ x, label x = -1 ∨ label x = 0 ∨ label x = 1)
    (parts : List (α × Nat)) :
    SignedSelection (parts.map Prod.snd)
      (((parts.flatMap fun part => orbitWalk step part.1 part.2).filter
        (fun i => label i == 1)).length)
      (((parts.flatMap fun part => orbitWalk step part.1 part.2).filter
        (fun i => label i == -1)).length) := by
  induction parts with
  | nil => exact .nil
  | cons part parts ih =>
      rcases part with ⟨x, k⟩
      simp only [List.map_cons, List.flatMap_cons, List.filter_append, List.length_append]
      rw [filter_orbitWalk_length step label h x k 1,
          filter_orbitWalk_length step label h x k (-1)]
      rcases entries x with hneg | hzero | hpos
      · simp only [hneg, show (-1 : Int) ≠ 1 by decide, ↓reduceIte, Nat.zero_add]
        exact .negative ih
      · simp only [hzero, show (0 : Int) ≠ 1 by decide, show (0 : Int) ≠ -1 by decide,
          ↓reduceIte, Nat.zero_add]
        exact .zero ih
      · simp only [hpos, show (1 : Int) ≠ -1 by decide, ↓reduceIte, Nat.zero_add]
        exact .positive ih

/-- A checked orbit partition turns an invariant signed vector into a signed selection. -/
theorem signedSelection_of_orbitPartition {n : Nat} [NeZero n] (p t : Nat)
    (parts : List (Nat × Nat)) (a : Fin n → Int)
    (inv : ∀ x : Fin n, a ⟨(p * x.val + t) % n,
      Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩ = a x)
    (entries : ∀ x, a x = -1 ∨ a x = 0 ∨ a x = 1)
    (partition : orbitPartition (n := n) p t parts) :
    SignedSelection (orbitSizes parts)
      (((List.finRange n).filter (fun i => a i == 1)).length)
      (((List.finRange n).filter (fun i => a i == -1)).length) := by
  let step : Fin n → Fin n := fun x => ⟨(p * x.val + t) % n,
    Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩
  let ps : List (Fin n × Nat) := parts.map fun part => (Fin.ofNat n part.1, part.2)
  have hsel := walks_selection step a inv entries ps
  have hsizes : ps.map Prod.snd = orbitSizes parts := by simp [ps, orbitSizes, List.map_map]
  have hpoints : (ps.flatMap fun part => orbitWalk step part.1 part.2) = orbitPoints p t parts := by
    simp [ps, orbitPoints, step, List.flatMap_map]
  rw [hsizes, hpoints] at hsel
  have hperm : (orbitPoints p t parts).Perm (List.finRange n) :=
    (radixSort_perm _ _).symm.trans (List.Perm.of_eq partition)
  have hp := (hperm.filter (fun i => a i == 1)).length_eq
  have hn := (hperm.filter (fun i => a i == -1)).length_eq
  rw [hp, hn] at hsel
  exact hsel

/-- A rejected partition has no disjoint selection with the required counts. -/
def orbitRejected {n : Nat} [NeZero n] (p t s : Nat) (parts : List (Nat × Nat)) : Prop :=
  orbitPartition (n := n) p t parts ∧
  (signedTable (n + 1) (orbitSizes parts)).testBit
    (((s*s+s)/2) * (n+1) + ((s*s-s)/2)) = false

instance {n : Nat} [NeZero n] (p t s : Nat) (parts : List (Nat × Nat)) :
    Decidable (orbitRejected (n := n) p t s parts) := inferInstanceAs
      (Decidable (orbitPartition (n := n) p t parts ∧
        (signedTable (n + 1) (orbitSizes parts)).testBit
          (((s*s+s)/2) * (n+1) + ((s*s-s)/2)) = false))

/-- A checked rejection excludes every affine-invariant CW vector. -/
theorem no_invariant_CW_of_orbitRejected {n s p t : Nat} [NeZero n]
    (parts : List (Nat × Nat)) (check : orbitRejected (n := n) p t s parts)
    (a : Fin n → Int) (h : IsCW n (s*s) a)
    (inv : ∀ x : Fin n, a ⟨(p * x.val + t) % n,
      Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩ = a x) : False := by
  have sel := signedSelection_of_orbitPartition p t parts a inv h.entries check.1
  have no := no_signedSelection_of_testBit_false (n + 1) (orbitSizes parts)
    ((s*s+s)/2) ((s*s-s)/2) check.2
  rcases signed_counts h with ⟨hp, hn⟩ | ⟨hp, hn⟩
  · rw [hp, hn] at sel
    exact no sel
  · rw [hp, hn] at sel
    exact no sel.swap

end CwNonexistCertify
