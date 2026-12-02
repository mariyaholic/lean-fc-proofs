module

public import CubicAcuteSets.Basic

/-!
# Fast Kernel Checker for Cubic Acute Sets

Implements a GMP-backed base-64 bit-packed matrix checker `checkAcuteMatrix`
operating over balanced binary trees (`BTree Nat`) so that Lean 4's kernel reduction
can certify sets of size `>= 128` in `n <= 31` within seconds and default recursion limits.
Proves soundness `checkAcuteMatrix_sound` returning `IsAcute (xs.map (ofMask n))`.
-/

@[expose] public section

namespace CubicAcuteSets

section BalancedTree

/-- Binary tree caching left-subtree length for O(1) shift computation during packing. -/
inductive BTree (α : Type) where
  | empty
  | leaf (x : α)
  | node (lenL : Nat) (l r : BTree α)

def BTree.toList {α : Type} : BTree α → List α
  | .empty => []
  | .leaf x => [x]
  | .node _ l r => l.toList ++ r.toList

def BTree.len {α : Type} : BTree α → Nat
  | .empty => 0
  | .leaf _ => 1
  | .node ll _ r => ll + r.len

def BTree.SizeWF {α : Type} : BTree α → Prop
  | .empty => True
  | .leaf _ => True
  | .node ll l r => l.SizeWF ∧ r.SizeWF ∧ ll = l.toList.length

theorem BTree.SizeWF.len_eq {α : Type} :
    ∀ {t : BTree α}, t.SizeWF → t.len = t.toList.length
  | .empty, _ => rfl
  | .leaf _, _ => rfl
  | .node _ l r, ⟨_, hr, hlen⟩ => by
    simp only [BTree.len, BTree.toList, List.length_append]
    rw [hlen, hr.len_eq]

def flattenTrees {α : Type} : List (BTree α) → List α
  | [] => []
  | t :: ts => t.toList ++ flattenTrees ts

def chunk4 {α : Type} : List α → List (BTree α)
  | a :: b :: c :: d :: rest =>
    let l := BTree.node 1 (.leaf a) (.leaf b)
    let r := BTree.node 1 (.leaf c) (.leaf d)
    BTree.node 2 l r :: chunk4 rest
  | a :: b :: rest => BTree.node 1 (.leaf a) (.leaf b) :: chunk4 rest
  | [a] => [.leaf a]
  | [] => []

def mergePass {α : Type} : List (BTree α) → List (BTree α)
  | a :: b :: rest => .node a.len a b :: mergePass rest
  | ts => ts

def mergeAllOpt {α : Type} : Nat → List (BTree α) → Option (BTree α)
  | _, [] => some .empty
  | _, [t] => some t
  | 0, _ :: _ => none
  | fuel + 1, ts => mergeAllOpt fuel (mergePass ts)

private theorem flattenTrees_chunk4 {α : Type} (xs : List α) :
    flattenTrees (chunk4 xs) = xs := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | [a, b] => simp [chunk4, flattenTrees, BTree.toList]
  | [a, b, c] => simp [chunk4, flattenTrees, BTree.toList]
  | a :: b :: c :: d :: rest =>
    simp only [chunk4, flattenTrees, BTree.toList, List.cons_append, List.nil_append]
    rw [flattenTrees_chunk4 rest]
termination_by xs.length

private theorem wf_chunk4 {α : Type} (xs : List α) :
    ∀ t ∈ chunk4 xs, t.SizeWF := by
  match xs with
  | [] => simp [chunk4]
  | [_] => simp [chunk4, BTree.SizeWF]
  | [a, b] =>
    intro t ht
    simp only [chunk4, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    simp [BTree.SizeWF, BTree.toList]
  | [a, b, c] =>
    intro t ht
    simp only [chunk4, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp [BTree.SizeWF, BTree.toList]
  | a :: b :: c :: d :: rest =>
    intro t ht
    simp only [chunk4, List.mem_cons] at ht
    rcases ht with rfl | hrest
    · simp [BTree.SizeWF, BTree.toList]
    · exact wf_chunk4 rest t hrest
termination_by xs.length

private theorem flattenTrees_mergePass {α : Type} (ts : List (BTree α)) :
    flattenTrees (mergePass ts) = flattenTrees ts := by
  match ts with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest =>
    simp only [mergePass, flattenTrees, BTree.toList, List.append_assoc]
    rw [flattenTrees_mergePass rest]
termination_by ts.length

private theorem wf_mergePass {α : Type} (ts : List (BTree α))
    (hwf : ∀ t ∈ ts, t.SizeWF) : ∀ t ∈ mergePass ts, t.SizeWF := by
  match ts with
  | [] => simp [mergePass]
  | [_] => exact hwf
  | a :: b :: rest =>
    intro t ht
    simp only [mergePass, List.mem_cons] at ht
    have ha : a.SizeWF := hwf a (.head _)
    have hb : b.SizeWF := hwf b (.tail _ (.head _))
    rcases ht with rfl | hrest
    · exact ⟨ha, hb, ha.len_eq⟩
    · exact wf_mergePass rest (fun u hu => hwf u (.tail _ (.tail _ hu))) t hrest
termination_by ts.length

private theorem mergeAllOpt_ok {α : Type} (fuel : Nat) (ts : List (BTree α)) (t : BTree α)
    (hwf : ∀ u ∈ ts, u.SizeWF) (h : mergeAllOpt fuel ts = some t) :
    t.SizeWF ∧ t.toList = flattenTrees ts := by
  induction fuel generalizing ts t with
  | zero =>
    match ts with
    | [] =>
      simp only [mergeAllOpt, Option.some.injEq] at h
      subst h
      exact ⟨trivial, rfl⟩
    | [u] =>
      simp only [mergeAllOpt, Option.some.injEq] at h
      subst h
      refine ⟨hwf u (.head _), ?_⟩
      simp [flattenTrees]
    | _ :: _ :: _ =>
      simp [mergeAllOpt] at h
  | succ f ih =>
    match ts with
    | [] =>
      simp only [mergeAllOpt, Option.some.injEq] at h
      subst h
      exact ⟨trivial, rfl⟩
    | [u] =>
      simp only [mergeAllOpt, Option.some.injEq] at h
      subst h
      refine ⟨hwf u (.head _), ?_⟩
      simp [flattenTrees]
    | a :: b :: rest =>
      simp only [mergeAllOpt] at h
      have ih' := ih (mergePass (a :: b :: rest)) t (wf_mergePass _ hwf) h
      refine ⟨ih'.1, ?_⟩
      rw [ih'.2, flattenTrees_mergePass]

theorem buildBTree_ok {α : Type} {xs : List α} {t : BTree α}
    (h : mergeAllOpt 22 (chunk4 xs) = some t) :
    t.SizeWF ∧ t.toList = xs := by
  have h1 := mergeAllOpt_ok 22 (chunk4 xs) t (wf_chunk4 xs) h
  rw [flattenTrees_chunk4] at h1
  exact h1

end BalancedTree

section TreeChecks

def treeAll {α : Type} (p : α → Bool) : BTree α → Bool
  | .empty => true
  | .leaf x => p x
  | .node _ l r => treeAll p l && treeAll p r

theorem treeAll_eq_true {α : Type} (p : α → Bool) :
    ∀ t : BTree α, treeAll p t = true ↔ ∀ x ∈ t.toList, p x = true
  | .empty => by simp [treeAll, BTree.toList]
  | .leaf a => by simp [treeAll, BTree.toList]
  | .node _ l r => by
    simp only [treeAll, Bool.and_eq_true, BTree.toList, List.mem_append,
      treeAll_eq_true p l, treeAll_eq_true p r]
    constructor
    · rintro ⟨hl, hr⟩ x (hx | hx)
      · exact hl x hx
      · exact hr x hx
    · intro h
      exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩

inductive IncRes where
  | empty
  | ok (lo hi : Nat)
  | bad

def treeInc : BTree Nat → IncRes
  | .empty => .empty
  | .leaf x => .ok x x
  | .node _ l r =>
    match treeInc l, treeInc r with
    | .empty, rr => rr
    | ll, .empty => ll
    | .ok lo1 hi1, .ok lo2 hi2 => if hi1 < lo2 then .ok lo1 hi2 else .bad
    | _, _ => .bad

def isIncTree (t : BTree Nat) : Bool :=
  match treeInc t with
  | .bad => false
  | _ => true

private theorem nodup_append_of_lt {l r : List Nat} (hl : l.Nodup) (hr : r.Nodup)
    (hlt : ∀ a ∈ l, ∀ b ∈ r, a < b) : (l ++ r).Nodup := by
  rw [List.nodup_append]
  refine ⟨hl, hr, ?_⟩
  intro a ha b hb heq
  have hlt_ab := hlt a ha b hb
  omega

private theorem treeInc_spec :
    ∀ t : BTree Nat,
      (treeInc t = .empty → t.toList = []) ∧
      (∀ lo hi, treeInc t = .ok lo hi → lo ≤ hi ∧ (∀ x ∈ t.toList, lo ≤ x ∧ x ≤ hi) ∧ t.toList.Nodup)
  | .empty => ⟨fun _ => rfl, fun _ _ h => by cases h⟩
  | .leaf a => by
    refine ⟨(fun h => by cases h), (fun lo hi h => ?_)⟩
    cases h
    simp [BTree.toList]
  | .node _ l r => by
    have ihl := treeInc_spec l
    have ihr := treeInc_spec r
    constructor
    · intro h
      simp only [treeInc] at h
      cases hl : treeInc l <;> rw [hl] at h <;>
        (cases hr : treeInc r <;> rw [hr] at h <;> dsimp only at h)
      · simp only [BTree.toList, ihl.1 hl, ihr.1 hr, List.append_nil]
      · cases h
      · cases h
      · cases h
      · split at h <;> cases h
      · cases h
      · cases h
      · cases h
      · cases h
    · intro lo hi h
      simp only [treeInc] at h
      cases hl : treeInc l with
      | empty =>
        rw [hl] at h
        cases hr : treeInc r with
        | empty => rw [hr] at h; cases h
        | ok lo2 hi2 =>
          have hle := ihl.1 hl
          have ⟨hlh, hbd, hnd⟩ := ihr.2 lo2 hi2 hr
          rw [hr] at h; dsimp only at h; cases h
          simp only [BTree.toList, hle, List.nil_append]
          exact ⟨hlh, hbd, hnd⟩
        | bad => rw [hr] at h; cases h
      | ok lo1 hi1 =>
        rw [hl] at h
        cases hr : treeInc r with
        | empty =>
          have hre := ihr.1 hr
          have ⟨hlh, hbd, hnd⟩ := ihl.2 lo1 hi1 hl
          rw [hr] at h; dsimp only at h; cases h
          simp only [BTree.toList, hre, List.append_nil]
          exact ⟨hlh, hbd, hnd⟩
        | ok lo2 hi2 =>
          rw [hr] at h; dsimp only at h
          split at h
          next hlt =>
            have ⟨hlhl, hbdl, hndl⟩ := ihl.2 lo1 hi1 hl
            have ⟨hlhr, hbdr, hndr⟩ := ihr.2 lo2 hi2 hr
            cases h
            simp only [BTree.toList, List.mem_append]
            refine ⟨by omega, ?_, ?_⟩
            · rintro x (hx | hx)
              · have := hbdl x hx; omega
              · have := hbdr x hx; omega
            · refine nodup_append_of_lt hndl hndr fun a ha b hb => ?_
              have := hbdl a ha
              have := hbdr b hb
              omega
          next => cases h
        | bad => rw [hr] at h; cases h
      | bad =>
        rw [hl] at h
        cases hr : treeInc r <;> rw [hr] at h <;> cases h

theorem isIncTree_nodup {t : BTree Nat} (h : isIncTree t = true) : t.toList.Nodup := by
  have hspec := treeInc_spec t
  unfold isIncTree at h
  cases hres : treeInc t <;> rw [hres] at h
  · rw [hspec.1 hres]; exact List.nodup_nil
  · exact (hspec.2 _ _ hres).2.2
  · cases h

end TreeChecks

section BitPacking

def zipFrom {α : Type} : List α → Nat → List (α × Nat)
  | [], _ => []
  | x :: xs, k => (x, k) :: zipFrom xs (k + 1)

theorem zipFrom_length {α : Type} :
    ∀ (xs : List α) (k : Nat), (zipFrom xs k).length = xs.length
  | [], _ => rfl
  | _ :: xs, k => by simp [zipFrom, zipFrom_length xs (k + 1)]

theorem zipFrom_append {α : Type} :
    ∀ (xs ys : List α) (k : Nat),
      zipFrom (xs ++ ys) k = zipFrom xs k ++ zipFrom ys (k + xs.length)
  | [], ys, k => by simp [zipFrom]
  | x :: xs, ys, k => by
    simp only [List.cons_append, zipFrom, List.length_cons]
    rw [zipFrom_append xs ys (k + 1)]
    have hadd : k + 1 + xs.length = k + (xs.length + 1) := by omega
    rw [hadd]

def BTree.toIdxList {α : Type} (j0 : Nat) : BTree α → List (α × Nat)
  | .empty => []
  | .leaf x => [(x, j0)]
  | .node ll l r => l.toIdxList j0 ++ r.toIdxList (j0 + ll)

theorem BTree.toIdxList_eq_zipFrom {α : Type} :
    ∀ (t : BTree α) (j0 : Nat), t.SizeWF → t.toIdxList j0 = zipFrom t.toList j0
  | .empty, _, _ => rfl
  | .leaf _, _, _ => rfl
  | .node _ l r, j0, ⟨hl, hr, hlen⟩ => by
    simp only [BTree.toIdxList, BTree.toList]
    rw [BTree.toIdxList_eq_zipFrom l j0 hl, BTree.toIdxList_eq_zipFrom r _ hr,
      zipFrom_append, hlen]

def eval1D {α : Type} (B : Nat) (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + B * eval1D B f xs

theorem eval1D_append {α : Type} (B : Nat) (f : α → Nat) :
    ∀ xs ys : List α,
      eval1D B f (xs ++ ys) = eval1D B f xs + eval1D B f ys * B ^ xs.length
  | [], ys => by simp [eval1D]
  | x :: xs, ys => by
    simp only [List.cons_append, eval1D, List.length_cons]
    rw [eval1D_append B f xs ys]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm B (eval1D B f ys),
      Nat.mul_assoc (eval1D B f ys) B (B ^ xs.length), ← Nat.pow_succ', Nat.succ_eq_add_one]
    omega

theorem eval1D_add {α : Type} (B : Nat) (f g : α → Nat) :
    ∀ xs : List α,
      eval1D B f xs + eval1D B g xs = eval1D B (fun x => f x + g x) xs
  | [] => rfl
  | x :: xs => by
    simp only [eval1D]
    rw [← eval1D_add B f g xs, Nat.mul_add]
    omega

theorem eval1D_mul_const {α : Type} (B : Nat) (f : α → Nat) (c : Nat) :
    ∀ xs : List α,
      eval1D B f xs * c = eval1D B (fun x => f x * c) xs
  | [] => by simp [eval1D]
  | x :: xs => by
    simp only [eval1D]
    rw [Nat.add_mul, ← eval1D_mul_const B f c xs]
    rw [Nat.mul_assoc B (eval1D B f xs) c]

def packTree (shift1 : Nat) (f : Nat → Nat) : BTree Nat → Nat
  | .empty => 0
  | .leaf x => f x
  | .node ll l r => packTree shift1 f l + ((packTree shift1 f r) <<< (shift1 * ll))

private theorem shiftLeft_eq_mul_pow2 (a k : Nat) : a <<< k = a * 2 ^ k := by
  simp [Nat.shiftLeft_eq]

theorem packTree_eq_eval1D (s : Nat) (f : Nat → Nat) :
    ∀ t : BTree Nat, t.SizeWF → packTree s f t = eval1D (2 ^ s) f t.toList
  | .empty, _ => rfl
  | .leaf _, _ => by simp [packTree, eval1D, BTree.toList]
  | .node ll l r, ⟨hl, hr, hlen⟩ => by
    simp only [packTree, BTree.toList]
    rw [packTree_eq_eval1D s f l hl, packTree_eq_eval1D s f r hr, eval1D_append]
    rw [shiftLeft_eq_mul_pow2, Nat.pow_mul, hlen]

theorem eval1D_map {α β : Type} (B : Nat) (f : β → Nat) (g : α → β) :
    ∀ xs : List α, eval1D B f (xs.map g) = eval1D B (fun x => f (g x)) xs
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, eval1D, eval1D_map B f g xs]

theorem zipFrom_map_fst {α : Type} :
    ∀ (xs : List α) (k : Nat), (zipFrom xs k).map Prod.fst = xs
  | [], _ => rfl
  | x :: xs, k => by simp [zipFrom, zipFrom_map_fst xs (k + 1)]

def eval2D {α β : Type} (S : Nat) (f : α → β → Nat) (rows : List α) : List β → Nat
  | [] => 0
  | y :: ys => eval1D 64 (fun x => f x y) rows + S * eval2D S f rows ys

theorem eval2D_add {α β : Type} (S : Nat) (f g : α → β → Nat) (rows : List α) :
    ∀ cols : List β,
      eval2D S f rows cols + eval2D S g rows cols =
        eval2D S (fun x y => f x y + g x y) rows cols
  | [] => rfl
  | y :: ys => by
    simp only [eval2D]
    rw [← eval2D_add S f g rows ys, ← eval1D_add 64 (fun x => f x y) (fun x => g x y) rows,
      Nat.mul_add]
    omega

theorem eval2D_rank1 {α β : Type} (S : Nat) (a : α → Nat) (b : β → Nat) (rows : List α) :
    ∀ cols : List β,
      eval1D 64 a rows * eval1D S b cols = eval2D S (fun x y => a x * b y) rows cols
  | [] => by simp [eval1D, eval2D]
  | y :: ys => by
    simp only [eval1D, eval2D]
    rw [Nat.mul_add, eval1D_mul_const, ← eval2D_rank1 S a b rows ys]
    rw [← Nat.mul_assoc, Nat.mul_comm (eval1D 64 a rows) S, Nat.mul_assoc]

theorem eval1D_indicator_zipFrom {α : Type} (B : Nat) (j : Nat) :
    ∀ (xs : List α) (k0 : Nat),
      eval1D B (fun (_, i) => if i == j then 1 else 0) (zipFrom xs k0) =
        if k0 ≤ j ∧ j < k0 + xs.length then B ^ (j - k0) else 0
  | [], k0 => by
    simp only [zipFrom, eval1D, List.length_nil, Nat.add_zero]
    split
    next h => omega
    next => rfl
  | x :: xs, k0 => by
    simp only [zipFrom, eval1D, List.length_cons]
    rw [eval1D_indicator_zipFrom B j xs (k0 + 1)]
    by_cases hkj : k0 = j
    · subst hkj
      have hnot : ¬ (k0 + 1 ≤ k0 ∧ k0 < k0 + 1 + xs.length) := by omega
      have hyes : k0 ≤ k0 ∧ k0 < k0 + (xs.length + 1) := by omega
      simp [hnot, hyes]
    · have hbeq : (k0 == j) = false := beq_false_of_ne hkj
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      by_cases hrange : k0 ≤ j ∧ j < k0 + (xs.length + 1)
      · have hrange2 : k0 + 1 ≤ j ∧ j < k0 + 1 + xs.length := by omega
        simp only [eq_true hrange, eq_true hrange2, ↓reduceIte]
        have hsub : j - k0 = (j - (k0 + 1)) + 1 := by omega
        rw [hsub, Nat.pow_succ', Nat.mul_comm]
      · have hrange2 : ¬ (k0 + 1 ≤ j ∧ j < k0 + 1 + xs.length) := by omega
        simp only [eq_false hrange, eq_false hrange2, ↓reduceIte, Nat.mul_zero]

def evalConst (base val : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => val + base * evalConst base val k

theorem evalConst_add (base val : Nat) :
    ∀ a b : Nat, evalConst base val (a + b) = evalConst base val a + base ^ a * evalConst base val b
  | 0, b => by simp [evalConst]
  | a + 1, b => by
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1, evalConst, evalConst_add base val a b, evalConst, Nat.pow_succ']
    rw [Nat.mul_add, ← Nat.mul_assoc]
    rw [Nat.mul_comm base (base ^ a)]
    omega

theorem evalConst_eq_eval1D {α : Type} (B val : Nat) :
    ∀ xs : List α, evalConst B val xs.length = eval1D B (fun _ => val) xs
  | [] => rfl
  | _ :: xs => by
    simp only [List.length_cons, evalConst, eval1D, evalConst_eq_eval1D B val xs]

theorem evalConst_mul_eq_eval2D {α β : Type} (val : Nat) (rows : List α) :
    ∀ cols : List β,
      evalConst 64 val (rows.length * cols.length) =
        eval2D (64 ^ rows.length) (fun _ _ => val) rows cols
  | [] => by simp [evalConst, eval2D]
  | _ :: cols => by
    simp only [List.length_cons, eval2D]
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (rows.length * cols.length) rows.length]
    rw [evalConst_add, evalConst_eq_eval1D 64 val rows, evalConst_mul_eq_eval2D val rows cols]

def repFuel (fuel val base m : Nat) : Nat × Nat :=
  match fuel with
  | 0 => (0, 1)
  | f + 1 =>
    if m == 0 then (0, 1)
    else
      let (s, p) := repFuel f val base (m / 2)
      let s2 := s + s * p
      let p2 := p * p
      if m % 2 == 0 then (s2, p2)
      else (val + base * s2, base * p2)

theorem repFuel_eq (val base : Nat) :
    ∀ fuel m : Nat, m < 2 ^ fuel →
      repFuel fuel val base m = (evalConst base val m, base ^ m)
  | 0, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0
    rfl
  | f + 1, m, hm => by
    by_cases hm0 : m = 0
    · subst hm0
      simp [repFuel, evalConst]
    · have hm_lt : m / 2 < 2 ^ f := by
        rw [Nat.pow_succ] at hm
        omega
      have ih := repFuel_eq val base f (m / 2) hm_lt
      have hm_ne : (m == 0) = false := beq_false_of_ne hm0
      simp only [repFuel, hm_ne, Bool.false_eq_true, ↓reduceIte, ih]
      have hs2 : evalConst base val (m / 2) + evalConst base val (m / 2) * base ^ (m / 2) =
          evalConst base val (m / 2 + m / 2) := by
        rw [evalConst_add, Nat.mul_comm (evalConst base val (m / 2)) (base ^ (m / 2))]
      have hp2 : base ^ (m / 2) * base ^ (m / 2) = base ^ (m / 2 + m / 2) := by
        rw [← Nat.pow_add]
      by_cases heven : m % 2 = 0
      · have hsum : m / 2 + m / 2 = m := by omega
        simp [heven, hs2, hp2, hsum]
      · have hmod : (m % 2 == 0) = false := beq_false_of_ne heven
        have hsum : m / 2 + m / 2 + 1 = m := by omega
        simp only [hmod, Bool.false_eq_true, ↓reduceIte]
        rw [hs2, hp2]
        have hpow : base ^ (m / 2 + m / 2 + 1) = base * base ^ (m / 2 + m / 2) :=
          Nat.pow_succ'
        have hval : evalConst base val (m / 2 + m / 2 + 1) =
            val + base * evalConst base val (m / 2 + m / 2) := rfl
        rw [← hval, ← hpow, hsum]

end BitPacking

section BitExtraction

private theorem testBit_add_pow2_mul {w a b k : Nat} (ha : a < 2 ^ w) :
    (a + 2 ^ w * b).testBit k =
      if k < w then a.testBit k else b.testBit (k - w) := by
  by_cases hk : k < w
  · simp only [hk, ↓reduceIte]
    have hmod : (a + 2 ^ w * b) % 2 ^ w = a := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    have h1 := Nat.testBit_mod_two_pow (a + 2 ^ w * b) w k
    rw [hmod] at h1
    simp only [hk, decide_true, Bool.true_and] at h1
    exact h1.symm
  · simp only [hk, ↓reduceIte]
    have hdiv : (a + 2 ^ w * b) / 2 ^ w = b := by
      rw [Nat.add_comm]
      have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
      rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt ha, Nat.add_zero]
    have hk_eq : (k - w) + w = k := by omega
    have h1 := Nat.testBit_div_two_pow (n := w) (a + 2 ^ w * b) (k - w)
    rw [hk_eq, hdiv] at h1
    exact h1.symm

theorem eval1D_lt_pow6 {α : Type} (f : α → Nat) :
    ∀ xs : List α, (∀ x ∈ xs, f x < 64) → eval1D 64 f xs < 2 ^ (6 * xs.length)
  | [], _ => by simp [eval1D]
  | x :: xs, hf => by
    have ih := eval1D_lt_pow6 f xs (fun y hy => hf y (.tail _ hy))
    have hfx : f x < 64 := hf x (.head _)
    simp only [eval1D, List.length_cons]
    have hpow : 2 ^ (6 * (xs.length + 1)) = 64 * 2 ^ (6 * xs.length) := by
      have h1 : 6 * (xs.length + 1) = 6 + 6 * xs.length := by omega
      rw [h1, Nat.pow_add]
    rw [hpow]
    omega

theorem testBit_eval1D {α : Type} (f : α → Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, f x < 64) →
      ∀ (i b : Nat), b < 6 → (hi : i < xs.length) →
        (eval1D 64 f xs).testBit (6 * i + b) = (f xs[i]).testBit b
  | [], _, i, _, _, hi => by simp at hi
  | x :: xs, hf, 0, b, hb, _ => by
    simp only [eval1D, List.getElem_cons_zero, Nat.mul_zero, Nat.zero_add]
    have h64 : (64 : Nat) = 2 ^ 6 := by decide
    have hfx : f x < 2 ^ 6 := hf x (.head _)
    rw [h64, testBit_add_pow2_mul hfx]
    simp [hb]
  | x :: xs, hf, i + 1, b, hb, hi => by
    simp only [eval1D, List.getElem_cons_succ]
    have h64 : (64 : Nat) = 2 ^ 6 := by decide
    have hfx : f x < 2 ^ 6 := hf x (.head _)
    rw [h64, testBit_add_pow2_mul hfx]
    have hnot : ¬ (6 * (i + 1) + b < 6) := by omega
    have hsub : 6 * (i + 1) + b - 6 = 6 * i + b := by omega
    simp only [hnot, ↓reduceIte, hsub]
    exact testBit_eval1D f xs (fun y hy => hf y (.tail _ hy)) i b hb
      (by simp only [List.length_cons] at hi; omega)

theorem testBit_eval2D {α β : Type} (f : α → β → Nat) (rows : List α) :
    ∀ (cols : List β), (∀ x ∈ rows, ∀ y ∈ cols, f x y < 64) →
      ∀ (i k b : Nat), b < 6 → (hi : i < rows.length) → (hk : k < cols.length) →
        (eval2D (64 ^ rows.length) f rows cols).testBit (6 * (k * rows.length + i) + b) =
          (f rows[i] cols[k]).testBit b
  | [], _, _, _, _, _, _, hk => by simp at hk
  | y :: cols, hf, i, 0, b, hb, hi, _ => by
    simp only [eval2D, List.getElem_cons_zero, Nat.zero_mul, Nat.zero_add]
    have hfy : ∀ x ∈ rows, f x y < 64 := fun x hx => hf x hx y (.head _)
    have hlt : eval1D 64 (fun x => f x y) rows < 2 ^ (6 * rows.length) :=
      eval1D_lt_pow6 _ rows hfy
    have hpow : 64 ^ rows.length = 2 ^ (6 * rows.length) := by
      have h64 : (64 : Nat) = 2 ^ 6 := by decide
      rw [h64, ← Nat.pow_mul]
    have heq := testBit_add_pow2_mul (a := eval1D 64 (fun x => f x y) rows)
      (b := eval2D (2 ^ (6 * rows.length)) f rows cols) (k := 6 * i + b) hlt
    rw [← hpow] at heq
    have heq' : (eval1D 64 (fun x => f x y) rows + 64 ^ rows.length * eval2D (64 ^ rows.length) f rows cols).testBit (6 * i + b) =
        if 6 * i + b < 6 * rows.length then (eval1D 64 (fun x => f x y) rows).testBit (6 * i + b)
        else (eval2D (64 ^ rows.length) f rows cols).testBit (6 * i + b - 6 * rows.length) := by
      simpa only [← hpow] using heq
    rw [heq']
    have hklt : 6 * i + b < 6 * rows.length := by omega
    simp only [hklt, ↓reduceIte]
    exact testBit_eval1D (fun x => f x y) rows hfy i b hb hi
  | y :: cols, hf, i, k + 1, b, hb, hi, hk => by
    simp only [eval2D, List.getElem_cons_succ]
    have hfy : ∀ x ∈ rows, f x y < 64 := fun x hx => hf x hx y (.head _)
    have hlt : eval1D 64 (fun x => f x y) rows < 2 ^ (6 * rows.length) :=
      eval1D_lt_pow6 _ rows hfy
    have hpow : 64 ^ rows.length = 2 ^ (6 * rows.length) := by
      have h64 : (64 : Nat) = 2 ^ 6 := by decide
      rw [h64, ← Nat.pow_mul]
    have heq := testBit_add_pow2_mul (a := eval1D 64 (fun x => f x y) rows)
      (b := eval2D (64 ^ rows.length) f rows cols) (k := 6 * ((k + 1) * rows.length + i) + b) hlt
    rw [← hpow] at heq
    rw [heq]
    have hnot : ¬ (6 * ((k + 1) * rows.length + i) + b < 6 * rows.length) := by
      have : (k + 1) * rows.length + i = rows.length + (k * rows.length + i) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    have hsub : 6 * ((k + 1) * rows.length + i) + b - 6 * rows.length =
        6 * (k * rows.length + i) + b := by
      have : (k + 1) * rows.length + i = rows.length + (k * rows.length + i) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    simp only [hnot, ↓reduceIte, hsub]
    exact testBit_eval2D f rows cols (fun x hx z hz => hf x hx z (.tail _ hz)) i k b hb hi
      (by simp only [List.length_cons] at hk; omega)

theorem zipFrom_getElem {α : Type} :
    ∀ (xs : List α) (k0 i : Nat) (hi : i < xs.length),
      (zipFrom xs k0)[i]'(by rw [zipFrom_length]; exact hi) = (xs[i], k0 + i)
  | [], _, i, hi => by simp at hi
  | _ :: _, k0, 0, _ => by simp [zipFrom]
  | x :: xs, k0, i + 1, hi => by
    simp only [zipFrom, List.getElem_cons_succ]
    rw [zipFrom_getElem xs (k0 + 1) i (by simp only [List.length_cons] at hi; omega)]
    have hadd : k0 + 1 + i = k0 + (i + 1) := by omega
    rw [hadd]

theorem zipFrom_mem {α : Type} :
    ∀ (xs : List α) (k0 : Nat) (p : α × Nat),
      p ∈ zipFrom xs k0 → ∃ i, ∃ hi : i < xs.length, p = (xs[i]'hi, k0 + i)
  | [], _, _, h => by simp [zipFrom] at h
  | x :: xs, k0, p, h => by
    simp only [zipFrom, List.mem_cons] at h
    rcases h with rfl | hrest
    · exact ⟨0, by simp, by simp⟩
    · rcases zipFrom_mem xs (k0 + 1) p hrest with ⟨i, hi, rfl⟩
      exact ⟨i + 1, by simp; omega, by simp; omega⟩

end BitExtraction

section FastMatrixChecker

def buildMatsTree (c rem mBits : Nat) (t : BTree Nat) : List (Nat × Nat) :=
  match rem with
  | 0 => []
  | r + 1 =>
    let u0 := CubicAcuteSets.packTree 6 (fun x => (x >>> c) &&& 1) t
    let v0 := CubicAcuteSets.packTree mBits (fun x => (x >>> c) &&& 1) t
    let u1 := CubicAcuteSets.packTree 6 (fun x => ((x >>> c) &&& 1) ^^^ 1) t
    let v1 := CubicAcuteSets.packTree mBits (fun x => ((x >>> c) &&& 1) ^^^ 1) t
    (u0 * v0, u1 * v1) :: buildMatsTree (c + 1) r mBits t

def sumMat (c : Nat) (mats : List (Nat × Nat)) (p acc : Nat) : Nat :=
  match mats with
  | [] => acc
  | (m0, m1) :: rest =>
    let m := if ((p >>> c) &&& 1) == 1 then m1 else m0
    sumMat (c + 1) rest p (acc + m)

def loopTree (j0 : Nat) (mats : List (Nat × Nat)) (m row1 col1 c31 c32 : Nat) :
    BTree Nat → Bool
  | .empty => true
  | .leaf p =>
    let mat := sumMat 0 mats p 0
    let fixRow := row1 <<< (6 * m * j0)
    let fixCol := col1 <<< (6 * j0)
    let fixed := mat + fixRow + fixCol
    ((fixed + c31) &&& c32) == c32
  | .node ll l r =>
    loopTree j0 mats m row1 col1 c31 c32 l &&
    loopTree (j0 + ll) mats m row1 col1 c31 c32 r

/-- Fast GMP-packed matrix checker for strictly ascending bitmask lists with `n <= 31`. -/
def checkAcuteMatrix (n : Nat) (xs : List Nat) : Bool :=
  if !(n ≤ 31) then false
  else
    match mergeAllOpt 22 (chunk4 xs) with
    | none => false
    | some t =>
      let m := t.len
      if !(m < 2048) then false
      else if !(treeAll (fun x => x < 2 ^ n) t && isIncTree t) then false
      else
        let mBits := 6 * m
        let step := 1 <<< mBits
        let mats := buildMatsTree 0 n mBits t
        let c31 := (repFuel 22 31 64 (m * m)).1
        let c32 := (repFuel 22 32 64 (m * m)).1
        let row1 := (repFuel 22 1 64 m).1
        let col1 := (repFuel 22 1 step m).1
        loopTree 0 mats m row1 col1 c31 c32 t

private def bitAgree (c x p y : Nat) : Nat :=
  if x.testBit c = y.testBit c ∧ p.testBit c ≠ x.testBit c then 1 else 0

private def countAgree (c0 : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | r + 1, x, p, y => bitAgree c0 x p y + countAgree (c0 + 1) r x p y

private theorem countAgree_le (c0 : Nat) :
    ∀ r x p y, countAgree c0 r x p y ≤ r
  | 0, _, _, _ => by simp [countAgree]
  | r + 1, x, p, y => by
    have ih := countAgree_le (c0 + 1) r x p y
    simp only [countAgree, bitAgree]
    split <;> omega

private theorem countAgree_self_left (c0 : Nat) :
    ∀ r p y, countAgree c0 r p p y = 0
  | 0, _, _ => rfl
  | r + 1, p, y => by
    simp [countAgree, bitAgree, countAgree_self_left (c0 + 1) r p y]

private theorem countAgree_self_right (c0 : Nat) :
    ∀ r x p, countAgree c0 r x p p = 0
  | 0, _, _ => rfl
  | r + 1, x, p => by
    have hba : bitAgree c0 x p p = 0 := by
      unfold bitAgree
      split
      next h => exact absurd h.1.symm h.2
      next => rfl
    simp [countAgree, hba, countAgree_self_right (c0 + 1) r x p]

private theorem countAgree_pos_exists (c0 : Nat) :
    ∀ r x p y, 0 < countAgree c0 r x p y →
      ∃ c, c0 ≤ c ∧ c < c0 + r ∧ x.testBit c = y.testBit c ∧ p.testBit c ≠ x.testBit c
  | 0, _, _, _, h => by simp [countAgree] at h
  | r + 1, x, p, y, h => by
    simp only [countAgree] at h
    by_cases hba : bitAgree c0 x p y = 0
    · rw [hba, Nat.zero_add] at h
      rcases countAgree_pos_exists (c0 + 1) r x p y h with ⟨c, h1, h2, h3⟩
      exact ⟨c, by omega, by omega, h3⟩
    · unfold bitAgree at hba
      split at hba
      next hgood => exact ⟨c0, Nat.le_refl _, by omega, hgood⟩
      next => exact absurd rfl hba

private theorem shiftAnd1_num (x c : Nat) :
    ((x >>> c) &&& 1) = if x.testBit c then 1 else 0 := by
  have htb0 : ((x >>> c) &&& 1).testBit 0 = x.testBit c := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_zero]
    simp
  have hlt2 : (x >>> c) &&& 1 < 2 := by
    have := Nat.and_le_right (n := x >>> c) (m := 1)
    omega
  have h01 : (x >>> c) &&& 1 = 0 ∨ (x >>> c) &&& 1 = 1 := by omega
  rcases h01 with h0 | h1
  · have hbit : x.testBit c = false := by rw [← htb0, h0]; rfl
    simp [h0, hbit]
  · have hbit : x.testBit c = true := by rw [← htb0, h1]; rfl
    simp [h1, hbit]

private theorem shiftAnd1_eq_testBit (x c : Nat) :
    ((x >>> c) &&& 1 == 1) = x.testBit c := by
  rw [shiftAnd1_num]
  cases x.testBit c <;> decide

private theorem shiftAnd1Xor_num (x c : Nat) :
    (((x >>> c) &&& 1) ^^^ 1) = if !x.testBit c then 1 else 0 := by
  rw [shiftAnd1_num]
  cases x.testBit c <;> decide

private theorem bitAgree_cases (c x p y : Nat) :
    (if p.testBit c then
      (if !x.testBit c then 1 else 0) * (if !y.testBit c then 1 else 0)
    else
      (if x.testBit c then 1 else 0) * (if y.testBit c then 1 else 0)) = bitAgree c x p y := by
  unfold bitAgree
  cases hx : x.testBit c <;> cases hp : p.testBit c <;> cases hy : y.testBit c <;> simp

private theorem sumMat_buildMatsTree {t : BTree Nat} (hwf : t.SizeWF)
    (c0 rem : Nat) (p : Nat) (accFn : Nat × Nat → Nat × Nat → Nat) :
    let Ixs := t.toIdxList 0
    let S := 64 ^ t.toList.length
    sumMat c0 (buildMatsTree c0 rem (6 * t.toList.length) t) p (eval2D S accFn Ixs Ixs) =
      eval2D S (fun a b => accFn a b + countAgree c0 rem a.1 p b.1) Ixs Ixs := by
  induction rem generalizing c0 accFn with
  | zero =>
    simp [buildMatsTree, sumMat, countAgree]
  | succ r ih =>
    simp only [buildMatsTree, sumMat]
    have hshift : (2 ^ (6 * t.toList.length)) = 64 ^ t.toList.length := by
      have h64 : (64 : Nat) = 2 ^ 6 := by decide
      rw [h64, ← Nat.pow_mul]
    have hidx_fst : (t.toIdxList 0).map Prod.fst = t.toList := by
      rw [t.toIdxList_eq_zipFrom 0 hwf, zipFrom_map_fst]
    have hmap1D : ∀ (B : Nat) (g : Nat → Nat),
        eval1D B g t.toList = eval1D B (fun a : Nat × Nat => g a.1) (t.toIdxList 0) := by
      intro B g
      calc eval1D B g t.toList
          = eval1D B g ((t.toIdxList 0).map Prod.fst) := by rw [hidx_fst]
        _ = eval1D B (fun a : Nat × Nat => g a.1) (t.toIdxList 0) := eval1D_map B g Prod.fst _
    have hfn_pos : (fun a : Nat × Nat => (a.1 >>> c0) &&& 1) =
        (fun a : Nat × Nat => if a.1.testBit c0 then 1 else 0) := by
      funext a; exact shiftAnd1_num a.1 c0
    have hfn_neg : (fun a : Nat × Nat => ((a.1 >>> c0) &&& 1) ^^^ 1) =
        (fun a : Nat × Nat => if !a.1.testBit c0 then 1 else 0) := by
      funext a; exact shiftAnd1Xor_num a.1 c0
    have hu0 : CubicAcuteSets.packTree 6 (fun x => (x >>> c0) &&& 1) t =
        eval1D 64 (fun a : Nat × Nat => if a.1.testBit c0 then 1 else 0) (t.toIdxList 0) := by
      rw [packTree_eq_eval1D 6 _ t hwf, hmap1D]
      have h64 : (2 ^ 6 : Nat) = 64 := by decide
      rw [h64, hfn_pos]
    have hv0 : CubicAcuteSets.packTree (6 * t.toList.length) (fun x => (x >>> c0) &&& 1) t =
        eval1D (64 ^ t.toList.length) (fun a : Nat × Nat => if a.1.testBit c0 then 1 else 0) (t.toIdxList 0) := by
      rw [packTree_eq_eval1D (6 * t.toList.length) _ t hwf, hmap1D, hshift, hfn_pos]
    have hu1 : CubicAcuteSets.packTree 6 (fun x => ((x >>> c0) &&& 1) ^^^ 1) t =
        eval1D 64 (fun a : Nat × Nat => if !a.1.testBit c0 then 1 else 0) (t.toIdxList 0) := by
      rw [packTree_eq_eval1D 6 _ t hwf, hmap1D]
      have h64 : (2 ^ 6 : Nat) = 64 := by decide
      rw [h64, hfn_neg]
    have hv1 : CubicAcuteSets.packTree (6 * t.toList.length) (fun x => ((x >>> c0) &&& 1) ^^^ 1) t =
        eval1D (64 ^ t.toList.length) (fun a : Nat × Nat => if !a.1.testBit c0 then 1 else 0) (t.toIdxList 0) := by
      rw [packTree_eq_eval1D (6 * t.toList.length) _ t hwf, hmap1D, hshift, hfn_neg]
    rw [shiftAnd1_eq_testBit]
    have hm : (if p.testBit c0 then
        CubicAcuteSets.packTree 6 (fun x => ((x >>> c0) &&& 1) ^^^ 1) t *
          CubicAcuteSets.packTree (6 * t.toList.length) (fun x => ((x >>> c0) &&& 1) ^^^ 1) t
      else
        CubicAcuteSets.packTree 6 (fun x => (x >>> c0) &&& 1) t *
          CubicAcuteSets.packTree (6 * t.toList.length) (fun x => (x >>> c0) &&& 1) t) =
        eval2D (64 ^ t.toList.length) (fun a b => bitAgree c0 a.1 p b.1)
          (t.toIdxList 0) (t.toIdxList 0) := by
      rw [hu0, hv0, hu1, hv1, eval2D_rank1, eval2D_rank1]
      cases hp : p.testBit c0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hfn : (fun a b : Nat × Nat =>
            (if a.1.testBit c0 then 1 else 0) * (if b.1.testBit c0 then 1 else 0)) =
            (fun a b : Nat × Nat => bitAgree c0 a.1 p b.1) := by
          funext a b
          have hbc := bitAgree_cases c0 a.1 p b.1
          simp only [hp, Bool.false_eq_true, ↓reduceIte] at hbc
          exact hbc
        rw [hfn]
      · simp only [↓reduceIte]
        have hfn : (fun a b : Nat × Nat =>
            (if !a.1.testBit c0 then 1 else 0) * (if !b.1.testBit c0 then 1 else 0)) =
            (fun a b : Nat × Nat => bitAgree c0 a.1 p b.1) := by
          funext a b
          have hbc := bitAgree_cases c0 a.1 p b.1
          simp only [hp, ↓reduceIte] at hbc
          exact hbc
        rw [hfn]
    rw [hm, eval2D_add]
    have ih' := ih (c0 + 1) (fun a b => accFn a b + bitAgree c0 a.1 p b.1)
    rw [ih']
    have hassoc : (fun a b : Nat × Nat =>
        accFn a b + bitAgree c0 a.1 p b.1 + countAgree (c0 + 1) r a.1 p b.1) =
        (fun a b : Nat × Nat => accFn a b + countAgree c0 (r + 1) a.1 p b.1) := by
      funext a b
      simp [countAgree, Nat.add_assoc]
    rw [hassoc]

private theorem eval1D_zero {α : Type} (B : Nat) :
    ∀ xs : List α, eval1D B (fun _ => 0) xs = 0
  | [] => rfl
  | _ :: xs => by
    simp only [eval1D, Nat.zero_add, Nat.mul_eq_zero]
    exact Or.inr (eval1D_zero B xs)

private theorem eval2D_zero {α β : Type} (S : Nat) (rows : List α) :
    ∀ cols : List β, eval2D S (fun _ _ => 0) rows cols = 0
  | [] => rfl
  | _ :: cols => by
    simp only [eval2D, eval1D_zero, Nat.zero_add, Nat.mul_eq_zero]
    exact Or.inr (eval2D_zero S rows cols)

private theorem loopTree_spec {t : BTree Nat} (hwf : t.SizeWF)
    (n : Nat) (hn31 : n ≤ 31) (hm2048 : t.toList.length < 2048) :
    let m := t.toList.length
    let mBits := 6 * m
    let step := 1 <<< mBits
    let mats := buildMatsTree 0 n mBits t
    let c31 := (repFuel 22 31 64 (m * m)).1
    let c32 := (repFuel 22 32 64 (m * m)).1
    let row1 := (repFuel 22 1 64 m).1
    let col1 := (repFuel 22 1 step m).1
    ∀ (sub : BTree Nat) (j0 : Nat), sub.SizeWF →
      (∀ i p, (hi_sub : i < sub.toList.length) → sub.toList[i]'hi_sub = p →
        ∃ hlt : j0 + i < m, t.toList[j0 + i]'hlt = p) →
      loopTree j0 mats m row1 col1 c31 c32 sub = true →
      ∀ j (hj_m : j < m), j0 ≤ j → j < j0 + sub.toList.length →
        ∀ i k (hi : i < m) (hk : k < m), i ≠ j → k ≠ j →
          ∃ c < n, (t.toList[i]'hi).testBit c = (t.toList[k]'hk).testBit c ∧
            (t.toList[j]'hj_m).testBit c ≠ (t.toList[i]'hi).testBit c := by
  intro m mBits step mats c31 c32 row1 col1 sub
  induction sub with
  | empty =>
    intro j0 _ _ _ j _ hj0 hjhi
    simp only [BTree.toList, List.length_nil, Nat.add_zero] at hjhi
    omega
  | leaf p =>
    intro j0 hsub_wf hmatch hloop j hj_m hj0 hjhi i k hi hk hij hkj
    simp only [BTree.toList, List.length_singleton] at hjhi hmatch
    have hjeq : j = j0 := by omega
    subst hjeq
    have h0 := hmatch 0 p (by omega) rfl
    rcases h0 with ⟨hj_lt, htj_eq⟩
    simp only [loopTree, beq_iff_eq] at hloop
    have hm2 : m * m < 2 ^ 22 := by
      have h1 : m ≤ 2047 := by omega
      have h2 : m * m ≤ 2047 * 2047 := Nat.mul_le_mul h1 h1
      omega
    have hm1 : m < 2 ^ 22 := by omega
    have hS : step = 64 ^ m := by
      have h64 : (64 : Nat) = 2 ^ 6 := by decide
      simp [step, mBits, shiftLeft_eq_mul_pow2, h64, Nat.pow_mul]
    have hc31 : c31 = evalConst 64 31 (m * m) := by
      simp [c31, repFuel_eq 31 64 22 (m * m) hm2]
    have hc32 : c32 = evalConst 64 32 (m * m) := by
      simp [c32, repFuel_eq 32 64 22 (m * m) hm2]
    have hrow1 : row1 = evalConst 64 1 m := by
      simp [row1, repFuel_eq 1 64 22 m hm1]
    have hcol1 : col1 = evalConst step 1 m := by
      simp [col1, repFuel_eq 1 step 22 m hm1]
    let Ixs := t.toIdxList 0
    have hIxs : Ixs = zipFrom t.toList 0 := t.toIdxList_eq_zipFrom 0 hwf
    have hIxs_len : Ixs.length = m := by rw [hIxs, zipFrom_length]
    have hc31_2d : c31 = eval2D (64 ^ m) (fun _ _ => 31) Ixs Ixs := by
      rw [hc31, ← hIxs_len, evalConst_mul_eq_eval2D 31 Ixs, hIxs_len]
    have hc32_2d : c32 = eval2D (64 ^ m) (fun _ _ => 32) Ixs Ixs := by
      rw [hc32, ← hIxs_len, evalConst_mul_eq_eval2D 32 Ixs, hIxs_len]
    have hmat_eq : sumMat 0 mats p 0 =
        eval2D (64 ^ m) (fun a b => countAgree 0 n a.1 p b.1) Ixs Ixs := by
      have hs := sumMat_buildMatsTree hwf 0 n p (fun _ _ => 0)
      dsimp only at hs
      rw [eval2D_zero] at hs
      simpa [mats, mBits, Ixs] using hs
    have hfixRow_eq : row1 <<< (6 * m * j) =
        eval2D (64 ^ m) (fun _ b => if b.2 == j then 1 else 0) Ixs Ixs := by
      rw [shiftLeft_eq_mul_pow2, Nat.mul_assoc 6 m j, Nat.pow_mul 2 6 (m * j)]
      have h64 : (2 ^ 6 : Nat) = 64 := by decide
      rw [h64, Nat.pow_mul 64 m j]
      rw [hrow1, ← hIxs_len, evalConst_eq_eval1D 64 1 Ixs]
      have hind := eval1D_indicator_zipFrom (64 ^ Ixs.length) j t.toList 0
      rw [← hIxs] at hind
      have hjr0 : 0 ≤ j := Nat.zero_le j
      have hjr1 : j < 0 + t.toList.length := by omega
      simp only [hjr0, hjr1, and_self, ↓reduceIte, Nat.sub_zero] at hind
      rw [← hind, eval2D_rank1 (64 ^ Ixs.length) (fun _ => 1) (fun b => if b.2 == j then 1 else 0) Ixs Ixs]
      simp [hIxs_len]
    have hfixCol_eq : col1 <<< (6 * j) =
        eval2D (64 ^ m) (fun a _ => if a.2 == j then 1 else 0) Ixs Ixs := by
      rw [shiftLeft_eq_mul_pow2, Nat.pow_mul 2 6 j]
      have h64 : (2 ^ 6 : Nat) = 64 := by decide
      rw [h64, hcol1, hS, ← hIxs_len, evalConst_eq_eval1D (64 ^ Ixs.length) 1 Ixs]
      have hind := eval1D_indicator_zipFrom 64 j t.toList 0
      rw [← hIxs] at hind
      have hjr0 : 0 ≤ j := Nat.zero_le j
      have hjr1 : j < 0 + t.toList.length := by omega
      simp only [hjr0, hjr1, and_self, ↓reduceIte, Nat.sub_zero] at hind
      rw [Nat.mul_comm (eval1D (64 ^ Ixs.length) _ Ixs) (64 ^ j)]
      rw [← hind, eval2D_rank1 (64 ^ Ixs.length) (fun a => if a.2 == j then 1 else 0) (fun _ => 1) Ixs Ixs]
      simp [hIxs_len]
    let cellFn : Nat × Nat → Nat × Nat → Nat := fun a b =>
      countAgree 0 n a.1 p b.1 + (if b.2 == j then 1 else 0) + (if a.2 == j then 1 else 0)
    have hfixed_eq : sumMat 0 mats p 0 + row1 <<< (6 * m * j) + col1 <<< (6 * j) =
        eval2D (64 ^ m) cellFn Ixs Ixs := by
      rw [hmat_eq, hfixRow_eq, hfixCol_eq, eval2D_add, eval2D_add]
    have hsum_eq : sumMat 0 mats p 0 + row1 <<< (6 * m * j) + col1 <<< (6 * j) + c31 =
        eval2D (64 ^ m) (fun a b => cellFn a b + 31) Ixs Ixs := by
      rw [hfixed_eq, hc31_2d, eval2D_add]
    rw [hsum_eq] at hloop
    have hmem_Ixs : ∀ a ∈ Ixs, a.2 = j → a.1 = p := by
      intro a ha haj
      rw [hIxs] at ha
      rcases zipFrom_mem t.toList 0 a ha with ⟨idx, hidx, rfl⟩
      simp only [Nat.zero_add] at haj
      subst haj
      exact htj_eq
    have hlt64_cell : ∀ a ∈ Ixs, ∀ b ∈ Ixs, cellFn a b + 31 < 64 := by
      intro a ha b hb
      dsimp only [cellFn]
      by_cases haj : a.2 = j
      · have hap : a.1 = p := hmem_Ixs a ha haj
        rw [hap, countAgree_self_left]
        split <;> split <;> omega
      · by_cases hbj : b.2 = j
        · have hbp : b.1 = p := hmem_Ixs b hb hbj
          rw [hbp, countAgree_self_right]
          split <;> split <;> omega
        · have hca := countAgree_le 0 n a.1 p b.1
          have hna : (a.2 == j) = false := beq_false_of_ne haj
          have hnb : (b.2 == j) = false := beq_false_of_ne hbj
          rw [hna, hnb]
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
    have hlt64_32 : ∀ _ ∈ Ixs, ∀ _ ∈ Ixs, (32 : Nat) < 64 := fun _ _ _ _ => by omega
    let bit := 6 * (k * Ixs.length + i) + 5
    have hiI : i < Ixs.length := by omega
    have hkI : k < Ixs.length := by omega
    have hc32_bit : c32.testBit bit = true := by
      rw [hc32_2d, ← hIxs_len]
      rw [testBit_eval2D (fun _ _ => 32) Ixs Ixs hlt64_32 i k 5 (by omega) hiI hkI]
      decide
    have hand_bit := congrArg (fun z => z.testBit bit) hloop
    rw [Nat.testBit_and, hc32_bit, Bool.and_true] at hand_bit
    rw [← hIxs_len] at hand_bit
    rw [testBit_eval2D (fun a b => cellFn a b + 31) Ixs Ixs hlt64_cell i k 5 (by omega) hiI hkI] at hand_bit
    have hIxs_i : Ixs[i]'hiI = (t.toList[i]'hi, 0 + i) := by
      simp only [Ixs, hIxs]
      exact zipFrom_getElem t.toList 0 i hi
    have hIxs_k : Ixs[k]'hkI = (t.toList[k]'hk, 0 + k) := by
      simp only [Ixs, hIxs]
      exact zipFrom_getElem t.toList 0 k hk
    rw [hIxs_i, hIxs_k] at hand_bit
    dsimp only [cellFn] at hand_bit
    have hne_i : (0 + i == j) = false := beq_false_of_ne (by omega)
    have hne_k : (0 + k == j) = false := beq_false_of_ne (by omega)
    rw [hne_i, hne_k] at hand_bit
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hand_bit
    have hpos : 0 < countAgree 0 n (t.toList[i]'hi) p (t.toList[k]'hk) := by
      by_cases hz : countAgree 0 n (t.toList[i]'hi) p (t.toList[k]'hk) = 0
      · rw [hz, Nat.zero_add] at hand_bit
        cases hand_bit
      · omega
    rcases countAgree_pos_exists 0 n (t.toList[i]'hi) p (t.toList[k]'hk) hpos with ⟨c, _, hcn, hbit⟩
    have hcn' : c < n := by omega
    have htj : t.toList[j]'hj_m = p := by simpa using htj_eq
    rw [htj]
    exact ⟨c, hcn', hbit⟩
  | node ll l r ihl ihr =>
    intro j0 hsub_wf hmatch hloop j hj_m hj0 hjhi i k hi hk hij hkj
    rcases hsub_wf with ⟨hl_wf, hr_wf, hll⟩
    simp only [loopTree, Bool.and_eq_true] at hloop
    simp only [BTree.toList, List.length_append] at hjhi
    by_cases hleft : j < j0 + l.toList.length
    · refine ihl j0 hl_wf ?_ hloop.1 j hj_m hj0 hleft i k hi hk hij hkj
      intro idx p hidx hp
      exact hmatch idx p (by simp [BTree.toList]; omega) (by simp [BTree.toList, hidx, hp])
    · refine ihr (j0 + ll) hr_wf ?_ hloop.2 j hj_m (by omega) (by omega) i k hi hk hij hkj
      intro idx p hidx hp
      have h1 := hmatch (l.toList.length + idx) p
        (by simp [BTree.toList]; omega)
        (by simp [BTree.toList, List.getElem_append_right, hp])
      rcases h1 with ⟨hlt, heq⟩
      rw [hll]
      refine ⟨by omega, ?_⟩
      simpa only [Nat.add_assoc] using heq

private theorem nodup_map_ofMask_lt {n : Nat} :
    ∀ xs : List Nat, (∀ x ∈ xs, x < 2 ^ n) → xs.Nodup → (xs.map (ofMask n)).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hxs, hnd => by
    rw [List.nodup_cons] at hnd
    have hx : x < 2 ^ n := hxs x (.head _)
    have hxs' : ∀ y ∈ xs, y < 2 ^ n := fun y hy => hxs y (.tail _ hy)
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hin => ?_, nodup_map_ofMask_lt xs hxs' hnd.2⟩
    rcases List.mem_map.mp hin with ⟨y, hy, heq⟩
    have hxy := ofMask_inj (hxs' y hy) hx heq
    subst hxy
    exact hnd.1 hy

theorem checkAcuteMatrix_sound {n : Nat} {xs : List Nat}
    (h : checkAcuteMatrix n xs = true) :
    (∀ x ∈ xs, x < 2 ^ n) ∧ IsAcute (xs.map (ofMask n)) := by
  unfold checkAcuteMatrix at h
  by_cases hn31 : n ≤ 31
  · have hnb : (!(decide (n ≤ 31))) = false := by simp [hn31]
    rw [hnb] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hm : mergeAllOpt 22 (chunk4 xs) with
    | none => rw [hm] at h; cases h
    | some t =>
      rw [hm] at h
      dsimp only at h
      have ⟨hwf, hlist⟩ := buildBTree_ok hm
      by_cases hm2048 : t.len < 2048
      · have hmb : (!(decide (t.len < 2048))) = false := by simp [hm2048]
        rw [hmb] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hchk : (treeAll (fun x => decide (x < 2 ^ n)) t && isIncTree t) with
        | false =>
          rw [hchk] at h
          simp at h
        | true =>
          rw [hchk] at h
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          rw [Bool.and_eq_true] at hchk
          have hlt_t : ∀ x ∈ t.toList, x < 2 ^ n := by
            intro x hx
            have := (treeAll_eq_true (fun x => decide (x < 2 ^ n)) t).mp hchk.1 x hx
            exact of_decide_eq_true this
          have hlt_xs : ∀ x ∈ xs, x < 2 ^ n := by
            intro x hx
            exact hlt_t x (hlist ▸ hx)
          have hnd_t : t.toList.Nodup := isIncTree_nodup hchk.2
          have hnd_xs : xs.Nodup := hlist ▸ hnd_t
          have hnd_map : (xs.map (ofMask n)).Nodup := nodup_map_ofMask_lt xs hlt_xs hnd_xs
          have hm_len : t.toList.length < 2048 := by
            rw [← hwf.len_eq]
            exact hm2048
          have hloop_t := h
          rw [hwf.len_eq] at hloop_t
          have hspec := loopTree_spec hwf n hn31 hm_len t 0 hwf
            (fun i p hi hp => ⟨by omega, by simpa using hp⟩) hloop_t
          refine ⟨hlt_xs, hnd_map, ?_⟩
          intro p hp q hq r hr hpq hqr hpr
          rcases List.mem_map.mp hp with ⟨u, hu, rfl⟩
          rcases List.mem_map.mp hq with ⟨v, hv, rfl⟩
          rcases List.mem_map.mp hr with ⟨w, hw, rfl⟩
          have huv : u ≠ v := fun heq => hpq (by subst heq; rfl)
          have hvw : v ≠ w := fun heq => hqr (by subst heq; rfl)
          rw [← hlist] at hu hv hw
          rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
          rcases List.mem_iff_getElem.mp hv with ⟨j, hj, rfl⟩
          rcases List.mem_iff_getElem.mp hw with ⟨k, hk, rfl⟩
          have hij : i ≠ j := fun heq => huv (by subst heq; rfl)
          have hkj : k ≠ j := fun heq => hvw (by subst heq; rfl)
          rcases hspec j hj (Nat.zero_le j) (by simpa using hj) i k hi hk hij hkj with
            ⟨c, hcn, hbit_eq, hbit_ne⟩
          rw [isAcuteAngleZ_iff_exists_coord]
          exact ⟨⟨c, hcn⟩, by simp [ofMask, hbit_eq], by simp [ofMask, hbit_ne]⟩
      · have hmb : (!(decide (t.len < 2048))) = true := by simp [hm2048]
        rw [hmb] at h
        cases h
  · have hnb : (!(decide (n ≤ 31))) = true := by simp [hn31]
    rw [hnb] at h
    cases h

end FastMatrixChecker

end CubicAcuteSets

end
