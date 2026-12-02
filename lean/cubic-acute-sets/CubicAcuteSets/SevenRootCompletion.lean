module

public import CubicAcuteSets.ExactCerts

@[expose] public section

namespace CubicAcuteSets

/-- Parameters for a dimension-seven canonical root. -/
structure Root7 where
  d : Nat
  p : Nat
  q : Nat
  r0 : Nat
  r1 : Nat
  r2 : Nat
  r3 : Nat
  deriving DecidableEq, Repr

def root7Base (r : Root7) : List Nat :=
  [0, aMask r.d, bMask r.d r.p r.q,
    cMask r.d r.p r.q r.r0 r.r1 r.r2 r.r3]

/-- The canonical-root side conditions used by checkAllRoots in dimension 7. -/
def root7OK (r : Root7) : Bool :=
  let d := r.d
  let p := r.p
  let q := r.q
  let r0 := r.r0
  let r1 := r.r1
  let r2 := r.r2
  let r3 := r.r3
  let wb := p + q
  let wc := r0 + r1 + r2 + r3
  let a := aMask d
  let b := bMask d p q
  let c := cMask d p q r0 r1 r2 r3
  if d < 2 then false else
  if d >= 7 then false else
  if p < 1 then false else
  if p > d / 2 then false else
  if q < 1 then false else
  if q > 7 - d then false else
  if wb < d || d - p + q < d || wb >= 7 then false else
  if r0 > p || r1 > d - p || r2 > q || r3 > 7 - d - q then false else
  if wc < wb || wc >= 7 then false else
  if c == 0 || c == a || c == b then false else
  if !(acute3Zero a c && acute3Zero b c && acute3Mask a b c) then false else
  if popcnt 7 (c ^^^ a) < wb || popcnt 7 (c ^^^ b) < d then false else
  true

/-- The bounded parameter product visited by checkAllRoots, with roots that
fail its initial d,p,q inequalities skipped before the four r-coordinates. -/
def root7RawParams : List Root7 :=
  (List.range 5).flatMap fun di =>
    let d := di + 2
    (List.range (d / 2)).flatMap fun pi =>
      let p := pi + 1
      (List.range (7 - d)).flatMap fun qi =>
        let q := qi + 1
        if p + q < d || d - p + q < d || p + q >= 7 then [] else
        (List.range (p + 1)).flatMap fun r0 =>
          (List.range (d - p + 1)).flatMap fun r1 =>
            (List.range (q + 1)).flatMap fun r2 =>
              (List.range (7 - d - q + 1)).map fun r3 =>
                { d := d, p := p, q := q, r0 := r0, r1 := r1,
                  r2 := r2, r3 := r3 }

def root7Params : List Root7 := root7RawParams.filter root7OK

def root7Pool (r : Root7) : List Nat :=
  (List.range 128).filter
    (rootPred 7 r.d r.p r.q r.r0 r.r1 r.r2 r.r3)

def root7PairCompatible (r : Root7) (x y : Nat) : Bool :=
  compat 7 r.d (aMask r.d) (bMask r.d r.p r.q)
    (cMask r.d r.p r.q r.r0 r.r1 r.r2 r.r3) x y

/-- Fuel-bounded search for five-cliques. An include branch filters the
remaining pool to neighbors of the included mask; the skip branch keeps the
remaining pool unchanged. Fuel 129 exceeds every pool size (at most 128). -/
def root7CompatibleCliques (r : Root7) : Nat → Nat → List Nat → List (List Nat)
  | 0, _, _ => []
  | _ + 1, 0, _ => [[]]
  | _ + 1, _ + 1, [] => []
  | fuel + 1, k + 1, x :: xs =>
      if (x :: xs).length < k + 1 then [] else
        ((root7CompatibleCliques r fuel k
            (xs.filter (fun y => root7PairCompatible r x y))).map (fun ys => x :: ys)) ++
          root7CompatibleCliques r fuel (k + 1) xs

def root7PairwiseTails (r : Root7) : List (List Nat) :=
  root7CompatibleCliques r 129 5 (root7Pool r)


theorem root7CompatibleCliques_complete (r : Root7) (fuel : Nat)
    {xs pool : List Nat}
    (hsub : xs.Sublist pool)
    (hpair : xs.Pairwise (fun a b => root7PairCompatible r a b = true))
    (hf : pool.length < fuel) :
    xs ∈ root7CompatibleCliques r fuel xs.length pool := by
  induction fuel generalizing xs pool with
  | zero => omega
  | succ fuel ih =>
    cases xs with
    | nil =>
      cases pool <;> simp [root7CompatibleCliques]
    | cons a rest =>
      cases pool with
      | nil => cases hsub
      | cons b bs =>
        have hlen := hsub.length_le
        have hguard : ¬ bs.length + 1 < rest.length + 1 := by
          simpa using Nat.not_lt.mpr hlen
        have hf' : bs.length < fuel := by simpa using hf
        simp only [List.length_cons, root7CompatibleCliques, hguard,
          ↓reduceIte, List.mem_append]
        cases hsub with
        | cons _ htail =>
          exact Or.inr (ih htail hpair hf')
        | cons_cons _ htail =>
          apply Or.inl
          apply List.mem_map.mpr
          have hp := List.pairwise_cons.mp hpair
          have hfilter : rest.filter (fun y => root7PairCompatible r a y) = rest := by
            apply List.filter_eq_self.mpr
            exact hp.1
          have hs := htail.filter (fun y => root7PairCompatible r a y)
          rw [hfilter] at hs
          refine ⟨rest, ih hs hp.2 ?_, rfl⟩
          have hl := List.length_filter_le (fun y => root7PairCompatible r a y) bs
          omega

theorem root7_pool_length_le (r : Root7) : (root7Pool r).length <= 128 := by
  unfold root7Pool
  have h := List.length_filter_le
    (rootPred 7 r.d r.p r.q r.r0 r.r1 r.r2 r.r3) (List.range 128)
  simpa using h

theorem root7PairwiseTails_complete (r : Root7) {xs : List Nat}
    (hsub : xs.Sublist (root7Pool r))
    (hlen : xs.length = 5)
    (hpair : xs.Pairwise (fun a b => root7PairCompatible r a b = true)) :
    xs ∈ root7PairwiseTails r := by
  unfold root7PairwiseTails
  rw [← hlen]
  apply root7CompatibleCliques_complete r 129 hsub hpair
  have hpool := root7_pool_length_le r
  omega

/-- Among the pairwise-compatible tails, keep exactly those whose full
nine-point root completion passes the existing acute-mask checker. -/
def root7AcuteTails (r : Root7) : List (List Nat) :=
  (root7PairwiseTails r).filter fun tail =>
    isAcuteMaskB 7 (root7Base r ++ tail)

def root7AllCompletions : List (Root7 × List Nat) :=
  root7Params.flatMap fun r =>
    (root7AcuteTails r).map fun tail => (r, tail)

def root7PairCliqueCount : Nat :=
  root7Params.foldl
    (fun acc r => acc + (root7PairwiseTails r).length) 0

def root7Expected : List (Root7 × List Nat) :=
  [ (⟨2, 1, 2, 1, 0, 0, 2⟩, [62, 85, 90, 102, 105]),
    (⟨2, 1, 2, 1, 0, 0, 2⟩, [62, 86, 89, 101, 106]),
    (⟨3, 1, 2, 0, 1, 1, 1⟩, [30, 45, 51, 75, 116]),
    (⟨3, 1, 2, 0, 1, 1, 1⟩, [30, 45, 52, 76, 115]),
    (⟨3, 1, 2, 0, 1, 1, 1⟩, [30, 51, 52, 82, 109]),
    (⟨3, 1, 2, 0, 1, 1, 1⟩, [30, 75, 76, 82, 117]),
    (⟨3, 1, 2, 0, 1, 1, 1⟩, [45, 51, 52, 94, 97]),
    (⟨3, 1, 2, 0, 1, 1, 1⟩, [45, 75, 76, 97, 118]),
    (⟨3, 1, 2, 0, 1, 1, 1⟩, [51, 75, 82, 97, 124]),
    (⟨3, 1, 2, 1, 0, 0, 2⟩, [42, 45, 51, 52, 94]),
    (⟨3, 1, 2, 1, 0, 0, 2⟩, [42, 45, 75, 76, 118]),
    (⟨3, 1, 2, 1, 0, 0, 2⟩, [42, 51, 75, 82, 124]),
    (⟨3, 1, 2, 1, 0, 0, 2⟩, [43, 44, 50, 53, 94]),
    (⟨3, 1, 2, 1, 0, 0, 2⟩, [43, 44, 74, 77, 118]),
    (⟨3, 1, 2, 1, 0, 0, 2⟩, [43, 50, 74, 83, 124]),
    (⟨3, 1, 2, 1, 0, 0, 2⟩, [43, 53, 77, 83, 126]),
    (⟨3, 1, 2, 1, 0, 0, 2⟩, [44, 53, 77, 84, 122]),
    (⟨3, 1, 2, 1, 0, 0, 2⟩, [45, 51, 75, 85, 126]),
    (⟨3, 1, 2, 1, 0, 0, 2⟩, [45, 52, 76, 85, 122]),
    (⟨3, 1, 2, 1, 0, 0, 2⟩, [50, 53, 83, 84, 110]),
    (⟨3, 1, 2, 1, 0, 0, 2⟩, [51, 52, 82, 85, 110]),
    (⟨3, 1, 2, 1, 0, 0, 2⟩, [62, 74, 77, 83, 84]),
    (⟨3, 1, 2, 1, 0, 0, 2⟩, [62, 75, 76, 82, 85]) ]

theorem root7_parameter_count : root7Params.length = 65 := by decide

theorem root7_total_pool_entries :
    root7Params.foldl (fun acc r => acc + (root7Pool r).length) 0 = 595 := by decide

theorem root7_max_pool_size :
    root7Params.all (fun r => (root7Pool r).length <= 35) = true := by decide

theorem root7_pair_clique_count : root7PairCliqueCount = 251 := by decide +kernel

/-- Kernel computation certifying the complete root/tail list from the pruned
pair-compatibility search and the existing nine-point acute checker. -/
theorem root7_completion_list_exact :
    root7AllCompletions = root7Expected := by decide

theorem root7_acute_completion_count : root7AllCompletions.length = 23 := by
  rw [root7_completion_list_exact]
  rfl

end CubicAcuteSets

#print axioms CubicAcuteSets.root7PairwiseTails_complete
#print axioms CubicAcuteSets.root7_completion_list_exact

end
