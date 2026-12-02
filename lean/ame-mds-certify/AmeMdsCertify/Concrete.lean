module

public import AmeMdsCertify.FieldExt

@[expose] public section

namespace AmeMdsCertify

/-- Scalar product of row i with the conjugate of row j. -/
def hermitianEntry {p k : Nat} [NeZero p] (d : Fin p)
    (a : Fin k → Fin k → Elt p) (i j : Fin k) : Elt p :=
  (List.finRange k).foldl (fun acc h => add acc (mul d (a i h) (conj (a j h)))) (zero p)

def HermitianIdentity {p k : Nat} [NeZero p] (d : Fin p)
    (a : Fin k → Fin k → Elt p) : Prop :=
  ∀ i j, hermitianEntry d a i j = if i = j then neg (one p) else zero p

/-- Lexicographic encoding x + 3y of the group (Z/3Z)^2. -/
def difference (i j : Fin 9) : Nat :=
  3 * ((j.val % 3 + 3 - i.val % 3) % 3) + ((j.val / 3 + 3 - i.val / 3) % 3)

end AmeMdsCertify

namespace AmeMdsCertify

/-- All size-s subsequences of a list, in their original order. -/
def selections {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | s + 1, x :: xs => (selections s xs).map (x :: ·) ++ selections (s + 1) xs

/-- Laplace determinant; callers provide equally sized index lists. -/
def minorDet {p k : Nat} [NeZero p] (d : Fin p) (a : Fin k → Fin k → Elt p) :
    List (Fin k) → List (Fin k) → Elt p
  | [], _ => one p
  | i :: is, js =>
    (js.zipIdx).foldl (fun acc (j, n) =>
      let term := mul d (a i j) (minorDet d a is (js.eraseIdx n))
      add acc (if n % 2 = 0 then term else neg term)) (zero p)

/-- Exact exhaustive determinant test, grouped by minor size. -/
def checkMinorsAt {p k : Nat} [NeZero p] (d : Fin p)
    (a : Fin k → Fin k → Elt p) (s : Nat) : Bool :=
  let indices := selections s (List.finRange k)
  indices.all fun rows => indices.all fun cols => minorDet d a rows cols != zero p

def AllMinorsNonzero {p k : Nat} [NeZero p] (d : Fin p)
    (a : Fin k → Fin k → Elt p) : Prop :=
  ∀ s ∈ List.range' 1 k, checkMinorsAt d a s = true

end AmeMdsCertify

namespace AmeMdsCertify

theorem minor_ne_zero_of_check {p k : Nat} [NeZero p] (d : Fin p)
    (a : Fin k → Fin k → Elt p) {s : Nat} {rows cols : List (Fin k)}
    (checked : checkMinorsAt d a s = true)
    (hrows : rows ∈ selections s (List.finRange k))
    (hcols : cols ∈ selections s (List.finRange k)) :
    minorDet d a rows cols ≠ zero p := by
  unfold checkMinorsAt at checked
  exact bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp checked rows hrows) cols hcols)

end AmeMdsCertify

namespace AmeMdsCertify

/-- Fraction-free elimination checks that each diagonal pivot is nonzero. -/
def pivotCheck {p : Nat} [NeZero p] (d : Fin p) : Nat → List (List (Elt p)) → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | n + 1, row :: rows =>
    match row with
    | [] => false
    | pivot :: tail =>
      pivot != zero p && pivotCheck d n (rows.map fun r =>
        match r with
        | [] => []
        | first :: rest => List.zipWith (fun x y => sub (mul d pivot x) (mul d first y)) rest tail)

def checkPivotsAt {p k : Nat} [NeZero p] (d : Fin p)
    (a : Fin k → Fin k → Elt p) (s : Nat) : Bool :=
  let indices := selections s (List.finRange k)
  indices.all fun rows => indices.all fun cols =>
    pivotCheck d s (rows.map fun i => cols.map (a i))

end AmeMdsCertify
