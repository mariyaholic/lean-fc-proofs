module

public import CubicAcuteSets.ExactCerts

@[expose] public section

namespace CubicAcuteSets

/-- Parameter data for one canonical root in dimension six. -/
structure Root6 where
  d : Nat
  p : Nat
  q : Nat
  r0 : Nat
  r1 : Nat
  r2 : Nat
  r3 : Nat
  deriving DecidableEq, Repr

def root6Base (r : Root6) : List Nat :=
  [0, aMask r.d, bMask r.d r.p r.q, cMask r.d r.p r.q r.r0 r.r1 r.r2 r.r3]

def root6OK (r : Root6) : Bool :=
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
  if d >= 6 then false else
  if p < 1 then false else
  if p > d / 2 then false else
  if q < 1 then false else
  if q > 6 - d then false else
  if wb < d || d - p + q < d || wb >= 6 then false else
  if r0 > p || r1 > d - p || r2 > q || r3 > 6 - d - q then false else
  if wc < wb || wc >= 6 then false else
  if c == 0 || c == a || c == b then false else
  if !(acute3Zero a c && acute3Zero b c && acute3Mask a b c) then false else
  if popcnt 6 (c ^^^ a) < wb || popcnt 6 (c ^^^ b) < d then false else
  true

def root6RawParams : List Root6 :=
  (List.range 4).flatMap fun di =>
    let d := di + 2
    (List.range (d / 2)).flatMap fun pi =>
      let p := pi + 1
      (List.range (6 - d)).flatMap fun qi =>
        let q := qi + 1
        (List.range (p + 1)).flatMap fun r0 =>
          (List.range (d - p + 1)).flatMap fun r1 =>
            (List.range (q + 1)).flatMap fun r2 =>
              (List.range (6 - d - q + 1)).map fun r3 =>
                { d := d, p := p, q := q, r0 := r0, r1 := r1, r2 := r2, r3 := r3 }

def root6Params : List Root6 := root6RawParams.filter root6OK


theorem root6RawParams_mem_of_bounds
    (d p q r0 r1 r2 r3 : Nat)
    (hd2 : 2 ≤ d) (hd6 : d < 6)
    (hp1 : 1 ≤ p) (hpd : p ≤ d / 2)
    (hq1 : 1 ≤ q) (hqd : q ≤ 6 - d)
    (hr0 : r0 ≤ p) (hr1 : r1 ≤ d - p)
    (hr2 : r2 ≤ q) (hr3 : r3 ≤ 6 - d - q) :
    ({ d := d, p := p, q := q, r0 := r0, r1 := r1, r2 := r2, r3 := r3 } : Root6)
      ∈ root6RawParams := by
  simp only [root6RawParams, List.mem_flatMap]
  refine ⟨d - 2, List.mem_range.mpr (by omega), ?_⟩
  refine ⟨p - 1, List.mem_range.mpr (by omega), ?_⟩
  refine ⟨q - 1, List.mem_range.mpr (by omega), ?_⟩
  refine ⟨r0, List.mem_range.mpr (by omega), ?_⟩
  refine ⟨r1, List.mem_range.mpr (by omega), ?_⟩
  refine ⟨r2, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_map.mpr
  refine ⟨r3, List.mem_range.mpr (by omega), ?_⟩
  simp [Nat.sub_add_cancel hd2, Nat.sub_add_cancel hp1, Nat.sub_add_cancel hq1]

def root6Pool (r : Root6) : List Nat :=
  (List.range 64).filter (rootPred 6 r.d r.p r.q r.r0 r.r1 r.r2 r.r3)

def chooseNat (k : Nat) : List Nat → List (List Nat)
  | [] => match k with
    | 0 => [[]]
    | _ + 1 => []
  | x :: xs => match k with
    | 0 => [[]]
    | k + 1 => (chooseNat k xs).map (fun ys => x :: ys) ++ chooseNat (k + 1) xs

def root6CompletionsCheck (r : Root6) : Bool :=
  (chooseNat 4 (root6Pool r)).all fun tail =>
    !(isAcuteMaskB 6 (root6Base r ++ tail)) ||
      decide ((root6Base r ++ tail).Perm [0, 7, 25, 30, 42, 45, 51, 52])

def canonicalRoot6 : Root6 :=
  { d := 3, p := 1, q := 2, r0 := 0, r1 := 1, r2 := 1, r3 := 1 }

theorem root6_parameter_count : root6Params.length = 28 := by decide

theorem root6_canonical_pool : root6Pool canonicalRoot6 = [30, 45, 51, 52, 53, 54, 60] := by decide

theorem root6_canonical_completions :
    (chooseNat 4 (root6Pool canonicalRoot6)).filter
      (fun tail => isAcuteMaskB 6 (root6Base canonicalRoot6 ++ tail)) =
      [[30, 45, 51, 52]] := by decide

theorem root6_all_completions_classified : root6Params.all root6CompletionsCheck = true := by decide

end CubicAcuteSets

end
