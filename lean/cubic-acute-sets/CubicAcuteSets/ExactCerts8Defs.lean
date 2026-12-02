module

public import CubicAcuteSets.ExactCerts

/-!
# Cubic Acute Sets: Binary-Split Certificate Checker (`n = 8`)

Defines the binary-split bitmask verifier `checkRootF` / `checkRootEntriesF`
and the canonical root enumerator `enumRoots` used to certify `a(8) = 10`
without modifying `ExactCerts.lean` (`n = 4..7`).
-/

@[expose] public section

namespace CubicAcuteSets

section ExactVerifierSplit

abbrev RootTuple := Nat × Nat × Nat × Nat × Nat × Nat × Nat
abbrev RootEntry := RootTuple × Cert

/-- Exact power of two `2 ^ d`, fast-pathed for `d ≤ 8`. -/
def halfPow : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | 7 => 128
  | 8 => 256
  | d + 9 => 1 <<< (d + 9)

/-- Low-bit mask `2 ^ (2 ^ d) - 1`, fast-pathed for `d ≤ 8`. -/
def lowMask : Nat → Nat
  | 0 => 1
  | 1 => 3
  | 2 => 15
  | 3 => 255
  | 4 => 65535
  | 5 => 4294967295
  | 6 => 18446744073709551615
  | 7 => 340282366920938463463374607431768211455
  | 8 => 115792089237316195423570985008687907853269984665640564039457584007913129639935
  | d + 9 => (1 <<< halfPow (d + 9)) - 1

/-- Binary-split scan of active bits in `[j, j + 2^d)` asserting no triple `(ptU, c, ptV)` is acute. -/
def checkNoAcuteF (pa : BTree (Nat × Nat)) (chosen : List Nat) (ptU : Nat) :
    Nat → Nat → Nat → Bool
  | 0, b, j =>
    if (b &&& 1) == 0 then true
    else !(acuteAll ptU chosen (treeGet (0, 0) pa j).1)
  | d + 1, b, j =>
    if b == 0 then true
    else
      let h := halfPow d
      let lo := b &&& lowMask d
      let hi := b >>> h
      (if lo == 0 then true else checkNoAcuteF pa chosen ptU d lo j) &&
      (if hi == 0 then true else checkNoAcuteF pa chosen ptU d hi (j + h))

/-- Binary-split verification that `col` forms an independent set after `chosen`-filtering. -/
def checkIndepF (pa : BTree (Nat × Nat)) (chosen : List Nat) (dBit col : Nat) :
    Nat → Nat → Nat → Bool
  | 0, i, u =>
    if (u &&& 1) == 0 then true
    else
      let (ptU, adjU) := treeGet (0, 0) pa i
      let bad := adjU &&& col
      if bad == 0 then true
      else match chosen with
        | [] => false
        | _ => checkNoAcuteF pa chosen ptU dBit bad 0
  | d + 1, i, u =>
    if u == 0 then true
    else
      let h := halfPow d
      let lo := u &&& lowMask d
      let hi := u >>> h
      (if lo == 0 then true else checkIndepF pa chosen dBit col d i lo) &&
      (if hi == 0 then true else checkIndepF pa chosen dBit col d (i + h) hi)

/-- Verifies that a list of at most `need` color classes covers all active bits in `rem`. -/
def checkColsCoverF (pa : BTree (Nat × Nat)) (chosen : List Nat) (dBit : Nat)
    (need rem u : Nat) : List Nat → Bool
  | [] => (u &&& rem) == rem
  | col :: cols =>
    match need with
    | 0 => false
    | need' + 1 =>
      checkIndepF pa chosen dBit col dBit 0 col &&
      checkColsCoverF pa chosen dBit need' rem (u ||| col) cols

/-- Binary-split filter keeping neighbors in `b` whose triple with `ptV` and `chosen` stays acute. -/
def filterRemAdjF (pa : BTree (Nat × Nat)) (chosen : List Nat) (ptV : Nat) :
    Nat → Nat → Nat → Nat
  | 0, b, j =>
    if (b &&& 1) == 0 then 0
    else
      let ptJ := (treeGet (0, 0) pa j).1
      if acuteAll ptV chosen ptJ then (1 <<< j) else 0
  | d + 1, b, j =>
    if b == 0 then 0
    else
      let h := halfPow d
      let lo := b &&& lowMask d
      let hi := b >>> h
      (if lo == 0 then 0 else filterRemAdjF pa chosen ptV d lo j) |||
      (if hi == 0 then 0 else filterRemAdjF pa chosen ptV d hi (j + h))

/-- Binary-split effective-degree count over bits in `[j, j + 2^d)`. -/
def degRemF (pa : BTree (Nat × Nat)) (chosen : List Nat) (ptU : Nat) :
    Nat → Nat → Nat → Nat
  | 0, j, b =>
    if (b &&& 1) == 0 then 0
    else if acuteAll ptU chosen (treeGet (0, 0) pa j).1 then 1 else 0
  | d + 1, j, b =>
    if b == 0 then 0
    else
      let h := halfPow d
      let lo := b &&& lowMask d
      let hi := b >>> h
      (if lo == 0 then 0 else degRemF pa chosen ptU d j lo) +
      (if hi == 0 then 0 else degRemF pa chosen ptU d (j + h) hi)

/-- Binary-split certificate verifier supporting subtrees with up to `2 ^ dBit` points. -/
def checkCertF (pa : BTree (Nat × Nat)) (totalM dBit : Nat) (chosen : List Nat)
    (m need rem : Nat) : Cert → Bool
  | .S => Nat.blt m need
  | .P v sub =>
    if ((rem >>> v) &&& 1) == 0 then false
    else
      let (ptV, adjV) := treeGet (0, 0) pa v
      let remAdj := adjV &&& rem
      let lowDeg :=
        match chosen with
        | [] => popcntLt (need - 1) remAdj
        | _ => Nat.blt (degRemF pa chosen ptV dBit 0 remAdj) (need - 1)
      if lowDeg then
        checkCertF pa totalM dBit chosen (m - 1) need (clearBit rem v) sub
      else false
  | .C cols =>
    match need with
    | 0 => false
    | need' + 1 => checkColsCoverF pa chosen dBit need' rem 0 cols
  | .B v wo wi =>
    if ((rem >>> v) &&& 1) == 0 then false
    else
      let (ptV, adjV) := treeGet (0, 0) pa v
      let remWo := clearBit rem v
      let remWi := filterRemAdjF pa chosen ptV dBit (adjV &&& remWo) 0
      let mWi := popcntAux totalM remWi 0
      checkCertF pa totalM dBit chosen (m - 1) need remWo wo &&
      checkCertF pa totalM dBit (ptV :: chosen) mWi (need - 1) remWi wi

/-- Verifies a single canonical root `rt` against `cert` when `m <= halfPow dBit`. -/
def checkRootF (n need dBit : Nat) (allPts : BTree Nat) (rt : RootTuple) (cert : Cert) : Bool :=
  let (d, p, q, r0, r1, r2, r3) := rt
  let (m, ptsTree) := filterTreeCount (rootPred n d p q r0 r1 r2 r3) allPts
  if !(m ≤ halfPow dBit) then false
  else match cert with
    | .S => Nat.blt m need
    | .C cols =>
      let allMask := (1 <<< m) - 1
      let a := aMask d
      let b := bMask d p q
      let c := cMask d p q r0 r1 r2 r3
      match need with
      | 0 => false
      | need' + 1 => checkColsCoverDirect n d a b c ptsTree need' allMask 0 cols
    | _ =>
      let a := aMask d
      let b := bMask d p q
      let c := cMask d p q r0 r1 r2 r3
      let pa := buildPaTree n d a b c ptsTree 0 ptsTree
      let allMask := (1 <<< m) - 1
      checkCertF pa m dBit [] m need allMask cert

/-- Verifies a list of `(RootTuple, Cert)` entries. -/
def checkRootEntriesF (n need dBit : Nat) (allPts : BTree Nat) (entries : List RootEntry) : Bool :=
  entries.all (fun e => checkRootF n need dBit allPts e.1 e.2)

/-- Enumerates all canonical root tuples `(d, p, q, r0, r1, r2, r3)` in dimension `n`. -/
def enumRoots (n : Nat) : List RootTuple :=
  (List.range n).flatMap fun d =>
    if d < 2 then [] else
    let a := aMask d
    (List.range (d / 2 + 1)).flatMap fun p =>
      if p < 1 then [] else
      (List.range (n - d + 1)).flatMap fun q =>
        let wb := p + q
        if q < 1 || wb < d || d - p + q < d || wb >= n then [] else
        let b := bMask d p q
        (List.range (p + 1)).flatMap fun r0 =>
          (List.range (d - p + 1)).flatMap fun r1 =>
            (List.range (q + 1)).flatMap fun r2 =>
              (List.range (n - d - q + 1)).flatMap fun r3 =>
                let wc := r0 + r1 + r2 + r3
                if wc < wb || wc >= n then [] else
                let c := cMask d p q r0 r1 r2 r3
                if c == 0 || c == a || c == b then [] else
                if !(acute3Zero a c && acute3Zero b c && acute3Mask a b c) then [] else
                if popcnt n (c ^^^ a) < wb || popcnt n (c ^^^ b) < d then [] else
                [(d, p, q, r0, r1, r2, r3)]

def allPts8 : BTree Nat := allMaskTree 8 0

end ExactVerifierSplit

end CubicAcuteSets

end
