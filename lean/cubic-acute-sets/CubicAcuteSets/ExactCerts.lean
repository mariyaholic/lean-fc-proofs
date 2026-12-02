module

public import CubicAcuteSets.FastCheck

/-!
# Cubic Acute Sets: Canonical Upper-Bound Certificates (`n = 4..7`)

Implements the branch-and-bound / coloring certificate checker `checkAllRoots`
operating over balanced `BTree` bitmasks and verifies the exact certificates for
dimensions `4`, `5`, `6`, and `7` via kernel `decide`.
-/

@[expose] public section

namespace CubicAcuteSets

section ExactVerifier

/-- Fuel-exact popcount helper returning `acc + bitWeight x` when `bitWeight x <= f`. -/
def popcntAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | _, 0, acc => acc
  | f + 1, x, acc => popcntAux f (x &&& (x - 1)) (acc + 1)

@[inline] def popcnt (n x : Nat) : Nat := popcntAux n x 0

/-- Exact bounded Hamming-weight test equivalent to `bitWeight x < k`. -/
def popcntLt : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, x => if x == 0 then true else popcntLt k (x &&& (x - 1))

@[inline] def acute3Zero (x y : Nat) : Bool :=
  let xy := x &&& y
  xy != 0 && xy != x && xy != y &&
  (let d := x ^^^ y; (d &&& (d - 1)) != 0)

@[inline] def acute3Mask (x y z : Nat) : Bool :=
  (((x ^^^ y) &&& (z ^^^ y)) != 0) &&
  (((y ^^^ x) &&& (z ^^^ x)) != 0) &&
  (((x ^^^ z) &&& (y ^^^ z)) != 0)

@[inline] def compat (n d a b c x y : Nat) : Bool :=
  x != y &&
  acute3Zero x y &&
  acute3Mask a x y && acute3Mask b x y && acute3Mask c x y &&
  popcnt n (x ^^^ y) >= d

/-- Branch-and-bound / coloring certificate for a canonical root `(d, p, q, r0, r1, r2, r3)`. -/
inductive Cert where
  | S
  | P (v : Nat) (sub : Cert)
  | C (cols : List Nat)
  | B (v : Nat) (wo wi : Cert)

/-- Complete balanced `BTree Nat` containing `acc, acc + 1, ..., acc + 2^k - 1`. -/
def allMaskTree : Nat → Nat → BTree Nat
  | 0, acc => .leaf acc
  | k + 1, acc => .node (1 <<< k) (allMaskTree k acc) (allMaskTree k (acc + (1 <<< k)))

/-- Filter a `BTree Nat`, returning `(filteredCount, filteredTree)` with cached left sizes. -/
def filterTreeCount (p : Nat → Bool) : BTree Nat → Nat × BTree Nat
  | .empty => (0, .empty)
  | .leaf x => if p x then (1, .leaf x) else (0, .empty)
  | .node _ l r =>
    let (nl, l') := filterTreeCount p l
    let (nr, r') := filterTreeCount p r
    match l', r' with
    | .empty, _ => (nr, r')
    | _, .empty => (nl, l')
    | _, _ => (nl + nr, .node nl l' r')

def adjAgainstTree (n d a b c pi i : Nat) (base : Nat) : BTree Nat → Nat
  | .empty => 0
  | .leaf pj => if base != i && compat n d a b c pi pj then (1 <<< base) else 0
  | .node ll l r =>
    adjAgainstTree n d a b c pi i base l ||| adjAgainstTree n d a b c pi i (base + ll) r

def buildPaTree (n d a b c : Nat) (fullPts : BTree Nat) (base : Nat)
    : BTree Nat → BTree (Nat × Nat)
  | .empty => .empty
  | .leaf pi => .leaf (pi, adjAgainstTree n d a b c pi base 0 fullPts)
  | .node ll l r =>
    .node ll (buildPaTree n d a b c fullPts base l) (buildPaTree n d a b c fullPts (base + ll) r)

def treeGet {α : Type} (dflt : α) : BTree α → Nat → α
  | .empty, _ => dflt
  | .leaf x, _ => x
  | .node ll l r, i => if i < ll then treeGet dflt l i else treeGet dflt r (i - ll)

def checkNoCompatAgainst (n d a b c col pu uIdx : Nat) (base : Nat) : BTree Nat → Bool
  | .empty => true
  | .leaf pv =>
    if base <= uIdx then true
    else if ((col >>> base) &&& 1) == 0 then true
    else !compat n d a b c pu pv
  | .node ll l r =>
    if base + ll <= uIdx + 1 then
      checkNoCompatAgainst n d a b c col pu uIdx (base + ll) r
    else
      checkNoCompatAgainst n d a b c col pu uIdx base l &&
      checkNoCompatAgainst n d a b c col pu uIdx (base + ll) r

def checkColTreeDirect (n d a b c col : Nat) (fullPts : BTree Nat) (base : Nat)
    : BTree Nat → Bool
  | .empty => true
  | .leaf pu =>
    if ((col >>> base) &&& 1) == 0 then true
    else checkNoCompatAgainst n d a b c col pu base 0 fullPts
  | .node ll l r =>
    checkColTreeDirect n d a b c col fullPts base l &&
    checkColTreeDirect n d a b c col fullPts (base + ll) r

def checkColsCoverDirect (n d a b c : Nat) (ptsTree : BTree Nat) (need rem u : Nat) : List Nat → Bool
  | [] => (u &&& rem) == rem
  | col :: cols =>
    match need with
    | 0 => false
    | need' + 1 =>
      checkColTreeDirect n d a b c col ptsTree 0 ptsTree &&
      checkColsCoverDirect n d a b c ptsTree need' rem (u ||| col) cols

@[inline] def clearBit (m v : Nat) : Nat := m - (m &&& (1 <<< v))

def acuteAll (pt : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | c :: cs, q => acute3Mask c pt q && acuteAll pt cs q

def checkNoAcute (pa : BTree (Nat × Nat)) (chosen : List Nat) (ptU : Nat)
    : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | _, 0, _ => true
  | f + 1, b, j =>
    if (b &&& 1) == 0 then checkNoAcute pa chosen ptU f (b >>> 1) (j + 1)
    else
      let ptV := (treeGet (0, 0) pa j).1
      if acuteAll ptU chosen ptV then false
      else checkNoAcute pa chosen ptU f (b >>> 1) (j + 1)

def checkIndep (pa : BTree (Nat × Nat)) (chosen : List Nat) (m col : Nat)
    : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | _, _, 0 => true
  | f + 1, i, u =>
    if (u &&& 1) == 0 then checkIndep pa chosen m col f (i + 1) (u >>> 1)
    else
      let (ptU, adjU) := treeGet (0, 0) pa i
      let bad := adjU &&& col
      if bad == 0 then checkIndep pa chosen m col f (i + 1) (u >>> 1)
      else match chosen with
        | [] => false
        | _ => checkNoAcute pa chosen ptU m bad 0 && checkIndep pa chosen m col f (i + 1) (u >>> 1)

def checkColsCover (pa : BTree (Nat × Nat)) (chosen : List Nat) (m : Nat)
    (need rem u : Nat) : List Nat → Bool
  | [] => (u &&& rem) == rem
  | col :: cols =>
    match need with
    | 0 => false
    | need' + 1 =>
      checkIndep pa chosen m col m 0 col && checkColsCover pa chosen m need' rem (u ||| col) cols

def filterRemAdj (pa : BTree (Nat × Nat)) (chosen : List Nat) (ptV : Nat)
    : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | _, 0, _, acc => acc
  | f + 1, b, j, acc =>
    if (b &&& 1) == 0 then filterRemAdj pa chosen ptV f (b >>> 1) (j + 1) acc
    else
      let ptJ := (treeGet (0, 0) pa j).1
      let acc' := if acuteAll ptV chosen ptJ then acc ||| (1 <<< j) else acc
      filterRemAdj pa chosen ptV f (b >>> 1) (j + 1) acc'

def degRem (pa : BTree (Nat × Nat)) (chosen : List Nat) (ptU : Nat)
    : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _, _, 0 => 0
  | f + 1, j, b =>
    if (b &&& 1) == 0 then degRem pa chosen ptU f (j + 1) (b >>> 1)
    else
      let ptJ := (treeGet (0, 0) pa j).1
      let inc := if acuteAll ptU chosen ptJ then 1 else 0
      inc + degRem pa chosen ptU f (j + 1) (b >>> 1)

def checkCert (pa : BTree (Nat × Nat)) (totalM : Nat) (chosen : List Nat) (m need rem : Nat) : Cert → Bool
  | .S => Nat.blt m need
  | .P v sub =>
    if ((rem >>> v) &&& 1) == 0 then false
    else
      let (ptV, adjV) := treeGet (0, 0) pa v
      let remAdj := adjV &&& rem
      let lowDeg :=
        match chosen with
        | [] => popcntLt (need - 1) remAdj
        | _ => Nat.blt (degRem pa chosen ptV totalM 0 remAdj) (need - 1)
      if lowDeg then
        checkCert pa totalM chosen (m - 1) need (clearBit rem v) sub
      else false
  | .C cols =>
    match need with
    | 0 => false
    | need' + 1 => checkColsCover pa chosen totalM need' rem 0 cols
  | .B v wo wi =>
    if ((rem >>> v) &&& 1) == 0 then false
    else
      let (ptV, adjV) := treeGet (0, 0) pa v
      let remWo := clearBit rem v
      let remWi := filterRemAdj pa chosen ptV totalM (adjV &&& remWo) 0 0
      let mWi := popcntAux totalM remWi 0
      checkCert pa totalM chosen (m - 1) need remWo wo &&
      checkCert pa totalM (ptV :: chosen) mWi (need - 1) remWi wi

@[inline] def aMask (d : Nat) : Nat := (1 <<< d) - 1

@[inline] def bMask (d p q : Nat) : Nat :=
  ((1 <<< p) - 1) ||| (((1 <<< q) - 1) <<< d)

@[inline] def cMask (d p q r0 r1 r2 r3 : Nat) : Nat :=
  ((1 <<< r0) - 1) |||
  (((1 <<< r1) - 1) <<< p) |||
  (((1 <<< r2) - 1) <<< d) |||
  (((1 <<< r3) - 1) <<< (d + q))

def rootPred (n d p q r0 r1 r2 r3 : Nat) (x : Nat) : Bool :=
  let a := aMask d
  let b := bMask d p q
  let c := cMask d p q r0 r1 r2 r3
  let wb := p + q
  let wc := r0 + r1 + r2 + r3
  let all1 := (1 <<< n) - 1
  x != 0 && x != a && x != b && x != c && x != all1 &&
  acute3Zero a x && acute3Zero b x && acute3Zero c x &&
  acute3Mask a b x && acute3Mask a c x && acute3Mask b c x &&
  popcnt n x >= wc && popcnt n (x ^^^ a) >= wb &&
  popcnt n (x ^^^ b) >= d && popcnt n (x ^^^ c) >= d

def checkRootFast (n need d p q r0 r1 r2 r3 : Nat) (allPts : BTree Nat) : Cert → Bool
  | .S =>
    let (m, _) := filterTreeCount (rootPred n d p q r0 r1 r2 r3) allPts
    Nat.blt m need
  | .C cols =>
    let (m, ptsTree) := filterTreeCount (rootPred n d p q r0 r1 r2 r3) allPts
    let allMask := (1 <<< m) - 1
    let a := aMask d
    let b := bMask d p q
    let c := cMask d p q r0 r1 r2 r3
    match need with
    | 0 => false
    | need' + 1 => checkColsCoverDirect n d a b c ptsTree need' allMask 0 cols
  | cert =>
    let (m, ptsTree) := filterTreeCount (rootPred n d p q r0 r1 r2 r3) allPts
    let a := aMask d
    let b := bMask d p q
    let c := cMask d p q r0 r1 r2 r3
    let pa := buildPaTree n d a b c ptsTree 0 ptsTree
    let allMask := (1 <<< m) - 1
    checkCert pa m [] m need allMask cert

def forState {σ : Type} (bound : Nat) (f : Nat → σ → Option σ) : Nat → σ → Option σ
  | 0, s => some s
  | rem + 1, s =>
    match f (bound - 1 - rem) s with
    | some s' => forState bound f rem s'
    | none => none

def checkAllRoots (n need : Nat) (allPts : BTree Nat) (certs : BTree Cert) (numRoots : Nat) : Bool :=
  let res :=
    forState n (fun d st =>
      if d < 2 then some st else
      let a := aMask d
      forState (d / 2 + 1) (fun p st =>
        if p < 1 then some st else
        forState (n - d + 1) (fun q st =>
          if q < 1 then some st else
          let wb := p + q
          if wb < d || d - p + q < d || wb >= n then some st else
          let b := bMask d p q
          forState (p + 1) (fun r0 st =>
            forState (d - p + 1) (fun r1 st =>
              forState (q + 1) (fun r2 st =>
                forState (n - d - q + 1) (fun r3 st =>
                  let wc := r0 + r1 + r2 + r3
                  if wc < wb || wc >= n then some st else
                  let c := cMask d p q r0 r1 r2 r3
                  if c == 0 || c == a || c == b then some st else
                  if !(acute3Zero a c && acute3Zero b c && acute3Mask a b c) then some st else
                  if popcnt n (c ^^^ a) < wb || popcnt n (c ^^^ b) < d then some st else
                  let cert := treeGet .S certs st
                  if checkRootFast n need d p q r0 r1 r2 r3 allPts cert then some (st + 1) else none
                ) (n - d - q + 1) st
              ) (q + 1) st
            ) (d - p + 1) st
          ) (p + 1) st
        ) (n - d + 1) st
      ) (d / 2 + 1) st
    ) n 0
  res == some numRoots

end ExactVerifier

section Certificates4to7

def certs4Tree : BTree Cert :=
  (.node 2 (.node 1 (.leaf .S) (.leaf .S)) (.node 1 (.leaf .S) (.leaf .S)))
def certs4Count : Nat := 4

def certs5Tree : BTree Cert :=
  (.node 5 (.node 2 (.node 1 (.leaf .S) (.leaf .S)) (.node 1 (.leaf .S) (.node 1 (.leaf (.C [3, 4])) (.leaf (.C [5, 2]))))) (.node 3 (.node 1 (.leaf .S) (.node 1 (.leaf .S) (.leaf .S))) (.node 1 (.leaf (.C [3, 4])) (.node 1 (.leaf .S) (.leaf .S)))))
def certs5Count : Nat := 11

def certs6Tree : BTree Cert :=
  (.node 14 (.node 7 (.node 3 (.node 1 (.leaf .S) (.node 1 (.leaf (.C [17, 6, 40])) (.leaf .S))) (.node 2 (.node 1 (.leaf .S) (.leaf (.C [35, 12, 80]))) (.node 1 (.leaf (.C [28, 33, 194])) (.leaf .S)))) (.node 3 (.node 1 (.leaf (.C [56, 196, 771])) (.node 1 (.leaf .S) (.leaf .S))) (.node 2 (.node 1 (.leaf .S) (.leaf .S)) (.node 1 (.leaf (.C [325, 130, 40, 16])) (.leaf (.C [97, 24, 134])))))) (.node 7 (.node 3 (.node 1 (.leaf (.C [12, 17, 2])) (.node 1 (.leaf .S) (.leaf .S))) (.node 2 (.node 1 (.leaf .S) (.leaf (.C [3, 12, 16]))) (.node 1 (.leaf .S) (.leaf (.C [97, 18, 4, 8]))))) (.node 3 (.node 1 (.leaf .S) (.node 1 (.leaf .S) (.leaf .S))) (.node 2 (.node 1 (.leaf .S) (.leaf (.C [14, 17]))) (.node 1 (.leaf .S) (.leaf .S))))))
def certs6Count : Nat := 28

def certs7Tree : BTree Cert :=
  (.node 32 (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf .S) (.leaf (.B 11 (.C [145, 8232, 4416, 518, 1024]) (.C [1072, 4416, 518])))) (.node 1 (.leaf (.C [321, 1552, 2180, 10, 32])) (.leaf .S))) (.node 2 (.node 1 (.leaf .S) (.leaf (.P 0 (.B 12 (.C [290, 16464, 8832, 1036, 2048]) (.C [2144, 8832, 1036]))))) (.node 1 (.leaf (.P 2 (.B 11 (.C [24586, 197632, 295057, 352, 4608]) (.C [208, 73761, 49920])))) (.leaf (.C [216, 1792, 2081, 12292, 2]))))) (.node 4 (.node 2 (.node 1 (.leaf .S) (.leaf (.B 18 (.B 19 (.C [3145784, 12583108, 3843, 16891904, 33697792]) (.C [33555216, 135296, 29360192, 114688])) (.C [16778048, 81952, 36700176, 143360])))) (.node 1 (.leaf (.C [58, 65732, 25856, 6656, 32769])) (.leaf .S))) (.node 2 (.node 1 (.leaf .S) (.leaf (.B 7 (.C [1538, 2052, 17, 32, 328]) (.C [2118, 560, 1024])))) (.node 1 (.leaf .S) (.leaf .S))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (.B 8 (.B 0 (.B 4 (.C [14848, 3277824, 16891904, 262278, 46661736]) (.C [50184, 8462404, 917506, 1048576])) (.C [51208, 786946, 23068848, 4096])) (.C [12288, 49152, 786432, 3145728]))) (.leaf (.P 12 (.P 13 (.P 14 (.B 10 (.C [22, 9, 352, 128, 2560]) (.C [29, 448, 512]))))))) (.node 1 (.leaf (.B 11 (.B 15 (.C [1049, 266752, 196640, 24838, 192]) (.C [74752, 131296, 4102])) (.C [208, 90112, 800, 32768]))) (.leaf (.C [864, 98436, 157698, 5121, 24])))) (.node 2 (.node 1 (.leaf (.C [24, 33, 2, 4])) (.leaf (.C [547, 140, 272, 64]))) (.node 1 (.leaf (.C [41280, 131208, 23040, 66564, 51])) (.leaf .S)))) (.node 4 (.node 2 (.node 1 (.leaf .S) (.leaf .S)) (.node 1 (.leaf .S) (.leaf (.C [268313, 1154, 548, 49472, 204800])))) (.node 2 (.node 1 (.leaf (.C [97, 896, 6148, 9234, 8])) (.leaf (.C [12, 48, 65, 2]))) (.node 1 (.leaf (.C [3, 12, 48])) (.leaf .S)))))) (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf .S) (.leaf (.C [3, 12, 48, 64]))) (.node 1 (.leaf .S) (.leaf (.B 29 (.B 0 (.B 12 (.B 26 (.B 1 (.C [248, 268527616, 2131716, 193200128, 5898240]) (.C [168, 42336256, 99584, 268435460])) (.C [5243394, 84096, 1284, 33947648])) (.C [201326648, 2196736, 5898240, 512])) (.B 7 (.C [201326616, 6292224, 16783362, 33554436]) (.C [4196354, 2097412, 251658240]))) (.C [20608, 50333696, 9830400, 4]))))) (.node 2 (.node 1 (.leaf (.C [1572977, 24706, 98564, 7680, 393224])) (.leaf (.C [262376, 276, 35328, 13313, 212994]))) (.node 1 (.leaf .S) (.leaf (.C [262384, 1036, 14336, 49409, 197122]))))) (.node 4 (.node 2 (.node 1 (.leaf .S) (.leaf (.C [785, 3106, 12356, 49288]))) (.node 1 (.leaf .S) (.leaf .S))) (.node 2 (.node 1 (.leaf (.B 28 (.B 12 (.B 32 (.B 17 (.B 9 (.B 34 (.B 11 (.B 27 (.B 2 (.C [69207059, 24960, 11866734592, 546045960, 98400]) (.C [536937568, 75522304, 1097859074, 2181038080])) (.C [24960, 3145731, 2684355616, 12845056])) (.C [98400, 3145731, 109060096, 541327360])) (.C [10, 320, 81920, 2621440])) (.B 26 (.C [3145731, 50364416, 134742028, 8658944]) (.C [17858560, 786444]))) (.C [3145731, 786444, 3221228160, 536871968])) (.C [134219788, 1073742208, 16875520, 3145728])) (.C [8544256, 16875520, 4980736, 3145728])) (.C [536871520, 1073742208, 4980736, 3145728]))) (.leaf (.C [835842, 2097273, 1245700, 15488]))) (.node 1 (.leaf (.C [1163393, 2097274, 918020, 15616])) (.leaf (.C [1049409, 319616, 589852, 7200, 131074])))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (.C [28, 35])) (.leaf (.C [1569, 274, 68, 136]))) (.node 1 (.leaf .S) (.leaf .S))) (.node 2 (.node 1 (.leaf (.C [21, 42])) (.leaf .S)) (.node 1 (.leaf (.C [42, 85])) (.leaf .S)))) (.node 4 (.node 2 (.node 1 (.leaf .S) (.leaf .S)) (.node 1 (.leaf .S) (.leaf .S))) (.node 2 (.node 1 (.leaf (.C [3, 12, 48, 192])) (.leaf .S)) (.node 1 (.leaf (.C [225, 18, 4, 8])) (.node 1 (.leaf .S) (.leaf .S))))))))
def certs7Count : Nat := 65


def allPts4 : BTree Nat := allMaskTree 4 0
def allPts5 : BTree Nat := allMaskTree 5 0
def allPts6 : BTree Nat := allMaskTree 6 0
def allPts7 : BTree Nat := allMaskTree 7 0

theorem verify4 : checkAllRoots 4 2 allPts4 certs4Tree certs4Count = true := by decide
theorem verify5 : checkAllRoots 5 3 allPts5 certs5Tree certs5Count = true := by decide
theorem verify6 : checkAllRoots 6 5 allPts6 certs6Tree certs6Count = true := by decide
theorem verify7 : checkAllRoots 7 6 allPts7 certs7Tree certs7Count = true := by decide

end Certificates4to7

end CubicAcuteSets

end
