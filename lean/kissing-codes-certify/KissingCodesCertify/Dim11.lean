module

public import KissingCodesCertify.QSqrt2

@[expose] public section

namespace KissingCodesCertify

/-- Four support coordinates, packed in four hexadecimal digits. -/
def dim11Support (i : Nat) : Nat :=
  match i with
  | 0 => 25616
  | 1 => 25888
  | 2 => 30256
  | 3 => 21537
  | 4 => 29745
  | 5 => 30002
  | 6 => 33296
  | 7 => 34388
  | 8 => 33840
  | 9 => 34657
  | 10 => 34640
  | 11 => 34354
  | 12 => 34097
  | 13 => 34626
  | 14 => 38160
  | 15 => 38466
  | 16 => 38720
  | 17 => 38449
  | 18 => 37664
  | 19 => 38757
  | 20 => 38689
  | 21 => 38211
  | 22 => 42016
  | 23 => 42577
  | 24 => 42768
  | 25 => 42563
  | 26 => 42288
  | 27 => 42850
  | 28 => 41761
  | 29 => 42836
  | _ => 0

def dim11Pair (i : Nat) : Nat × Nat :=
  match i with
  | 0 => (0, 6)
  | 1 => (1, 4)
  | 2 => (2, 5)
  | _ => (3, 7)

def dim11Frame (j k : Nat) : Int :=
  match j, k with
  | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => 2
  | 1, 0 => 2 | 1, 1 => -2 | 1, 2 => -1
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => -2
  | _, _ => 0

def dim11Sign (bits k : Nat) : Int := if (bits / 2 ^ k) % 2 = 0 then 1 else -1

def dim11SupportCoord (support bits c : Nat) : Int :=
  let p := dim11Support support
  if p % 16 = c then 3 * dim11Sign bits 0
  else if (p / 16) % 16 = c then 3 * dim11Sign bits 1
  else if (p / 256) % 16 = c then 3 * dim11Sign bits 2
  else if (p / 4096) % 16 = c then 3 * dim11Sign bits 3
  else 0

/-- Coordinates are three times the Appendix's coordinates. -/
def dim11Point (i : Fin 604) (c : Fin 11) : QSqrt2 :=
  let n := i.val
  let k := c.val
  if n < 16 then
    ⟨if k = n / 2 then 6 * dim11Sign n 0 else 0, 0⟩
  else if n < 496 then
    let q := n - 16
    ⟨dim11SupportCoord (q / 16) (q % 16) k, 0⟩
  else if n < 592 then
    let q := n - 496
    let pair := dim11Pair (q / 24)
    let j := (q / 8) % 3
    let signs := q % 8
    ⟨if k = pair.1 then 3 * dim11Sign signs 0
      else if k = pair.2 then 3 * dim11Sign signs 1 else 0,
     if 8 ≤ k then dim11Sign signs 2 * dim11Frame j (k - 8) else 0⟩
  else
    let q := n - 592
    let ij := match q / 4 with | 0 => (0, 1) | 1 => (0, 2) | _ => (1, 2)
    ⟨0, if 8 ≤ k then dim11Sign q 0 * dim11Frame ij.1 (k - 8) +
       dim11Sign q 1 * dim11Frame ij.2 (k - 8) else 0⟩

def dim11Radius : QSqrt2 := ⟨36, 0⟩

theorem dim11_radius_positive : (0 : QSqrt2) < dim11Radius := by decide

theorem dim11_norm : ∀ i : Fin 604, dot (dim11Point i) (dim11Point i) = dim11Radius := by
  decide +kernel

end KissingCodesCertify
