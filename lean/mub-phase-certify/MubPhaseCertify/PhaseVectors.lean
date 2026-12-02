module

public import Init

/-! Explicit phase exponents from arXiv:2609.40311v1.  Exponents are in
    units of π/6; row and basis indices are zero-based. -/

@[expose] public section

namespace MubPhaseCertify
namespace PhaseVectors

def d12 (a r : Nat) : Int :=
  let w2 : Array Int := #[0,2,5,2,2,4,5,0,0,0,5,4]
  let w3 : Array Int := #[0,5,5,2,4,3,5,0,0,3,1,0]
  let w4 : Array Int := #[0,3,5,5,2,3,3,3,2,5,5,3]
  2 * (match a with
    | 1 => w2[r]!
    | 2 => w3[r]!
    | 3 => w4[r]!
    | _ => 0)

def d36uv (r : Nat) : Int × Int :=
  let x : Int := (r / 12) % 3
  let z : Int := (r / 4) % 3
  let y1 : Int := (r / 2) % 2
  let y2 : Int := r % 2
  let u := ((z+1)*y1 + (z-1)*y2)^2 - x*(x+z)
  let v := z*(z-x)
  (4*u, 6*y1*y2 + 4*v)

def d36 (a r : Nat) : Int :=
  let (u, v) := d36uv r
  match a with
  | 1 => u
  | 2 => -v
  | 3 => u-v
  | 4 => 2*u
  | 5 => 2*u+v
  | _ => 0

def d48 (a r : Nat) : Int :=
  let z := r / 16
  let y1 : Int := (r / 8) % 2
  let y2 : Int := (r / 4) % 2
  let y3 : Int := (r / 2) % 2
  let y4 : Int := r % 2
  let (s, t) := match a with
    | 1 => (y3*y4, match z with | 0 => (y1-y2)^2 | 1 => y1 | _ => 1+y2)
    | 2 => (y1*(y2+y4)+y2*y3, match z with | 0 => 2 | 1 => (y2-y4)^2 | _ => y2-y4)
    | 3 => (y1*(y2+y3+y4), match z with | 0 => (y2-y3)^2 | 1 => -y3 | _ => y2-1)
    | 4 => ((y1+y2)*y3+y2*y4, match z with | 0 => (y1-y2)^2-1 | 1 => 0 | _ => y2-y1)
    | _ => (0,0)
  6*s + 4*t

def d96 (a r : Nat) : Int :=
  let y1 : Int := (r / 16) % 2
  let y2 : Int := (r / 8) % 2
  let y3 : Int := (r / 4) % 2
  let y4 : Int := (r / 2) % 2
  let y5 : Int := r % 2
  let (i, s) := match a with
    | 1 => (y3, y1*y4 + y5*(y1+y3+y4))
    | 2 => (y2+y5, y4*(y1+y2+y3))
    | 3 => (y1+y2+y5, y1*(y3+y4)+y5*(y2+y4))
    | 4 => (y1+y4, y1*y3+y5*(y1+y2))
    | _ => (0,0)
  d48 a (r/2) + 3*i + 6*s

def d192 (a r : Nat) : Int :=
  let y1 : Int := (r / 32) % 2
  let y2 : Int := (r / 16) % 2
  let y3 : Int := (r / 8) % 2
  let y4 : Int := (r / 4) % 2
  let y5 : Int := (r / 2) % 2
  let y6 : Int := r % 2
  let l := match a with
    | 1 => y3 | 2 => y2+y5 | 3 => y1+y2+y5 | 4 => y1+y4 | _ => 0
  d96 a (r/2) + 6*y6*l

def d108 (a r : Nat) : Int :=
  let x : Int := (r / 36) % 3
  let z : Int := (r / 12) % 3
  let t : Int := (r / 4) % 3
  let old := 12 * (r / 36) + 4 * ((r / 12) % 3) + r % 4
  let (u, v) := d36uv old
  match a with
  | 1 => u + 4*t^2
  | 2 => -v + 4*(t-z)^2
  | 3 => u-v - 4*t^2
  | 4 => 2*u - 4*(t-z)^2
  | 5 => 2*u+v - 4*(t+x)^2
  | _ => 0

end PhaseVectors
end MubPhaseCertify
