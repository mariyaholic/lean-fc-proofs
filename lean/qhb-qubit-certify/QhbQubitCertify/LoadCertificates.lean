module

public import QhbQubitCertify.Certificates
public import QhbQubitCertify.ReflectCerts

@[expose] public section

namespace QhbQubitCertify
namespace Load

/-- Numerators and denominators in S37, S48, S50, S51 and S54. The last
denominator includes the factor for the one-sided edge in S46. -/
def targetNum (t s : Nat) := (18*t-5*s-1)^2
def targetDen (t s : Nat) := 8*t*(16*t-5*s-1)
def nodeNum (t r : Nat) := 3*(r+4*t-1)*(2*r+12*t-3)
def nodeDen (t r : Nat) := (r+12*t-3)^2
def edgeNum (t r : Nat) := 9*(r+8*t)*(r+4*t-1)
def edgeDen (t r : Nat) := (r+12*t+1)^2
def geomNum (r : Nat) := 2*r
def geomDen (t r : Nat) := 3*(r+8*t-2)
def endNum (t r : Nat) := 9*(r+8*t-1)*(r+4*t-1)
def endDen (t s r : Nat) := (s+1)*(r+12*t-1)^2
def slack (t s r : Nat) := targetNum t s * nodeDen t r - targetDen t s * nodeNum t r
def endSlack (t s r : Nat) :=
  slack t s r * endDen t s r - targetDen t s * nodeDen t r * endNum t r

private theorem internal_substitution (t s r x y : Nat)
    (hx : r=x+2) (hy : s=y+4) (ht : s+r=2*t) :
    targetNum t s = (9*x+4*y+33)^2 ∧
    targetDen t s = 4*(x+y+6)*(8*x+3*y+27) ∧
    nodeNum t r = 3*(3*x+2*y+13)*(8*x+6*y+37) ∧
    nodeDen t r = (7*x+6*y+35)^2 ∧
    edgeNum t r = 9*(5*x+4*y+26)*(3*x+2*y+13) ∧
    edgeDen t r = (7*x+6*y+39)^2 ∧
    geomNum r = 2*(x+2) ∧ geomDen t r = 3*(5*x+4*y+24) := by
  unfold targetNum targetDen nodeNum nodeDen edgeNum edgeDen geomNum geomDen
  repeat' apply And.intro
  all_goals repeat' first | congr 1 <;> done | congr 1 <;> omega | omega

/-- The coefficient identities S56 and S58 pay for the ordinary edges at
an internal node after clearing all denominators. -/
theorem internal_certificate (t s r : Nat) (hs : 4 ≤ s) (hr : 2 ≤ r) (ht : s+r=2*t) :
    slack t s r + targetDen t s * nodeNum t r = targetNum t s * nodeDen t r ∧
    (targetDen t s * nodeDen t r * edgeNum t r)^2 * geomNum r ≤
      (slack t s r * edgeDen t r)^2 * geomDen t r := by
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨hT, hQ, hA, hD, hB, hF, hG, hJ⟩ :=
    internal_substitution t s r x y (by omega) (by omega) ht
  have p := p1_identity x y
  have balance : p1 x y + targetDen t s * nodeNum t r = targetNum t s * nodeDen t r := by
    rw [hT,hQ,hA,hD]
    grind only
  have hu : slack t s r = p1 x y := by unfold slack; omega
  rw [hu]
  constructor
  · exact balance
  · rw [hQ,hD,hB,hG,hF,hJ]
    have cert := p2_identity x y
    generalize x+y+6 = a, 8*x+3*y+27 = b, 7*x+6*y+35 = c,
      5*x+4*y+26 = d, 3*x+2*y+13 = e, x+2 = f, 7*x+6*y+39 = g,
      5*x+4*y+24 = h, p1 x y = u, p2 x y = v at cert ⊢
    grind only

private theorem end_substitution (t s r x y : Nat)
    (hx : r=x+3) (hy : s=y+7) (ht : s+r=2*t) :
    targetNum t s = (9*x+4*y+54)^2 ∧
    targetDen t s = 4*(x+y+10)*(8*x+3*y+44) ∧
    nodeNum t r = 3*(3*x+2*y+22)*(8*x+6*y+63) ∧
    nodeDen t r = (7*x+6*y+60)^2 ∧
    edgeNum t r = 9*(5*x+4*y+43)*(3*x+2*y+22) ∧
    edgeDen t r = (7*x+6*y+64)^2 ∧
    geomNum r = 2*(x+3) ∧ geomDen t r = 3*(5*x+4*y+41) ∧
    endNum t r = 9*(5*x+4*y+42)*(3*x+2*y+22) ∧
    endDen t s r = (y+8)*(7*x+6*y+62)^2 := by
  unfold targetNum targetDen nodeNum nodeDen edgeNum edgeDen geomNum geomDen endNum endDen
  repeat' apply And.intro
  all_goals repeat' first | congr 1 <;> done | congr 1 <;> omega | omega

  rw [show s+1=y+8 by omega, show r+12*t-1=7*x+6*y+62 by omega]

/-- S62 and S63 cover the endpoint with one ordinary edge and one special edge. -/
theorem endpoint_certificate (t s r : Nat) (hs : 7 ≤ s) (hr : 3 ≤ r) (ht : s+r=2*t) :
    endSlack t s r + targetDen t s * nodeDen t r * endNum t r =
      slack t s r * endDen t s r ∧
    (targetDen t s * nodeDen t r * endDen t s r * edgeNum t r)^2 * geomNum r ≤
      (2*endSlack t s r * edgeDen t r)^2 * geomDen t r := by
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨hT, hQ, hA, hD, hB, hF, hG, hJ, hH, hI⟩ :=
    end_substitution t s r x y (by omega) (by omega) ht
  have p := p3_identity x y
  have balance : p3 x y + (targetDen t s * nodeNum t r) * endDen t s r +
        targetDen t s * nodeDen t r * endNum t r =
      targetNum t s * nodeDen t r * endDen t s r := by
    rw [hT,hQ,hA,hD,hH,hI]
    generalize x+y+10 = a, 8*x+3*y+44 = b, 3*x+2*y+22 = c,
      8*x+6*y+63 = d, 7*x+6*y+60 = e, 5*x+4*y+42 = f, y+8 = g,
      7*x+6*y+62 = h, 9*x+4*y+54 = j, p3 x y = u at p ⊢
    grind only
  have S := (internal_certificate t s r (by omega) (by omega) ht).1
  have S' := congrArg (fun z => z * endDen t s r) S
  simp only [Nat.add_mul] at S'
  have eq : p3 x y + targetDen t s * nodeDen t r * endNum t r = slack t s r * endDen t s r := by omega
  have hu : endSlack t s r = p3 x y := by unfold endSlack; omega
  rw [hu]
  constructor
  · exact eq
  · rw [hQ,hD,hI,hB,hG,hF,hJ]
    have cert := p4_identity x y
    generalize x+y+10 = a, 8*x+3*y+44 = b, 7*x+6*y+60 = c, y+8 = j,
      7*x+6*y+62 = k, 5*x+4*y+43 = d, 3*x+2*y+22 = e, x+3 = f,
      7*x+6*y+64 = g, 5*x+4*y+41 = h, p3 x y = u, p4 x y = v at cert ⊢
    grind only

end Load
end QhbQubitCertify

end
