module

public import QhbQubitCertify.ChainBounds
public import QhbQubitCertify.EdgeWeights

@[expose] public section

namespace QhbQubitCertify
open Load

/-- Assemble the local row and edge estimates into the even-support chain. -/
theorem boundary_charge_even (t m r : Nat) (ht : 0 < t) (hs : 4 ≤ 2*m)
    (hr : 2 ≤ r) (htr : 2*m+r=2*t)
    (geom : ∀ i, i<m → geomDen t r * middleWeight (6*t-2) (2*m) t (2*i+1)^2 ≤
      geomNum r * (boundaryNodeWeight (6*t-2) (2*m) t (2*i) *
        boundaryNodeWeight (6*t-2) (2*m) t (2*(i+1)))) :
    targetDen t (2*m) * intersection (6*t-1) (2*m) t ≤
      targetNum t (2*m) * shellIntersection (6*t-2) (2*m) t := by
  rw [even_overlap_chain _ m t (by omega), even_boundary_chain _ m t (by omega)]
  apply even_chain_bound t (2*m) r m ht hs hr htr
  · intro i hi
    apply node_row_load t (2*m) r (2*i) ht htr <;> omega
  · intro i hi
    apply ordinary_row_load t (2*m) r (2*i+1) ht htr <;> omega
  · exact geom

/-- Assemble the local estimates into the odd-support chain, including its
one-sided edge. -/
theorem boundary_charge_odd (t m r : Nat) (ht : 0 < t) (hs : 7 ≤ 2*m+1)
    (hr : 3 ≤ r) (htr : 2*m+1+r=2*t)
    (geom : ∀ i, i<m → geomDen t r * middleWeight (6*t-2) (2*m+1) t (2*(i+1))^2 ≤
      geomNum r * (boundaryNodeWeight (6*t-2) (2*m+1) t (2*i+1) *
        boundaryNodeWeight (6*t-2) (2*m+1) t (2*(i+1)+1))) :
    targetDen t (2*m+1) * intersection (6*t-1) (2*m+1) t ≤
      targetNum t (2*m+1) * shellIntersection (6*t-2) (2*m+1) t := by
  rw [odd_overlap_chain _ m t (by omega), odd_boundary_chain _ m t (by omega)]
  apply odd_chain_bound t (2*m+1) r m ht hs hr htr
  · intro i hi
    apply node_row_load t (2*m+1) r (2*i+1) ht htr <;> omega
  · intro i hi
    apply ordinary_row_load t (2*m+1) r (2*(i+1)) ht htr <;> omega
  · exact geom
  · have h := special_row_load t (2*m+1) r ht htr (by omega)
    have hw := special_edge_weight (6*t-2) (2*m+1) t (by omega) (by omega) (by omega) (by omega)
    have hh := Nat.mul_le_mul_left (2*m+1+1) h
    have hh' : endDen t (2*m+1) r * overlapTypeRow (6*t-1) (2*m+1) t 0 ≤
        endNum t r * ((2*m+1+1) * middleWeight (6*t-2) (2*m+1) t 0) := by
      simpa only [endDen, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hh
    rw [hw] at hh'
    simpa using hh'

/-- The local geometry estimates give the standard boundary charge throughout
the interior range of even and odd separations. -/
theorem boundary_charge_interior_of_geometry (t s r : Nat) (ht : 0 < t)
    (htr : s+r=2*t)
    (cases : (4≤s ∧ s%2=0 ∧ 2≤r) ∨ (7≤s ∧ s%2=1 ∧ 3≤r))
    (geom : ∀ c, 1≤c → c<s → c%2≠s%2 →
      geomDen t r * middleWeight (6*t-2) s t c^2 ≤
      geomNum r * (boundaryNodeWeight (6*t-2) s t (c-1) *
        boundaryNodeWeight (6*t-2) s t (c+1))) :
    targetDen t s * intersection (6*t-1) s t ≤
      targetNum t s * shellIntersection (6*t-2) s t := by
  rcases cases with ⟨hs, hp, hr⟩ | ⟨hs, hp, hr⟩
  · obtain ⟨m, rfl⟩ : ∃ m, s=2*m := ⟨s/2, by omega⟩
    apply boundary_charge_even t m r ht hs hr htr
    intro i hi
    have h := geom (2*i+1) (by omega) (by omega) (by omega)
    have a : 2*i+1-1=2*i := by omega
    have b : 2*i+1+1=2*(i+1) := by omega
    simpa only [a,b] using h
  · obtain ⟨m, rfl⟩ : ∃ m, s=2*m+1 := ⟨s/2, by omega⟩
    apply boundary_charge_odd t m r ht hs hr htr
    intro i hi
    have h := geom (2*(i+1)) (by omega) (by omega) (by omega)
    have a : 2*(i+1)-1=2*i+1 := by omega
    have b : 2*(i+1)+1=2*(i+1)+1 := rfl
    simpa only [a,b] using h

/-- The standard boundary charge for all interior even and odd chains. -/
theorem boundary_charge_interior (t s r : Nat) (htr : s+r=2*t)
    (cases : (4≤s ∧ s%2=0 ∧ 2≤r) ∨ (7≤s ∧ s%2=1 ∧ 3≤r)) :
    targetDen t s * intersection (6*t-1) s t ≤
      targetNum t s * shellIntersection (6*t-2) s t := by
  have ht : 0<t := by rcases cases with ⟨hs, _, _⟩ | ⟨hs, _, _⟩ <;> omega
  apply boundary_charge_interior_of_geometry t s r ht htr cases
  intro c hc hcs hp
  exact ordinary_edge_geometry t s r c ht htr hc hcs hp

end QhbQubitCertify

end
