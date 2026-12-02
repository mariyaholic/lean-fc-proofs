module

public import QhbQubitCertify.UniformLoads

@[expose] public section

namespace QhbQubitCertify
open Load

private theorem edge_payment (Q B en ed gn gd row w l r : Nat)
    (hed : 0 < ed) (hgd : 0 < gd)
    (load : ed*row ≤ en*w) (geom : gd*w^2 ≤ gn*(l*r))
    (cert : (Q*en)^2*gn ≤ (B*ed)^2*gd) :
    2*(Q*row) ≤ B*(l+r) := by
  apply ordinary_edge_charge_of_square
  apply Nat.le_of_mul_le_mul_left (c := ed^2*gd) (hc := Nat.mul_pos (Nat.pow_pos hed) hgd)
  have sq := Nat.pow_le_pow_left load 2
  calc
    _ = gd*Q^2*(ed*row)^2 := by simp only [Nat.mul_pow]; ac_rfl
    _ ≤ gd*Q^2*(en*w)^2 := Nat.mul_le_mul_left _ sq
    _ = (Q*en)^2*(gd*w^2) := by simp only [Nat.mul_pow]; ac_rfl
    _ ≤ (Q*en)^2*(gn*(l*r)) := Nat.mul_le_mul_left _ geom
    _ = ((Q*en)^2*gn)*(l*r) := by ac_rfl
    _ ≤ ((B*ed)^2*gd)*(l*r) := Nat.mul_le_mul_right _ cert
    _ = _ := by simp only [Nat.mul_pow]; ac_rfl

private theorem scale_certificate (Q B en ed gn gd v : Nat)
    (h : (Q*en)^2*gn ≤ (B*ed)^2*gd) :
    (Q*v*en)^2*gn ≤ (B*v*ed)^2*gd := by
  calc
    (Q*v*en)^2*gn = v^2*((Q*en)^2*gn) := by simp only [Nat.mul_pow]; ac_rfl
    _ ≤ v^2*((B*ed)^2*gd) := Nat.mul_le_mul_left (v^2) h
    _ = (B*v*ed)^2*gd := by simp only [Nat.mul_pow]; ac_rfl

private theorem scaled_node (a q u num den row w : Nat)
    (h : den*row ≤ num*w) (hq : q=a*den*u) :
    q*row ≤ a*num*u*w := by
  subst q
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
    Nat.mul_le_mul_left (a*u) h

private theorem unscale_bound (q tar den u C I : Nat) (hd : 0<den) (hu : 0<u)
    (h : (q*den*u)*C ≤ (tar*den*u)*I) : q*C ≤ tar*I := by
  apply Nat.le_of_mul_le_mul_left (c := den*u) (hc := Nat.mul_pos hd hu)
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

/-- S60 summed over a chain whose two endpoints have even support type. -/
theorem even_chain_bound (t s r m : Nat) (_hT : 0<t) (hs : 4≤s) (hr : 2≤r)
    (ht : s+r=2*t) (D N E W : Nat → Nat)
    (nodes : ∀ i, i<m+1 → nodeDen t r*N i ≤ nodeNum t r*D i)
    (edges : ∀ i, i<m → edgeDen t r*E i ≤ edgeNum t r*W i)
    (ratios : ∀ i, i<m → geomDen t r*(W i)^2 ≤ geomNum r*(D i*D (i+1))) :
    targetDen t s * (sumBelow (m+1) N + sumBelow m E) ≤
      targetNum t s * sumBelow (m+1) D := by
  have ⟨bal, cert⟩ := internal_certificate t s r hs hr ht
  have ed : 0 < edgeDen t r := Nat.pow_pos (by omega)
  have gd : 0 < geomDen t r := by unfold geomDen; omega
  have nd : 0 < nodeDen t r := by unfold nodeDen; apply Nat.pow_pos; omega
  have pay := chain_charge_scaled m (targetDen t s*nodeNum t r) (slack t s r) 0
    (targetNum t s * nodeDen t r) (targetDen t s * nodeDen t r) D N E 0
    (fun i hi => by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (targetDen t s) (nodes i hi))
    (fun i hi => edge_payment _ _ _ _ _ _ _ _ _ _ ed gd (edges i hi) (ratios i hi) cert)
    (by simp) (by omega) (by omega)
  exact unscale_bound _ _ _ 1 _ _ nd (by decide) (by simpa using pay)

/-- S60 at interior nodes and S65 at the odd endpoint. Each ordinary edge
receives the smaller of the two allowances. -/
theorem odd_chain_bound (t s r m : Nat) (_hT : 0<t) (hs : 7≤s) (hr : 3≤r)
    (ht : s+r=2*t) (D N E W : Nat → Nat) (X : Nat)
    (nodes : ∀ i, i<m+1 → nodeDen t r*N i ≤ nodeNum t r*D i)
    (edges : ∀ i, i<m → edgeDen t r*E i ≤ edgeNum t r*W i)
    (ratios : ∀ i, i<m → geomDen t r*(W i)^2 ≤ geomNum r*(D i*D (i+1)))
    (endpoint : endDen t s r*X ≤ endNum t r*D 0) :
    targetDen t s * (sumBelow (m+1) N + sumBelow m E + X) ≤
      targetNum t s * sumBelow (m+1) D := by
  let u := endDen t s r
  let q := targetDen t s * nodeDen t r
  let b := min (slack t s r*u) (2*endSlack t s r)
  have hu : 0<u := by dsimp [u,endDen]; apply Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have nd : 0 < nodeDen t r := by unfold nodeDen; apply Nat.pow_pos; omega
  have ed : 0 < edgeDen t r := by unfold edgeDen; apply Nat.pow_pos; omega
  have gd : 0 < geomDen t r := by unfold geomDen; omega
  have ⟨bal, cert⟩ := internal_certificate t s r (by omega) (by omega) ht
  have ⟨bal', cert'⟩ := endpoint_certificate t s r hs hr ht
  have certB : (q*u*edgeNum t r)^2*geomNum r ≤ (b*edgeDen t r)^2*geomDen t r := by
    rcases Nat.le_total (slack t s r*u) (2*endSlack t s r) with h|h
    · rw [show b=slack t s r*u by exact Nat.min_eq_left h]
      exact scale_certificate _ _ _ _ _ _ _ cert
    · rw [show b=2*endSlack t s r by exact Nat.min_eq_right h]
      exact cert'
  let a := targetDen t s*nodeNum t r*u
  let z := q*endNum t r
  let bound := targetNum t s*nodeDen t r*u
  have hbal : slack t s r*u+a=bound := by
    simpa only [Nat.add_mul] using congrArg (fun z => z*u) bal
  have hend : endSlack t s r+z=slack t s r*u := bal'
  have hb₁ : b ≤ slack t s r*u := Nat.min_le_left _ _
  have hb₂ : b ≤ 2*endSlack t s r := Nat.min_le_right _ _
  have pay := chain_charge_scaled m a b (2*z) bound (q*u) D N E X
    (fun i hi => scaled_node _ _ _ _ _ _ _ (nodes i hi) rfl)
    (fun i hi => edge_payment _ _ _ _ _ _ _ _ _ _ ed gd (edges i hi) (ratios i hi) certB)
    (by simpa only [z,u,Nat.mul_assoc] using Nat.mul_le_mul_left (2*q) endpoint)
    (by omega) (by omega)
  exact unscale_bound _ _ _ _ _ _ nd hu pay

end QhbQubitCertify

end
