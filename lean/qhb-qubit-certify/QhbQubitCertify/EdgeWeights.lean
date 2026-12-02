module

public import QhbQubitCertify.Classification
public import QhbQubitCertify.LoadCertificates

@[expose] public section

namespace QhbQubitCertify

private theorem odd_middle (a : Nat) : choose (2*a+1) (a+1) = choose (2*a+1) a := by
  have h := choose_adjacent (2*a) a (by omega)
  have he : 2*a+1-a = a+1 := by omega
  rw [he] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < a+1) h

private theorem middle_double (a : Nat) :
    choose (2*a+2) (a+1) = 2*choose (2*a+1) a := by
  have h : choose (2*a+2) (a+1) = choose (2*a+1) a + choose (2*a+1) (a+1) := rfl
  rw [h, odd_middle]
  omega

/-- The exact ratio between an edge weight and its adjacent node weights. -/
theorem adjacent_edge_weight_identity (d a N q : Nat) (hq : q < N) :
    3*(d+1)*(N-q) * middleWeight ((d+1+2*a+1)+N) (d+1+2*a+1) (d+1+a+1+q) (d+1)^2 =
      (d+2)*(q+1) * (boundaryNodeWeight ((d+1+2*a+1)+N) (d+1+2*a+1) (d+1+a+1+q) d *
        boundaryNodeWeight ((d+1+2*a+1)+N) (d+1+2*a+1) (d+1+a+1+q) (d+2)) := by
  let s := d+1+2*a+1
  have hS : (d+1)*choose s (d+1) = 2*(a+1)*choose s d := by
    have h := choose_adjacent (s-1) d (by dsimp [s]; omega)
    have hs : s-1+1=s := by dsimp [s]
    rw [hs, show s-d=2*(a+1) by dsimp [s]; omega] at h
    exact h
  have hU : (d+2)*choose s (d+2) = (2*a+1)*choose s (d+1) := by
    have h := choose_adjacent (s-1) (d+1) (by dsimp [s]; omega)
    have hs : s-1+1=s := by dsimp [s]
    rw [hs, show s-(d+1)=2*a+1 by dsimp [s]; omega] at h
    exact h
  have hP : (a+1)*choose (2*a+1) a = (2*a+1)*choose (2*a) a := by
    rw [← odd_middle]
    simpa using choose_mul (2*a) a
  have hW : (q+1)*shell N (q+1) = 3*(N-q)*shell N q := by
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    exact shell_adjacent N q (by omega)
  have hK : (2^d)*(2^(d+2)) = (2^(d+1))*(2^(d+1)) := by
    simp only [Nat.pow_succ]
    ac_rfl
  have h := edge_weight_algebra (d+1) a N q (choose s (d+1)) (choose s d)
    (choose s (d+2)) (choose (2*a+1) a) (choose (2*a) a)
    (shell N q) (shell N (q+1)) (2^(d+1)) (2^d) (2^(d+2))
    hS (by simpa using hU) hP hW hK
  have hmid : middleWeight (s+N) s (d+1+a+1+q) (d+1) =
      choose s (d+1)*2^(d+1)*choose (2*a+1) a*shell N q := by
    simp [middleWeight, s, show (d+1+2*a+1)-(d+1)=2*a+1 by omega,
      show (2*a+1)/2=a by omega, show (2*a+1+1)/2=a+1 by omega]
    split <;> first | congr 2 <;> omega | omega
  have hl : boundaryNodeWeight (s+N) s (d+1+a+1+q) d =
      choose s d*2^d*(2*choose (2*a+1) a)*shell N (q+1) := by
    simp [boundaryNodeWeight, s, middle_double,
      show (d+1+2*a+1)%2=d%2 by omega,
      show (d+1+2*a+1)-d=2*a+2 by omega,
      show (2*a+2)/2=a+1 by omega]
    split <;> first | congr 2 <;> omega | omega
  have hr : boundaryNodeWeight (s+N) s (d+1+a+1+q) (d+2) =
      choose s (d+2)*2^(d+2)*choose (2*a) a*shell N q := by
    simp [boundaryNodeWeight, s,
      show (d+1+2*a+1)%2=(d+2)%2 by omega,
      show (d+1+2*a+1)-(d+2)=2*a by omega]
    split <;> first | congr 2 <;> omega | omega
  change 3*(d+1)*(N-q) * middleWeight (s+N) s (d+1+a+1+q) (d+1)^2 =
    (d+2)*(q+1) * (boundaryNodeWeight (s+N) s (d+1+a+1+q) d *
      boundaryNodeWeight (s+N) s (d+1+a+1+q) (d+2))
  rw [hmid, hl, hr]
  simpa only [Nat.mul_assoc, Nat.add_assoc] using h

/-- Uniform adjacent-node estimate used to charge every ordinary edge. -/
theorem ordinary_edge_geometry (t s r c : Nat) (ht : 0 < t) (hs : s+r=2*t)
    (hc : 1 ≤ c) (hcs : c < s) (hp : c%2 ≠ s%2) :
    Load.geomDen t r * middleWeight (6*t-2) s t c ^ 2 ≤
      Load.geomNum r * (boundaryNodeWeight (6*t-2) s t (c-1) *
        boundaryNodeWeight (6*t-2) s t (c+1)) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hc
  have cd : c=d+1 := by omega
  let a := (s-c)/2
  have sa : s=c+2*a+1 := by dsimp [a]; omega
  by_cases hok : c+(s-c+1)/2 ≤ t
  · let q := t-(c+a+1)
    let N := 6*t-2-s
    have half : (s-c+1)/2=a+1 := by dsimp [a]; omega
    have htq : t=c+a+1+q := by dsimp [q]; omega
    have hn : 6*t-2=s+N := by dsimp [N]; omega
    have hq : q<N := by dsimp [q,N]; omega
    have ident := adjacent_edge_weight_identity d a N q hq
    have hleft : c-1=d := by omega
    have hright : c+1=d+2 := by omega
    have htq' : t=d+1+a+1+q := by omega
    have hs' : s=d+1+2*a+1 := by omega
    rw [← hs', ← htq', ← hn, ← cd, ← hright, ← hleft] at ident
    have hsmall : 2*(q+1) ≤ r := by omega
    have hfactor : c+1 ≤ 2*c := by omega
    have hlarge : r+8*t-2 ≤ 2*(N-q) := by dsimp [N,q,a]; omega
    have hm := Nat.mul_le_mul (Nat.mul_le_mul hfactor hsmall) hlarge
    have hcoef : (3*(r+8*t-2))*((c+1)*(q+1)) ≤ (2*r)*(3*c*(N-q)) := by
      apply Nat.le_of_mul_le_mul_left (c := 2) (hc := by decide)
      calc
        _ = 3*((c+1)*(2*(q+1)))*(r+8*t-2) := by ac_rfl
        _ ≤ 3*((2*c)*r)*(2*(N-q)) := by
          simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 3 hm
        _ = _ := by ac_rfl
    apply Nat.le_of_mul_le_mul_left (c := 3*c*(N-q))
      (hc := by exact Nat.mul_pos (Nat.mul_pos (by decide) hc) (by omega))
    calc
      _ = (Load.geomDen t r)*((3*c*(N-q)) * middleWeight (6*t-2) s t c^2) := by ac_rfl
      _ = (Load.geomDen t r)*((c+1)*(q+1) * (boundaryNodeWeight (6*t-2) s t (c-1) * boundaryNodeWeight (6*t-2) s t (c+1))) := by rw [ident]
      _ = (3*(r+8*t-2)*((c+1)*(q+1))) * (boundaryNodeWeight (6*t-2) s t (c-1) * boundaryNodeWeight (6*t-2) s t (c+1)) := by simp only [Load.geomDen]; ac_rfl
      _ ≤ ((2*r)*(3*c*(N-q))) * (boundaryNodeWeight (6*t-2) s t (c-1) * boundaryNodeWeight (6*t-2) s t (c+1)) := Nat.mul_le_mul_right _ hcoef
      _ = _ := by simp only [Load.geomNum]; ac_rfl
  · have hzero : middleWeight (6*t-2) s t c = 0 := by simp [middleWeight, hok]
    simp [hzero]

end QhbQubitCertify

end
