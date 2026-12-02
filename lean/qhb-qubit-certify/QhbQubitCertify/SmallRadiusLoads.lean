module

public import QhbQubitCertify.Classification
public import QhbQubitCertify.LoadBounds
public import QhbQubitCertify.LowSupport

@[expose] public section

namespace QhbQubitCertify

/-- The two-ball overlap grouped by outside radius at separation two. -/
theorem intersection_types_two (m t : Nat) (h : 2+t ≤ m) :
    intersection m 2 t = 2*outsideVolume (m-2) t 1 + 14*outsideVolume (m-2) t 2 := by
  rw [intersection_types m 2 t h]
  simp [sumBelow, localTerm, choose]
  omega

/-- The two-ball overlap grouped by outside radius at separation three. -/
theorem intersection_types_three (m t : Nat) (h : 3+t ≤ m) :
    intersection m 3 t = 18*outsideVolume (m-3) t 2 + 46*outsideVolume (m-3) t 3 := by
  rw [intersection_types m 3 t h]
  simp [sumBelow, localTerm, choose]
  omega

/-- The two-ball overlap grouped by outside radius at separation five. -/
theorem intersection_types_five (m t : Nat) (h : 5+t ≤ m) :
    intersection m 5 t = 80*outsideVolume (m-5) t 3 +
      490*outsideVolume (m-5) t 4 + 454*outsideVolume (m-5) t 5 := by
  rw [intersection_types m 5 t h]
  simp [sumBelow, localTerm, choose]
  omega

/-- The balanced boundary types at separation two. -/
theorem boundary_types_two (m t : Nat) (hm : 2 ≤ m) (ht : 2 ≤ t)
    (hk : t-1 ≤ m-2) :
    shellIntersection m 2 t = 2*shell (m-2) (t-1) + 4*shell (m-2) (t-2) := by
  have h0 := boundaryTypeRow_balanced m 2 t 0 (by omega) (by decide) (by omega) (by omega)
  have h2 := boundaryTypeRow_balanced m 2 t 2 (by omega) (by decide) (by omega) (by omega)
  rw [boundary_node_decomposition m 2 t hm]
  simp [sumBelow, h0, h2, choose]

/-- The balanced boundary types at separation three. -/
theorem boundary_types_three (m t : Nat) (hm : 3 ≤ m) (ht : 3 ≤ t)
    (hk : t-2 ≤ m-3) :
    shellIntersection m 3 t = 12*shell (m-3) (t-2) + 8*shell (m-3) (t-3) := by
  have h1 := boundaryTypeRow_balanced m 3 t 1 (by omega) (by decide) (by omega) (by omega)
  have h3 := boundaryTypeRow_balanced m 3 t 3 (by omega) (by decide) (by omega) (by omega)
  rw [boundary_node_decomposition m 3 t hm]
  simp [sumBelow, h1, h3, choose]

/-- The balanced boundary types at separation five. -/
theorem boundary_types_five (m t : Nat) (hm : 5 ≤ m) (ht : 5 ≤ t)
    (hk : t-3 ≤ m-5) :
    shellIntersection m 5 t = 60*shell (m-5) (t-3) +
      160*shell (m-5) (t-4) + 32*shell (m-5) (t-5) := by
  have h1 := boundaryTypeRow_balanced m 5 t 1 (by omega) (by decide) (by omega) (by omega)
  have h3 := boundaryTypeRow_balanced m 5 t 3 (by omega) (by decide) (by omega) (by omega)
  have h5 := boundaryTypeRow_balanced m 5 t 5 (by omega) (by decide) (by omega) (by omega)
  rw [boundary_node_decomposition m 5 t hm]
  simp [sumBelow, h1, h3, h5, choose]

private theorem two_volume_comparison (Q P g b c k V W S T : Nat)
    (hg : 0 < g) (hc : 0 < c)
    (hv : g*V ≤ b*S) (hw : g*W ≤ b*T) (hs : k*S = c*T)
    (hp : Q*b*(c+7*k) ≤ P^2*g*(c+2*k)) :
    Q*(2*V+14*W) ≤ P^2*(2*S+4*T) := by
  have h0 : g*(2*V+14*W) ≤ 2*b*S+14*b*T := by
    have h1 := Nat.mul_le_mul_left 2 hv
    have h2 := Nat.mul_le_mul_left 14 hw
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at *
    omega
  have h1 := Nat.mul_le_mul_left (c*Q) h0
  have h2 := Nat.mul_le_mul_right (2*S) hp
  apply Nat.le_of_mul_le_mul_left (c := c*g) _ (Nat.mul_pos hc hg)
  calc
    (c*g)*(Q*(2*V+14*W)) = (c*Q)*(g*(2*V+14*W)) := by ac_rfl
    _ ≤ (c*Q)*(2*b*S+14*b*T) := h1
    _ = 2*Q*b*(c*S+7*(c*T)) := by
      simp only [Nat.mul_add]
      ac_rfl
    _ = 2*Q*b*(c*S+7*(k*S)) := by rw [hs]
    _ = 2*Q*b*(c+7*k)*S := by simp only [Nat.mul_add, Nat.add_mul]; ac_rfl
    _ ≤ 2*P^2*g*(c+2*k)*S := by
      simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h2
    _ = 2*P^2*g*(c*S+2*(k*S)) := by simp only [Nat.mul_add, Nat.add_mul]; ac_rfl
    _ = 2*P^2*g*(c*S+2*(c*T)) := by rw [hs]
    _ = (c*g)*(P^2*(2*S+4*T)) := by
      change 2*P^2*g*(c*S+2*(c*T)) = (c*g)*(P^2*(2*S+(2*2)*T))
      simp only [Nat.mul_add]
      ac_rfl

/-- The separation-two boundary charge. -/
theorem boundary_charge_two (t : Nat) (ht : 2 ≤ t) :
    8*t*(16*t-11)*intersection (6*t-1) 2 t ≤
      (18*t-11)^2*shellIntersection (6*t-2) 2 t := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
  rw [Nat.add_comm 1 x] at ht ⊢
  have hx : 1 ≤ x := by omega
  let N := 6*x+2
  let g := 14*x+9
  let b := 18*x+9
  have hr : (x+g)*x ≤ x*(3*(N-x+1)) := by
    dsimp [N, g]
    have hsub : 6*x+2-x+1 = 5*x+3 := by omega
    rw [hsub]
    have he : x+(14*x+9) = 3*(5*x+3) := by omega
    rw [he, Nat.mul_comm]
    exact Nat.le_refl _
  have adj (i : Nat) (hi : i < x) : (x+g)*shell N i ≤ x*shell N (i+1) :=
    shell_ratio_below N x x g i (by dsimp [N]; omega) hi hr
  have hv := extended_ball_le_shell N x x g adj
  have hw := extended_ball_le_shell N (x-1) x g (fun i hi => adj i (by omega))
  have hv' : g*volume (N+1) x ≤ b*shell N x := by
    have he : g+4*x = b := by dsimp [g,b]; omega
    rw [he] at hv
    exact hv
  have hw' : g*volume (N+1) (x-1) ≤ b*shell N (x-1) := by
    have he : g+4*x = b := by dsimp [g,b]; omega
    rw [he] at hw
    exact hw
  have hs : x*shell N x = (15*x+9)*shell N (x-1) := by
    obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
    have h := shell_adjacent (6*(y+1)+1) y (by omega)
    have hn : 6*(y+1)+1+1-(y) = 5*(y+1)+3 := by omega
    rw [hn] at h
    have he : 3*(5*(y+1)+3) = 15*(y+1)+9 := by omega
    rw [he] at h
    simpa [N, Nat.add_assoc] using h
  have hp := lowSupport_s2 x
  have hp' : (8*(x+1)*(16*x+5))*b*((15*x+9)+7*x) ≤
      (18*x+7)^2*g*((15*x+9)+2*x) := by
    dsimp [b, g]
    have h1 : 15*x+9+7*x = 22*x+9 := by omega
    have h2 : 15*x+9+2*x = 17*x+9 := by omega
    rw [h1, h2]
    have hleft : (8*(x+1)*(16*x+5))*(18*x+9)*(22*x+9) =
        (8*(x+1)*(16*x+5))*((18*x+9)*(22*x+9)) := by ac_rfl
    have hright : (18*x+7)^2*(14*x+9)*(17*x+9) =
        (18*x+7)^2*((14*x+9)*(17*x+9)) := by ac_rfl
    rw [hleft, hright]
    omega
  have h := two_volume_comparison (8*(x+1)*(16*x+5)) (18*x+7) g b (15*x+9) x
    (volume (N+1) x) (volume (N+1) (x-1)) (shell N x) (shell N (x-1))
    (by dsimp [g]; omega) (by omega) hv' hw' hs hp'
  have hi := intersection_types_two (6*(x+1)-1) (x+1) (by omega)
  have hb := boundary_types_two (6*(x+1)-2) (x+1) (by omega) (by omega) (by omega)
  have he1 : 6*(x+1)-1-2 = N+1 := by dsimp [N]; omega
  have he2 : 6*(x+1)-2-2 = N := by dsimp [N]; omega
  rw [he1] at hi
  rw [he2] at hb
  simp only [outsideVolume, show 1 ≤ x+1 by omega, show 2 ≤ x+1 by omega,
    ite_true, show x+1-1=x by omega, show x+1-2=x-1 by omega] at hi
  rw [hi, hb]
  have hA : 16*(x+1)-11=16*x+5 := by omega
  have hB : 18*(x+1)-11=18*x+7 := by omega
  have hC : x+1-1=x := by omega
  have hD : x+1-2=x-1 := by omega
  rw [hA,hB,hC,hD]
  exact h

private theorem two_volume_comparison_general (Q P g b c k V W S T a d e f : Nat)
    (hg : 0 < g) (hc : 0 < c)
    (hv : g*V ≤ b*S) (hw : g*W ≤ b*T) (hs : k*S = c*T)
    (hp : Q*b*(a*c+d*k) ≤ P^2*g*(e*c+f*k)) :
    Q*(a*V+d*W) ≤ P^2*(e*S+f*T) := by
  have h0 : g*(a*V+d*W) ≤ b*(a*S+d*T) := by
    have h1 := Nat.mul_le_mul_left a hv
    have h2 := Nat.mul_le_mul_left d hw
    simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm] at *
    omega
  apply Nat.le_of_mul_le_mul_left (c := c*g) _ (Nat.mul_pos hc hg)
  calc
    (c*g)*(Q*(a*V+d*W)) = (c*Q)*(g*(a*V+d*W)) := by ac_rfl
    _ ≤ (c*Q)*(b*(a*S+d*T)) := Nat.mul_le_mul_left _ h0
    _ = Q*b*(a*(c*S)+d*(c*T)) := by simp only [Nat.mul_add]; ac_rfl
    _ = Q*b*(a*(c*S)+d*(k*S)) := by rw [hs]
    _ = (Q*b*(a*c+d*k))*S := by simp only [Nat.mul_add, Nat.add_mul]; ac_rfl
    _ ≤ (P^2*g*(e*c+f*k))*S := Nat.mul_le_mul_right S hp
    _ = P^2*g*(e*(c*S)+f*(k*S)) := by simp only [Nat.mul_add, Nat.add_mul]; ac_rfl
    _ = P^2*g*(e*(c*S)+f*(c*T)) := by rw [hs]
    _ = (c*g)*(P^2*(e*S+f*T)) := by simp only [Nat.mul_add]; ac_rfl

/-- The separation-three boundary charge. -/
theorem boundary_charge_three (t : Nat) (ht : 3 ≤ t) :
    8*t*(16*t-16)*intersection (6*t-1) 3 t ≤
      (18*t-16)^2*shellIntersection (6*t-2) 3 t := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
  rw [Nat.add_comm 2 x] at ht ⊢
  let N := 6*x+7
  let g := 14*x+24
  let b := 18*x+24
  have hr : (x+g)*x ≤ x*(3*(N-x+1)) := by
    dsimp [N, g]
    have he : 6*x+7-x+1=5*x+8 := by omega
    rw [he]
    have he : x+(14*x+24)=3*(5*x+8) := by omega
    rw [he, Nat.mul_comm]
    exact Nat.le_refl _
  have adj (i : Nat) (hi : i < x) : (x+g)*shell N i ≤ x*shell N (i+1) :=
    shell_ratio_below N x x g i (by dsimp [N]; omega) hi hr
  have hv := extended_ball_le_shell N x x g adj
  have hw := extended_ball_le_shell N (x-1) x g (fun i hi => adj i (by omega))
  have hv' : g*volume (N+1) x ≤ b*shell N x := by
    have he : g+4*x=b := by dsimp [g,b]; omega
    rw [he] at hv; exact hv
  have hw' : g*volume (N+1) (x-1) ≤ b*shell N (x-1) := by
    have he : g+4*x=b := by dsimp [g,b]; omega
    rw [he] at hw; exact hw
  have hs : x*shell N x = (15*x+24)*shell N (x-1) := by
    obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
    have h := shell_adjacent (6*(y+1)+6) y (by omega)
    have hn : 6*(y+1)+6+1-y=5*(y+1)+8 := by omega
    rw [hn] at h
    have he : 3*(5*(y+1)+8)=15*(y+1)+24 := by omega
    rw [he] at h
    simpa [N, Nat.add_assoc] using h
  have hp := lowSupport_s3 x
  have hp' : (8*(x+2)*(16*(x+2)-16))*b*(18*(15*x+24)+46*x) ≤
      (18*(x+2)-16)^2*g*(12*(15*x+24)+8*x) := by
    dsimp [g,b]
    have hA : 16*(x+2)-16=16*(x+1) := by omega
    have hB : 18*(x+2)-16=2*(9*x+10) := by omega
    have hC : 18*(15*x+24)+46*x=4*(79*x+108) := by omega
    have hD : 12*(15*x+24)+8*x=4*(47*x+72) := by omega
    have hE : 18*x+24=2*(9*x+12) := by omega
    have hF : 14*x+24=2*(7*x+12) := by omega
    rw [hA,hB,hC,hD,hE,hF]
    generalize x+2 = a, x+1 = c, 9*x+12 = d, 79*x+108 = e,
      9*x+10 = f, 7*x+12 = j, 47*x+72 = k at hp ⊢
    grind only
  have h := two_volume_comparison_general (8*(x+2)*(16*(x+2)-16)) (18*(x+2)-16)
    g b (15*x+24) x (volume (N+1) x) (volume (N+1) (x-1))
    (shell N x) (shell N (x-1)) 18 46 12 8
    (by dsimp [g]; omega) (by omega) hv' hw' hs hp'
  have hi := intersection_types_three (6*(x+2)-1) (x+2) (by omega)
  have hb := boundary_types_three (6*(x+2)-2) (x+2) (by omega) (by omega) (by omega)
  have he1 : 6*(x+2)-1-3=N+1 := by dsimp [N]; omega
  have he2 : 6*(x+2)-2-3=N := by dsimp [N]; omega
  rw [he1] at hi
  rw [he2] at hb
  simp only [outsideVolume, show 2 ≤ x+2 by omega, show 3 ≤ x+2 by omega,
    ite_true, show x+2-2=x by omega, show x+2-3=x-1 by omega] at hi
  rw [hi,hb]
  simpa only [show x+2-2=x by omega, show x+2-3=x-1 by omega] using h

private theorem three_volume_comparison (Q P g b c k V W U S T R : Nat)
    (hg : 0 < g) (hc : 0 < c)
    (hv : g*V ≤ b*S) (hw : g*W ≤ b*T) (hu : g*U ≤ b*R)
    (hs : k*S = c*T) (hr : c*R ≤ k*T)
    (hp : Q*b*(80*c^2+490*k*c+454*k^2) ≤
      P^2*g*(60*c^2+160*k*c)) :
    Q*(80*V+490*W+454*U) ≤ P^2*(60*S+160*T+32*R) := by
  have h0 : g*(80*V+490*W+454*U) ≤ b*(80*S+490*T+454*R) := by
    have h1 := Nat.mul_le_mul_left 80 hv
    have h2 := Nat.mul_le_mul_left 490 hw
    have h3 := Nat.mul_le_mul_left 454 hu
    calc
      g*(80*V+490*W+454*U) = 80*(g*V)+490*(g*W)+454*(g*U) := by simp only [Nat.mul_add]; ac_rfl
      _ ≤ 80*(b*S)+490*(b*T)+454*(b*R) := Nat.add_le_add (Nat.add_le_add h1 h2) h3
      _ = b*(80*S+490*T+454*R) := by simp only [Nat.mul_add]; ac_rfl
  have hr' : c^2*R ≤ k^2*S := by
    have h := Nat.mul_le_mul_left c hr
    calc
      c^2*R = c*(c*R) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
      _ ≤ c*(k*T) := h
      _ = k*(c*T) := by ac_rfl
      _ = k*(k*S) := by rw [hs]
      _ = k^2*S := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  have shellbound : c^2*(80*S+490*T+454*R) ≤
      (80*c^2+490*k*c+454*k^2)*S := by
    have hcT : c^2*T = (k*c)*S := by
      calc
        c^2*T = c*(c*T) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
        _ = c*(k*S) := by rw [hs]
        _ = (k*c)*S := by ac_rfl
    have h := Nat.mul_le_mul_left 454 hr'
    simp only [Nat.mul_add, Nat.add_mul] at *
    grind only
  have shellrhs : (60*c^2+160*k*c)*S ≤ c^2*(60*S+160*T+32*R) := by
    have hcT : c^2*T = (k*c)*S := by
      calc
        c^2*T = c*(c*T) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
        _ = c*(k*S) := by rw [hs]
        _ = (k*c)*S := by ac_rfl
    simp only [Nat.mul_add, Nat.add_mul] at *
    grind only
  apply Nat.le_of_mul_le_mul_left (c := c^2*g) _ (Nat.mul_pos (Nat.pow_pos hc) hg)
  calc
    (c^2*g)*(Q*(80*V+490*W+454*U)) = (c^2*Q)*(g*(80*V+490*W+454*U)) := by ac_rfl
    _ ≤ (c^2*Q)*(b*(80*S+490*T+454*R)) := Nat.mul_le_mul_left _ h0
    _ = (Q*b)*(c^2*(80*S+490*T+454*R)) := by ac_rfl
    _ ≤ (Q*b)*((80*c^2+490*k*c+454*k^2)*S) := Nat.mul_le_mul_left _ shellbound
    _ = (Q*b*(80*c^2+490*k*c+454*k^2))*S := by ac_rfl
    _ ≤ (P^2*g*(60*c^2+160*k*c))*S := Nat.mul_le_mul_right S hp
    _ = (P^2*g)*((60*c^2+160*k*c)*S) := by ac_rfl
    _ ≤ (P^2*g)*(c^2*(60*S+160*T+32*R)) := Nat.mul_le_mul_left _ shellrhs
    _ = (c^2*g)*(P^2*(60*S+160*T+32*R)) := by ac_rfl

/-- The separation-five boundary charge. -/
theorem boundary_charge_five (t : Nat) (ht : 5 ≤ t) :
    8*t*(16*t-26)*intersection (6*t-1) 5 t ≤
      (18*t-26)^2*shellIntersection (6*t-2) 5 t := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_comm 5 x] at ⊢
  let N := 6*x+23
  let k := x+2
  let c := 15*x+66
  let g := 14*x+64
  let b := 18*x+72
  have he : k+g=c := by dsimp [k,g,c]; omega
  have hr : (k+g)*k ≤ k*(3*(N-k+1)) := by
    dsimp [N,k,g]
    have h : 6*x+23-(x+2)+1=5*x+22 := by omega
    rw [h]
    have h : x+2+(14*x+64)=3*(5*x+22) := by omega
    rw [h, Nat.mul_comm]
    exact Nat.le_refl _
  have adj (i : Nat) (hi : i < k) : (k+g)*shell N i ≤ k*shell N (i+1) :=
    shell_ratio_below N k k g i (by dsimp [N,k]; omega) hi hr
  have hv := extended_ball_le_shell N k k g adj
  have hw := extended_ball_le_shell N (k-1) k g (fun i hi => adj i (by omega))
  have hu := extended_ball_le_shell N (k-2) k g (fun i hi => adj i (by omega))
  have hv' : g*volume (N+1) k ≤ b*shell N k := by
    have h : g+4*k=b := by dsimp [g,b,k]; omega
    rw [h] at hv; exact hv
  have hw' : g*volume (N+1) (k-1) ≤ b*shell N (k-1) := by
    have h : g+4*k=b := by dsimp [g,b,k]; omega
    rw [h] at hw; exact hw
  have hu' : g*volume (N+1) (k-2) ≤ b*shell N (k-2) := by
    have h : g+4*k=b := by dsimp [g,b,k]; omega
    rw [h] at hu; exact hu
  have hs : k*shell N k = c*shell N (k-1) := by
    have h := shell_adjacent (6*x+22) (x+1) (by omega)
    have hn : 6*x+22+1-(x+1)=5*x+22 := by omega
    rw [hn] at h
    have hc : 3*(5*x+22)=15*x+66 := by omega
    rw [hc] at h
    simpa [N,k,c, Nat.add_assoc] using h
  have hs' : c*shell N (k-2) ≤ k*shell N (k-1) := by
    have h := adj (k-2) (by dsimp [k]; omega)
    rw [he] at h
    simpa only [show k-2+1=k-1 by dsimp [k]; omega] using h
  have hp := lowSupport_s5 x
  have hp' : (8*(x+5)*(16*(x+5)-26))*b*(80*c^2+490*k*c+454*k^2) ≤
      (18*(x+5)-26)^2*g*(60*c^2+160*k*c) := by
    dsimp [g,b,k,c]
    have hA : 16*(x+5)-26=2*(8*x+27) := by omega
    have hB : 18*(x+5)-26=2*(9*x+32) := by omega
    have hC : 80*(15*x+66)^2+490*(x+2)*(15*x+66)+454*(x+2)^2 =
        4*(6451*x^2+51814*x+103744) := by
      grind only
    have hD : 60*(15*x+66)^2+160*(x+2)*(15*x+66) =
        20*(15*x+66)*(53*x+214) := by
      grind only
    have hE : 18*x+72=6*(3*x+12) := by omega
    have hF : 14*x+64=2*(7*x+32) := by omega
    have hG : 15*x+66=3*(5*x+22) := by omega
    rw [hA,hB,hC,hD,hE,hF,hG]
    have hp0 : (4*(x+5)*(8*x+27))*((3*x+12)*(6451*x^2+51814*x+103744)) ≤
        (9*x+32)^2*(5*(7*x+32)*(5*x+22)*(53*x+214)) := by omega
    clear hp
    generalize x+5 = a, 8*x+27 = d, 3*x+12 = e,
      6451*x^2+51814*x+103744 = f, 9*x+32 = j, 7*x+32 = l,
      5*x+22 = m, 53*x+214 = n at hp0 ⊢
    grind only
  have h := three_volume_comparison (8*(x+5)*(16*(x+5)-26)) (18*(x+5)-26)
    g b c k (volume (N+1) k) (volume (N+1) (k-1)) (volume (N+1) (k-2))
    (shell N k) (shell N (k-1)) (shell N (k-2))
    (by dsimp [g]; omega) (by dsimp [c]; omega) hv' hw' hu' hs hs' hp'
  have hi := intersection_types_five (6*(x+5)-1) (x+5) (by omega)
  have hb := boundary_types_five (6*(x+5)-2) (x+5) (by omega) (by omega) (by omega)
  have he1 : 6*(x+5)-1-5=N+1 := by dsimp [N]; omega
  have he2 : 6*(x+5)-2-5=N := by dsimp [N]; omega
  rw [he1] at hi
  rw [he2] at hb
  simp only [outsideVolume, show 3 ≤ x+5 by omega, show 4 ≤ x+5 by omega,
    show 5 ≤ x+5 by omega, ite_true, show x+5-3=k by dsimp [k]; omega,
    show x+5-4=k-1 by dsimp [k]; omega, show x+5-5=k-2 by dsimp [k]; omega] at hi
  rw [hi,hb]
  simpa only [show x+5-3=k by dsimp [k]; omega,
    show x+5-4=k-1 by dsimp [k]; omega, show x+5-5=k-2 by dsimp [k]; omega] using h

end QhbQubitCertify

end
