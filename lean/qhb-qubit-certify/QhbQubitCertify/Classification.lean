module

public import QhbQubitCertify.ChargingBound
public import QhbQubitCertify.Monotonicity

@[expose] public section

namespace QhbQubitCertify

/-- The part of a ball overlap having exactly `c` symbols different from both
centers on their differing support. -/
def overlapTypeRow (n s t c : Nat) : Nat :=
  sumBelow (s-c+1) fun b =>
    sumBelow (n-s+1) fun k =>
      if b+c+k ≤ t ∧ s-b+k ≤ t then typeMultiplicity n s c b k else 0

/-- The corresponding row of the simultaneous boundary. -/
def boundaryTypeRow (n s t c : Nat) : Nat :=
  sumBelow (s-c+1) fun b =>
    sumBelow (n-s+1) fun k =>
      if b+c+k = t ∧ s-b+k = t then typeMultiplicity n s c b k else 0

/-- Node types have the same parity as the support size; the remaining
support types are edges between successive nodes. -/
def nodeOverlapRow (n s t c : Nat) : Nat :=
  if c % 2 = s % 2 then overlapTypeRow n s t c else 0

def edgeOverlapRow (n s t c : Nat) : Nat :=
  if c % 2 = s % 2 then 0 else overlapTypeRow n s t c

private theorem sum_congr_nat (n : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < n → f i = g i) : sumBelow n f = sumBelow n g := by
  exact Nat.le_antisymm (sumBelow_mono fun i hi => Nat.le_of_eq (h i hi))
    (sumBelow_mono fun i hi => Nat.le_of_eq (h i hi).symm)

private theorem sum_single (n a : Nat) (f : Nat → Nat) (ha : a < n)
    (h : ∀ i, i < n → i ≠ a → f i = 0) : sumBelow n f = f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumBelow]
    by_cases hn : a = n
    · subst a
      have hz : sumBelow n f = 0 := sumBelow_zero (fun i hi => h i (by omega) (by omega))
      simp [hz]
    · have he := ih (by omega) (fun i hi => h i (by omega))
      rw [he, h n (by omega) (by omega), Nat.add_zero]

/-- An exact boundary type must have an even remainder `s-c`; its two
center-matching counts are then equal. -/
theorem boundary_type_constraints (s t c b k : Nat) (hc : c ≤ s) (_hb : b ≤ s-c)
    (h₁ : b+c+k = t) (h₂ : s-b+k = t) :
    2*b+c = s ∧ c % 2 = s % 2 ∧ k = t-(b+c) := by omega

/-- Odd-imbalance rows contain no simultaneous boundary points. -/
theorem boundaryTypeRow_edge (n s t c : Nat) (hc : c ≤ s)
    (hpar : c % 2 ≠ s % 2) : boundaryTypeRow n s t c = 0 := by
  apply sumBelow_zero
  intro b hb
  apply sumBelow_zero
  intro k _
  split
  · rename_i h
    have hs := boundary_type_constraints s t c b k hc (by omega) h.1 h.2
    exact False.elim (hpar hs.2.1)
  · rfl

/-- The exact boundary row has the closed shell-product form S40 when its
unique balanced type lies inside the outside support. -/
theorem boundaryTypeRow_balanced (n s t c : Nat) (hc : c ≤ s)
    (hpar : c % 2 = s % 2) (ht : (s-c)/2+c ≤ t)
    (hk : t-((s-c)/2+c) ≤ n-s) :
    boundaryTypeRow n s t c =
      choose s c * 2^c * choose (s-c) ((s-c)/2) *
        shell (n-s) (t-((s-c)/2+c)) := by
  let b := (s-c)/2
  let k := t-(b+c)
  have hb : b ≤ s-c := by dsimp [b]; omega
  have hbal : 2*b+c = s := by dsimp [b]; omega
  have heq : b+c+k = t ∧ s-b+k = t := by dsimp [k]; omega
  unfold boundaryTypeRow
  rw [sum_single _ b _ (by omega)]
  · rw [sum_single _ k _ (by dsimp [k, b]; omega)]
    · simp [heq, typeMultiplicity, shell, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, b, k]
    · intro i hi hne
      split
      · rename_i h
        have : i = k := by omega
        exact False.elim (hne this)
      · rfl
  · intro i hi hne
    apply sumBelow_zero
    intro j hj
    split
    · rename_i h
      have : i = b := by omega
      exact False.elim (hne this)
    · rfl

/-- The closed boundary weight, extended by zero when the balanced type is
outside the radius or the available outside coordinates. -/
def boundaryNodeWeight (n s t c : Nat) : Nat :=
  if c % 2 = s % 2 ∧ (s-c)/2+c ≤ t ∧ t-((s-c)/2+c) ≤ n-s then
    choose s c * 2^c * choose (s-c) ((s-c)/2) *
      shell (n-s) (t-((s-c)/2+c))
  else 0

/-- The closed formula also accounts for inadmissible balanced types. -/
theorem boundaryTypeRow_eq_weight (n s t c : Nat) (hc : c ≤ s) :
    boundaryTypeRow n s t c = boundaryNodeWeight n s t c := by
  unfold boundaryNodeWeight
  by_cases h : c % 2 = s % 2 ∧ (s-c)/2+c ≤ t ∧ t-((s-c)/2+c) ≤ n-s
  · rw [ite_eq_left h]
    exact boundaryTypeRow_balanced n s t c hc h.1 h.2.1 h.2.2
  · rw [ite_eq_right h]
    apply sumBelow_zero
    intro b hb
    apply sumBelow_zero
    intro k hk
    split
    · rename_i hh
      have ht := boundary_type_constraints s t c b k hc (by omega) hh.1 hh.2
      have hb' : b = (s-c)/2 := by omega
      apply False.elim
      apply h
      subst b
      exact ⟨ht.2.1, by omega, by omega⟩
    · rfl

/-- Boundary intersections are a finite sum of explicit node weights. -/
theorem boundary_sum_weights (n s t : Nat) (hs : s ≤ n) :
    shellIntersection n s t = sumBelow (s+1) (boundaryNodeWeight n s t) := by
  simp only [shellIntersection, hs, ite_true]
  apply sum_congr_nat
  intro c hc
  exact boundaryTypeRow_eq_weight n s t c (by omega)

/-- The unnormalized contribution of a fixed differing-support type, summed
across all allowed outside weights. -/
def overlapLocalVolume (N s t c b : Nat) : Nat :=
  choose s c * 2^c * choose (s-c) b *
    (if max (b+c) (s-b) ≤ t then volume N (t-max (b+c) (s-b)) else 0)

/-- Replace the outside-weight sum by an ordinary quaternary ball volume. -/
theorem overlapTypeRow_volume (n s t c : Nat) (hspace : s+t ≤ n) :
    overlapTypeRow n s t c = sumBelow (s-c+1) (overlapLocalVolume (n-s) s t c) := by
  unfold overlapTypeRow
  apply sum_congr_nat
  intro b _
  let h := max (b+c) (s-b)
  let D := choose s c * 2^c * choose (s-c) b
  change _ = D * (if h ≤ t then volume (n-s) (t-h) else 0)
  by_cases hh : h ≤ t
  · rw [ite_eq_left hh, Nat.mul_comm D, volume,
      ← sumBelow_cut (shell (n-s)) (n-s) (t-h) (by omega), ← sumBelow_mul_right]
    apply sum_congr_nat
    intro k _
    have hiff : (b+c+k ≤ t ∧ s-b+k ≤ t) ↔ k ≤ t-h := by dsimp [h] at *; omega
    by_cases hk : k ≤ t-h <;>
      simp [hiff, hk, typeMultiplicity, shell, D, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  · rw [ite_eq_right hh, Nat.mul_zero]
    apply sumBelow_zero
    intro k _
    exact ite_eq_right (by dsimp [h] at hh; omega)

/-- Every overlap type belongs to exactly one parity class. -/
theorem overlap_node_edge_decomposition (n s t : Nat) (hs : s ≤ n) :
    intersection n s t =
      sumBelow (s+1) (nodeOverlapRow n s t) +
        sumBelow (s+1) (edgeOverlapRow n s t) := by
  rw [← sumBelow_add]
  simp only [intersection, hs, ite_true]
  apply sum_congr_nat
  intro c hc
  simp only [nodeOverlapRow, edgeOverlapRow, overlapTypeRow]
  split <;> simp_all

/-- Simultaneous boundary types occur only on the nodes. -/
theorem boundary_node_decomposition (n s t : Nat) (hs : s ≤ n) :
    shellIntersection n s t =
      sumBelow (s+1) (fun c =>
        if c % 2 = s % 2 then boundaryTypeRow n s t c else 0) := by
  simp only [shellIntersection, hs, ite_true]
  apply sum_congr_nat
  intro c hc
  by_cases hp : c % 2 = s % 2
  · simp [hp, boundaryTypeRow]
  · simp only [hp, ite_false]
    exact boundaryTypeRow_edge n s t c (by omega) hp

/-- Reindex the even coordinates in an interval ending at an even index. -/
theorem sum_even_through_even (m : Nat) (f : Nat → Nat) :
    sumBelow (2*m+1) (fun c => if c % 2 = 0 then f c else 0) =
      sumBelow (m+1) (fun i => f (2*i)) := by
  induction m with
  | zero => simp [sumBelow]
  | succ m ih =>
    have hn : 2*(m+1)+1 = (2*m+1)+2 := by omega
    rw [hn]
    change sumBelow (2*m+1) (fun c => if c % 2 = 0 then f c else 0) +
      (if (2*m+1) % 2 = 0 then f (2*m+1) else 0) +
      (if (2*m+1+1) % 2 = 0 then f (2*m+1+1) else 0) =
      sumBelow (m+1) (fun i => f (2*i)) + f (2*(m+1))
    rw [ih]
    have heven : (2*m+1+1) % 2 = 0 := by omega
    simp [heven, show 2*(m+1)=2*m+1+1 by omega]

/-- Reindex the odd coordinates in an interval ending at an odd index. -/
theorem sum_odd_through_odd (m : Nat) (f : Nat → Nat) :
    sumBelow (2*m+2) (fun c => if c % 2 = 1 then f c else 0) =
      sumBelow (m+1) (fun i => f (2*i+1)) := by
  induction m with
  | zero => simp [sumBelow]
  | succ m ih =>
    have hn : 2*(m+1)+2 = (2*m+2)+2 := by omega
    rw [hn]
    change sumBelow (2*m+2) (fun c => if c % 2 = 1 then f c else 0) +
      (if (2*m+2) % 2 = 1 then f (2*m+2) else 0) +
      (if (2*m+2+1) % 2 = 1 then f (2*m+2+1) else 0) =
      sumBelow (m+1) (fun i => f (2*i+1)) + f (2*(m+1)+1)
    rw [ih]
    have hodd : (2*m+2+1) % 2 = 1 := by omega
    simp [hodd, show 2*(m+1)+1=2*m+2+1 by omega]

/-- Reindex odd coordinates below an even endpoint. -/
theorem sum_odd_through_even (m : Nat) (f : Nat → Nat) :
    sumBelow (2*m+1) (fun c => if c % 2 = 1 then f c else 0) =
      sumBelow m (fun i => f (2*i+1)) := by
  cases m with
  | zero => simp [sumBelow]
  | succ m =>
    have hn : 2*(m+1)+1 = (2*m+2)+1 := by omega
    rw [hn, sumBelow, sum_odd_through_odd]
    simp

/-- Reindex even coordinates below an odd endpoint. -/
theorem sum_even_through_odd (m : Nat) (f : Nat → Nat) :
    sumBelow (2*m+2) (fun c => if c % 2 = 0 then f c else 0) =
      sumBelow (m+1) (fun i => f (2*i)) := by
  rw [show 2*m+2 = (2*m+1)+1 by omega, sumBelow, sum_even_through_even]
  simp

/-- For even separation, nodes use indices `2*i` and ordinary edges `2*i+1`. -/
theorem even_overlap_chain (n m t : Nat) (hs : 2*m ≤ n) :
    intersection n (2*m) t =
      sumBelow (m+1) (fun i => overlapTypeRow n (2*m) t (2*i)) +
      sumBelow m (fun i => overlapTypeRow n (2*m) t (2*i+1)) := by
  rw [overlap_node_edge_decomposition n (2*m) t hs]
  have hnode := sum_even_through_even m (overlapTypeRow n (2*m) t)
  have hedge := sum_odd_through_even m (overlapTypeRow n (2*m) t)
  have heq : ∀ c, (if c % 2 = 0 then 0 else overlapTypeRow n (2*m) t c) =
      (if c % 2 = 1 then overlapTypeRow n (2*m) t c else 0) := by
    intro c
    have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
    rcases hc with hc | hc <;> simp [hc]
  unfold nodeOverlapRow edgeOverlapRow
  have hm : (2*m) % 2 = 0 := by omega
  simp only [hm, heq, hnode, hedge]

/-- For odd separation, the edge at zero is one-sided and all remaining
edges lie between successive nodes. -/
theorem odd_overlap_chain (n m t : Nat) (hs : 2*m+1 ≤ n) :
    intersection n (2*m+1) t =
      sumBelow (m+1) (fun i => overlapTypeRow n (2*m+1) t (2*i+1)) +
      sumBelow m (fun i => overlapTypeRow n (2*m+1) t (2*(i+1))) +
      overlapTypeRow n (2*m+1) t 0 := by
  rw [overlap_node_edge_decomposition n (2*m+1) t hs]
  have hnode := sum_odd_through_odd m (overlapTypeRow n (2*m+1) t)
  have hedge := sum_even_through_odd m (overlapTypeRow n (2*m+1) t)
  have heq : ∀ c, (if c % 2 = 1 then 0 else overlapTypeRow n (2*m+1) t c) =
      (if c % 2 = 0 then overlapTypeRow n (2*m+1) t c else 0) := by
    intro c
    have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
    rcases hc with hc | hc <;> simp [hc]
  unfold nodeOverlapRow edgeOverlapRow
  have hm : (2*m+1) % 2 = 1 := by omega
  simp only [hm, heq, hnode, hedge]
  rw [sumBelow_shift m (fun i => overlapTypeRow n (2*m+1) t (2*i))]
  simp only [Nat.mul_zero]
  omega

/-- The boundary weights form the nodes of the even-separation chain. -/
theorem even_boundary_chain (n m t : Nat) (hs : 2*m ≤ n) :
    shellIntersection n (2*m) t =
      sumBelow (m+1) (fun i => boundaryNodeWeight n (2*m) t (2*i)) := by
  rw [boundary_sum_weights n (2*m) t hs, ← sum_even_through_even]
  apply sum_congr_nat
  intro c _
  by_cases hp : c % 2 = 0
  · simp [hp]
  · have hm : (2*m) % 2 = 0 := by omega
    simp [hp, boundaryNodeWeight, hm]

/-- The boundary weights form the nodes of the odd-separation chain. -/
theorem odd_boundary_chain (n m t : Nat) (hs : 2*m+1 ≤ n) :
    shellIntersection n (2*m+1) t =
      sumBelow (m+1) (fun i => boundaryNodeWeight n (2*m+1) t (2*i+1)) := by
  have hr : 2*m+1+1 = 2*m+2 := by omega
  rw [boundary_sum_weights n (2*m+1) t hs, hr, ← sum_odd_through_odd]
  apply sum_congr_nat
  intro c _
  by_cases hp : c % 2 = 1
  · simp [hp]
  · have hm : (2*m+1) % 2 = 1 := by omega
    simp [hp, boundaryNodeWeight, hm]

/-- The central type on an edge, with an outside shell at the greatest
radius permitted by its imbalance. -/
def middleWeight (n s t c : Nat) : Nat :=
  if c + ((s-c+1)/2) ≤ t then
    choose s c * 2^c * choose (s-c) ((s-c)/2) *
      shell (n-s) (t-(c+((s-c+1)/2)))
  else 0

private theorem choose_odd_middle (a : Nat) :
    choose (2*a+1) (a+1) = choose (2*a+1) a := by
  have h := choose_adjacent (2*a) a (by omega)
  have he : 2*a+1-a = a+1 := by omega
  rw [he] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < a+1) h

private theorem choose_odd_middle_mul (a : Nat) :
    (a+1)*choose (2*a+1) a = (2*a+1)*choose (2*a) a := by
  rw [← choose_odd_middle]
  simpa using choose_mul (2*a) a

/-- The one-sided edge weight equals the first node weight after clearing
its factor `s+1` (S46). -/
theorem special_edge_weight (n s t : Nat) (hs : 1 ≤ s) (hp : s % 2 = 1)
    (ht : (s+1)/2 ≤ t) (hspace : s+t ≤ n) :
    (s+1)*middleWeight n s t 0 = boundaryNodeWeight n s t 1 := by
  obtain ⟨a, rfl⟩ : ∃ a, s = 2*a+1 := ⟨s/2, by omega⟩
  have h := choose_odd_middle_mul a
  simp only [middleWeight, boundaryNodeWeight]
  have hpar : 1 % 2 = (2*a+1) % 2 := by omega
  have hrad : (2*a+1-1)/2+1 ≤ t := by omega
  have hbound : t-((2*a+1-1)/2+1) ≤ n-(2*a+1) := by omega
  simp only [hpar, hrad, hbound, and_self, ite_true, Nat.sub_zero,
    Nat.zero_add, Nat.pow_zero, Nat.pow_one, Nat.one_mul, Nat.mul_one,
    choose]
  have hd : (2*a+1-1)/2 = a := by omega
  have hd' : (2*a+1+1)/2 = a+1 := by omega
  simp only [hd, hd']
  simp only [choose_one]
  have ht' : a+1 ≤ t := by omega
  have hdiv : (2*a+1)/2 = a := by omega
  have hsub : 2*a+1-1 = 2*a := by omega
  simp only [ht', ite_true, hdiv, hsub]
  have hid : 2*a+1+1 = 2*(a+1) := by omega
  rw [hid]
  have h' := congrArg (fun x => 2*x*shell (n-(2*a+1)) (t-(a+1))) h
  simp only [Nat.add_comm, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at h' ⊢
  exact h'

/-- Denominator-cleared algebra for the adjacent edge identity. -/
theorem edge_weight_algebra (c a N q S T U P R W V K Kl Kr : Nat)
    (hS : c*S = 2*(a+1)*T) (hU : (c+1)*U = (2*a+1)*S)
    (hP : (a+1)*P = (2*a+1)*R)
    (hW : (q+1)*V = 3*(N-q)*W) (hK : Kl*Kr = K*K) :
    3*c*(N-q)*(S*K*P*W)^2 = (c+1)*(q+1)*(T*Kl*(2*P)*V)*(U*Kr*R*W) := by
  calc
    _ = (3*(N-q)*W) * (c*S) * P * (S*K*K*P*W) := by simp only [Nat.pow_succ, Nat.pow_zero]; ac_rfl
    _ = (3*(N-q)*W) * (2*(a+1)*T) * P * (S*K*K*P*W) := by rw [hS]
    _ = (3*(N-q)*W) * (2*T*((a+1)*P)) * (S*K*K*P*W) := by ac_rfl
    _ = (3*(N-q)*W) * (2*T*((2*a+1)*R)) * (S*K*K*P*W) := by rw [hP]
    _ = (3*(N-q)*W) * ((2*a+1)*S) * (T*(2*P)*R*(K*K)*W) := by ac_rfl
    _ = (3*(N-q)*W) * ((c+1)*U) * (T*(2*P)*R*(Kl*Kr)*W) := by rw [hU, hK]
    _ = ((q+1)*V) * ((c+1)*U) * (T*(2*P)*R*(Kl*Kr)*W) := by rw [hW]
    _ = _ := by ac_rfl

end QhbQubitCertify

end
