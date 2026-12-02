module

public import QhbQubitCertify.BallIntersection

@[expose] public section

namespace QhbQubitCertify

theorem sumBelow_shift (n : Nat) (f : Nat → Nat) :
    sumBelow (n+1) f = f 0 + sumBelow n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    simp only [sumBelow] at ih ⊢
    rw [ih]
    simp only [Nat.add_assoc]

/-- Summing the local bounds on all `n` edges of a chain. -/
theorem chain_edge_sum (n B : Nat) (D E : Nat → Nat)
    (h : ∀ i, i < n → 2 * E i ≤ B * (D i + D (i+1))) :
    2 * sumBelow n E ≤
      B * (sumBelow n D + sumBelow n (fun i => D (i+1))) := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    have hs := ih (fun i hi => h i (by omega))
    have hn := h n (by omega)
    simp only [sumBelow, Nat.mul_add] at hs hn ⊢
    omega

/-- Charging half of each ordinary edge to each neighboring node gives the
chain bound, including both endpoints. All quantities are nonnegative integers;
clearing the factor two also covers half-integral charges exactly. -/
theorem chain_charge (n B : Nat) (D E : Nat → Nat)
    (h : ∀ i, i < n → 2 * E i ≤ B * (D i + D (i+1))) :
    2 * sumBelow n E ≤ 2 * B * sumBelow (n+1) D := by
  have hl : sumBelow n D ≤ sumBelow (n+1) D := by simp [sumBelow]
  have hr : sumBelow n (fun i => D (i+1)) ≤ sumBelow (n+1) D := by
    rw [sumBelow_shift]
    omega
  have ht := chain_edge_sum n B D E h
  have hs := Nat.add_le_add hl hr
  have hm := Nat.mul_le_mul_left B hs
  calc
    2 * sumBelow n E ≤ B * (sumBelow n D + sumBelow n (fun i => D (i+1))) := ht
    _ ≤ B * (sumBelow (n+1) D + sumBelow (n+1) D) := hm
    _ = 2 * B * sumBelow (n+1) D := by
      simp only [Nat.mul_add, Nat.mul_assoc]
      omega


theorem sumBelow_mul (n a : Nat) (D : Nat → Nat) :
    sumBelow n (fun i => a * D i) = a * sumBelow n D := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih => simp [sumBelow, ih, Nat.mul_add]

/-- A uniform bound on node loads and the edge charging bound imply the total
chain estimate. The factor two records the two endpoint charges without division. -/
theorem chain_node_edge_charge (n A B : Nat) (D N E : Nat → Nat)
    (hn : ∀ i, i < n+1 → N i ≤ A * D i)
    (he : ∀ i, i < n → 2 * E i ≤ B * (D i + D (i+1))) :
    2 * (sumBelow (n+1) N + sumBelow n E) ≤
      (2*A + 2*B) * sumBelow (n+1) D := by
  have hnodes : sumBelow (n+1) N ≤ A * sumBelow (n+1) D := by
    rw [← sumBelow_mul]
    exact sumBelow_mono hn
  have hedges := chain_charge n B D E he
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at *
  omega

end QhbQubitCertify

end
