module

public import QhbQubitCertify.Classification
public import QhbQubitCertify.LowSupport

@[expose] public section

namespace QhbQubitCertify

private theorem sum_single_terminal (n a : Nat) (f : Nat → Nat) (ha : a < n)
    (h : ∀ i, i < n → i ≠ a → f i = 0) : sumBelow n f = f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumBelow]
    by_cases hn : a = n
    · subst a
      have hz : sumBelow n f = 0 := sumBelow_zero (fun i hi => h i (by omega) (by omega))
      simp [hz]
    · rw [ih (by omega) (fun i hi => h i (by omega)), h n (by omega) (by omega), Nat.add_zero]

private theorem sum_two_terminal (n a b : Nat) (f : Nat → Nat) (ha : a < n)
    (hb : b < n) (hab : a ≠ b)
    (h : ∀ i, i < n → i ≠ a → i ≠ b → f i = 0) :
    sumBelow n f = f a + f b := by
  let g : Nat → Nat := fun i => if i = a then f i else 0
  let q : Nat → Nat := fun i => if i = b then f i else 0
  have hf : ∀ i, i < n → f i = g i + q i := by
    intro i hi
    by_cases hia : i = a
    · subst i; simp [g, q, hab]
    · by_cases hib : i = b
      · subst i; simp [g, q, hia]
      · simp [g, q, hia, hib, h i hi hia hib]
  have hs : sumBelow n f = sumBelow n (fun i => g i + q i) := by
    apply Nat.le_antisymm <;> apply sumBelow_mono <;> intro i hi
    · exact Nat.le_of_eq (hf i hi)
    · exact Nat.le_of_eq (hf i hi).symm
  rw [hs, sumBelow_add, sum_single_terminal n a g ha, sum_single_terminal n b q hb]
  · simp [g, q]
  · intro i _ hi; simp [q, hi]
  · intro i _ hi; simp [g, hi]

private theorem terminal_choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

private theorem terminal_overlap_row_zero (n m c : Nat) (hc : 2 ≤ c) :
    overlapTypeRow n (2*m+1) (m+1) c = 0 := by
  unfold overlapTypeRow
  apply sumBelow_zero
  intro b hb
  apply sumBelow_zero
  intro k hk
  split
  · rename_i h
    have : False := by omega
    contradiction
  · rfl

private theorem terminal_node_row (n m : Nat) (hn : 2*m+1 ≤ n) :
    overlapTypeRow n (2*m+1) (m+1) 1 =
      (2*m+1)*2*choose (2*m) m := by
  unfold overlapTypeRow
  rw [sum_single_terminal _ m _ (by omega)]
  · rw [sum_single_terminal _ 0 _ (by omega)]
    · simp [typeMultiplicity, choose_one, terminal_choose_zero, show 2*m+1-1=2*m by omega,
        show 2*m+1 ≤ m+1+m by omega]
    · intro k hk hne
      split
      · rename_i h; exfalso; omega
      · rfl
  · intro b hb hne
    apply sumBelow_zero
    intro k hk
    split
    · rename_i h; exfalso; omega
    · rfl

private theorem terminal_edge_row (n m : Nat) (hn : 2*m+1 ≤ n) :
    overlapTypeRow n (2*m+1) (m+1) 0 = 2*choose (2*m+1) m := by
  unfold overlapTypeRow
  rw [sum_two_terminal _ m (m+1) _ (by omega) (by omega) (by omega)]
  · rw [sum_single_terminal _ 0 _ (by omega), sum_single_terminal _ 0 _ (by omega)]
    · have hchoose := choose_adjacent (2*m) m (by omega)
      have he : 2*m+1-m = m+1 := by omega
      rw [he] at hchoose
      have heq : choose (2*m+1) (m+1) = choose (2*m+1) m :=
        Nat.eq_of_mul_eq_mul_left (by omega : 0 < m+1) hchoose
      simp [typeMultiplicity, terminal_choose_zero, heq,
        show 2*m+1 ≤ m+1+m by omega, show 2*m ≤ m+1+m by omega]
      omega
    all_goals
      intro k hk hne
      split
      · rename_i h; exfalso; omega
      · rfl
  · intro b hb hm hm1
    apply sumBelow_zero
    intro k hk
    split
    · rename_i h
      have : b = m ∨ b = m+1 := by omega
      omega
    · rfl

private theorem terminal_boundary (n m : Nat) (hn : 2*m+1 ≤ n) :
    shellIntersection n (2*m+1) (m+1) = (2*m+1)*2*choose (2*m) m := by
  rw [boundary_sum_weights _ _ _ hn, sum_single_terminal _ 1 _ (by omega)]
  · simp [boundaryNodeWeight, shell, choose_one, terminal_choose_zero,
      show (2*m+1)%2=1 by omega, show 2*m+1-1=2*m by omega]
  · intro c hc hne
    unfold boundaryNodeWeight
    by_cases hp : c % 2 = (2*m+1)%2 ∧ (2*m+1-c)/2+c ≤ m+1 ∧
        m+1-((2*m+1-c)/2+c) ≤ n-(2*m+1)
    · have : c = 1 := by omega
      contradiction
    · exact ite_eq_right hp

/-- At terminal separation, the overlap and simultaneous boundary have
an exact ratio independent of the number of outside coordinates. -/
theorem terminal_overlap_ratio (n m : Nat) (hn : 2*m+1 ≤ n) :
    (m+1)*intersection (n+1) (2*m+1) (m+1) =
      (m+2)*shellIntersection n (2*m+1) (m+1) := by
  have hi : intersection (n+1) (2*m+1) (m+1) =
      overlapTypeRow (n+1) (2*m+1) (m+1) 0 +
        overlapTypeRow (n+1) (2*m+1) (m+1) 1 := by
    simp only [intersection, show 2*m+1 ≤ n+1 by omega, ite_true]
    apply sum_two_terminal _ 0 1 _ (by omega) (by omega) (by omega)
    intro c hc h0 h1
    exact terminal_overlap_row_zero _ _ _ (by omega)
  rw [hi, terminal_edge_row _ _ (by omega), terminal_node_row _ _ (by omega), terminal_boundary _ _ hn]
  have hchoose := choose_mul (2*m) m
  have hmid := choose_adjacent (2*m) m (by omega)
  have he : 2*m+1-m = m+1 := by omega
  rw [he] at hmid
  have hid : (m+1)*choose (2*m+1) m = (2*m+1)*choose (2*m) m := by
    rw [← Nat.eq_of_mul_eq_mul_left (by omega : 0 < m+1) hmid]
    simpa using hchoose
  grind only

end QhbQubitCertify

namespace QhbQubitCertify

theorem boundary_charge_terminal (t s : Nat) (ht : 2 ≤ t) (hs : s+1=2*t) :
    8*t*(16*t-5*s-1)*intersection (6*t-1) s t ≤
      (18*t-5*s-1)^2*shellIntersection (6*t-2) s t := by
  let m := t-1
  have hm : m+1=t := by dsimp [m]; omega
  have ratio := terminal_overlap_ratio (6*t-2) m (by omega)
  rw [show 6*t-2+1=6*t-1 by omega, show 2*m+1=s by omega, hm,
    show m+2=t+1 by omega] at ratio
  have poly := terminal_difference_strict (t-2)
  rw [show t-2+3=t+1 by omega, show 3*(t-2)+8=3*t+2 by omega,
    show 2*(t-2)+5=2*t+1 by omega] at poly
  have lhs : 8*t*(16*t-5*s-1) = 16*(3*t+2)*t := by
    rw [show 16*t-5*s-1 = 6*t+4 by omega]
    grind only
  have rhs : (18*t-5*s-1)^2 = 16*(2*t+1)^2 := by
    rw [show 18*t-5*s-1=8*t+4 by omega]
    grind only
  rw [lhs,rhs,Nat.mul_assoc,ratio]
  calc
    _ = 16*((t+1)*(3*t+2))*shellIntersection (6*t-2) s t := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 (Nat.le_of_lt poly))

end QhbQubitCertify

end
