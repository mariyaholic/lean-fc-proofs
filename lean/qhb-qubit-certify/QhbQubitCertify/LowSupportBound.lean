module

public import QhbQubitCertify.Monotonicity
public import QhbQubitCertify.LloydBounds

@[expose] public section

namespace QhbQubitCertify

/-- The intersection at zero separation is the ball itself. -/
theorem intersection_zero (n t : Nat) (ht : t ≤ n) :
    intersection n 0 t = volume n t := by
  simp only [intersection, Nat.zero_le, ite_true, Nat.sub_zero, Nat.zero_add,
    sumBelow, typeMultiplicity, choose, Nat.pow_zero, Nat.mul_one, Nat.one_mul,
    Nat.zero_sub, Nat.add_zero, Nat.zero_add, and_self]
  change (sumBelow (n+1) fun k => if k ≤ t then choose n k * 3^k else 0) = volume n t
  simp only [Nat.mul_comm (choose n _)]
  change (sumBelow (n+1) fun k => if k ≤ t then shell n k else 0) = volume n t
  rw [sumBelow_cut (shell n) n t ht]
  rfl

/-- The Li–Xing overlap inequality at zero separation holds with equality. -/
theorem overlap_zero (n t : Nat) (ht : t ≤ n) :
    (volume n t : Int) * intersection n 0 t = (lloyd n 0 t)^2 := by
  rw [intersection_zero n t ht, lloyd_at_zero]
  simp [Int.pow_succ]

/-- At separation one, the differing coordinate has four choices and all
remaining nonzero coordinates use one less unit of radius. -/
theorem intersection_one (n t : Nat) (ht : t ≤ n) :
    intersection (n+1) 1 (t+1) = 4*volume n t := by
  simp only [intersection, show 1 ≤ n+1 by omega, ite_true,
    show n+1-1=n by omega, sumBelow, typeMultiplicity, choose,
    Nat.pow_zero, Nat.pow_one, Nat.one_mul, Nat.mul_one,
    Nat.zero_add, Nat.add_zero, Nat.reduceSub, Nat.mul_assoc]
  simp only [show ∀ k, (k ≤ t+1 ∧ 1+k ≤ t+1) ↔ k ≤ t by intro k; omega,
    show ∀ k, (1+k ≤ t+1 ∧ k ≤ t+1) ↔ k ≤ t by intro k; omega,
    show ∀ k, (1+k ≤ t+1 ∧ 1+k ≤ t+1) ↔ k ≤ t by intro k; omega]
  let f : Nat → Nat := fun k => if k ≤ t then shell n k else 0
  have h : sumBelow (n+1) f = volume n t := sumBelow_cut (shell n) n t ht
  have h2 : sumBelow (n+1) (fun k => 2*f k) = 2*volume n t := by
    have he : (fun k => 2*f k) = (fun k => f k*2) := by funext k; omega
    rw [he, sumBelow_mul_right, h]
    omega
  simp only [Nat.mul_comm (choose n _)]
  simp only [show ∀ k, (if k ≤ t then 2*(3^k*choose n k) else 0) = 2*f k by
    intro k; by_cases hk : k ≤ t <;> simp [f, shell, hk]]
  change sumBelow (n+1) f + sumBelow (n+1) f +
    sumBelow (n+1) (fun k => 2*f k) = 4*volume n t
  omega

private theorem shell_growth_three (n k : Nat) (hk : 2*(k+1) ≤ n+1) :
    3*shell n k ≤ shell n (k+1) := by
  cases n with
  | zero => omega
  | succ m =>
    have he := shell_adjacent m k (by omega)
    have hn : k+1 ≤ m+1-k := by omega
    have hp := Nat.mul_le_mul_right (3*shell (m+1) k) hn
    apply Nat.le_of_mul_le_mul_left (c := k+1) (hc := by omega)
    calc
      (k+1)*(3*shell (m+1) k) ≤ (m+1-k)*(3*shell (m+1) k) := hp
      _ = (k+1)*shell (m+1) (k+1) := by rw [he]; ac_rfl

private theorem volume_three_halves (n t : Nat) (ht : 2*t ≤ n+1) :
    2*volume n t ≤ 3*shell n t := by
  induction t with
  | zero => simp [volume, sumBelow, shell, choose]
  | succ t ih =>
    have hi := ih (by omega)
    have hs := shell_growth_three n t ht
    change 2*(volume n t + shell n (t+1)) ≤ 3*shell n (t+1)
    omega

theorem shell_growth_twelve (n k : Nat) (hk : 5*(k+1) ≤ n+1) :
    12*shell n k ≤ shell n (k+1) := by
  cases n with
  | zero => omega
  | succ m =>
    have he := shell_adjacent m k (by omega)
    have hn : 4*(k+1) ≤ m+1-k := by omega
    have hp := Nat.mul_le_mul_right (3*shell (m+1) k) hn
    apply Nat.le_of_mul_le_mul_left (c := k+1) (hc := by omega)
    calc
      (k+1)*(12*shell (m+1) k) = (4*(k+1))*(3*shell (m+1) k) := by
        change (k+1)*((4*3)*shell (m+1) k) = _
        ac_rfl
      _ ≤ (m+1-k)*(3*shell (m+1) k) := hp
      _ = (k+1)*shell (m+1) (k+1) := by rw [he]; ac_rfl

/-- A shell dominates its preceding ball in the length range used below. -/
theorem volume_twelve_elevenths (n t : Nat) (ht : 5*t ≤ n+1) :
    11*volume n t ≤ 12*shell n t := by
  induction t with
  | zero => simp [volume, sumBelow, shell, choose]
  | succ t ih =>
    have hi := ih (by omega)
    have hs := shell_growth_twelve n t ht
    change 11*(volume n t + shell n (t+1)) ≤ 12*shell n (t+1)
    omega

theorem intersection_two (n t : Nat) (ht : t+1 ≤ n) :
    intersection (n+2) 2 (t+2) = 2*volume n (t+1) + 14*volume n t := by
  simp only [intersection, show 2 ≤ n+2 by omega, ite_true,
    show n+2-2=n by omega, sumBelow, typeMultiplicity, choose,
    Nat.pow_zero, Nat.pow_one, Nat.one_mul, Nat.mul_one,
    Nat.zero_add, Nat.add_zero, Nat.reduceSub, Nat.mul_assoc]
  simp only [Nat.reduceAdd, Nat.reducePow, ← Nat.mul_assoc, Nat.reduceMul,
    show ∀ k, (k ≤ t+2 ∧ 2+k ≤ t+2) ↔ k ≤ t by intro k; omega,
    show ∀ k, (1+k ≤ t+2 ∧ 1+k ≤ t+2) ↔ k ≤ t+1 by intro k; omega,
    show ∀ k, (2+k ≤ t+2 ∧ k ≤ t+2) ↔ k ≤ t by intro k; omega,
    show ∀ k, (1+k ≤ t+2 ∧ 2+k ≤ t+2) ↔ k ≤ t by intro k; omega,
    show ∀ k, (2+k ≤ t+2 ∧ 1+k ≤ t+2) ↔ k ≤ t by intro k; omega,
    show ∀ k, (2+k ≤ t+2 ∧ 2+k ≤ t+2) ↔ k ≤ t by intro k; omega]
  simp only [Nat.mul_comm (choose n _)]
  let f : Nat → Nat → Nat := fun r k => if k ≤ r then shell n k else 0
  have h (r : Nat) (hr : r ≤ n) : sumBelow (n+1) (f r) = volume n r :=
    sumBelow_cut (shell n) n r hr
  have hc (r c : Nat) (hr : r ≤ n) :
      sumBelow (n+1) (fun k => c*f r k) = c*volume n r := by
    have he : (fun k => c*f r k) = (fun k => f r k*c) := by funext k; exact Nat.mul_comm _ _
    rw [he, sumBelow_mul_right, h r hr, Nat.mul_comm]
  simp only [Nat.mul_assoc, Nat.mul_comm (choose n _) (3^_)]
  simp only [show ∀ c r k, (if k ≤ r then c*(3^k*choose n k) else 0) = c*f r k by
    intro c r k; by_cases hk : k ≤ r <;> simp [f, shell, hk]]
  change sumBelow (n+1) (f t) + sumBelow (n+1) (fun k => 2*f (t+1) k) +
    sumBelow (n+1) (f t) + (sumBelow (n+1) (fun k => 4*f t k) +
    sumBelow (n+1) (fun k => 4*f t k)) + sumBelow (n+1) (fun k => 4*f t k) = _
  rw [h t (by omega), hc (t+1) 2 ht, hc t 4 (by omega)]
  omega

private theorem lloyd_two (n t : Nat) :
    lloyd (n+2) 2 (t+2) = (shell n (t+2) : Int) - shell n (t+1) := by
  rw [show n+2 = (n+1)+1 by omega, lloyd_shift (n+1) 1 (t+2) (by omega),
    (Fourier.kraw_extend n 0 (by omega)).2]
  simp [Fourier.step, Fourier.shift, krawtchouk_at_zero, Int.sub_eq_add_neg]

/-- The overlap inequality at separation two and radius at least two. -/
theorem overlap_two (n t : Nat) (hlen : 6*(t+2) ≤ n+3) :
    (volume (n+2) (t+2) : Int) * intersection (n+2) 2 (t+2) ≤
      (lloyd (n+2) 2 (t+2))^2 := by
  let w := shell n (t+2)
  let p := shell n (t+1)
  let v0 := volume n t
  let v1 := volume n (t+1)
  let v2 := volume n (t+2)
  have hs1 : 12*p ≤ w := shell_growth_twelve n (t+1) (by omega)
  have hs0 : 12*shell n t ≤ p := shell_growth_twelve n t (by omega)
  have hv0 : 11*v0 ≤ 12*shell n t := volume_twelve_elevenths n t (by omega)
  have hv1 : 11*v1 ≤ 12*p := volume_twelve_elevenths n (t+1) (by omega)
  have hv2 : 11*v2 ≤ 12*w := volume_twelve_elevenths n (t+2) (by omega)
  have hv0' : 132*v0 ≤ w := by omega
  have hv1' : 11*v1 ≤ w := by omega
  have hV : 4*volume (n+2) (t+2) ≤ 7*w := by
    have ha : volume (n+2) (t+2) = volume (n+1) (t+2) + 3*volume (n+1) (t+1) := by
      simpa only [Nat.add_assoc] using volume_extend (n+1) (t+1)
    have hb : volume (n+1) (t+2) = volume n (t+2) + 3*volume n (t+1) := by
      simpa only [Nat.add_assoc] using volume_extend n (t+1)
    have hc := volume_extend n t
    omega
  have hC : 3*intersection (n+2) 2 (t+2) ≤ w := by
    rw [intersection_two n t (by omega)]
    omega
  have hL : 4*w ≤ 5*(w-p) := by omega
  have hP := Nat.mul_le_mul hV hC
  have hQ := Nat.mul_le_mul hL hL
  have hP' : 12*(volume (n+2) (t+2)*intersection (n+2) 2 (t+2)) ≤ 7*(w*w) := by
    calc
      _ = (4*volume (n+2) (t+2))*(3*intersection (n+2) 2 (t+2)) := by
        change (4*3)*_ = _
        ac_rfl
      _ ≤ (7*w)*w := hP
      _ = _ := by ac_rfl
  have hQ' : 16*(w*w) ≤ 25*((w-p)*(w-p)) := by
    calc
      _ = (4*w)*(4*w) := by change (4*4)*_ = _; ac_rfl
      _ ≤ (5*(w-p))*(5*(w-p)) := hQ
      _ = _ := by change _ = (5*5)*_; ac_rfl
  have hnat : volume (n+2) (t+2)*intersection (n+2) 2 (t+2) ≤ (w-p)*(w-p) := by
    have hp := Nat.mul_le_mul_left 25 hP'
    have hq := Nat.mul_le_mul_left 12 hQ'
    simp only [← Nat.mul_assoc, Nat.reduceMul] at hp hq
    omega
  rw [lloyd_two, ← Int.ofNat_sub (show p ≤ w by omega)]
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  exact_mod_cast hnat

private theorem intersection_two_one (n : Nat) : intersection (n+2) 2 1 = 2 := by
  simp only [intersection, show 2 ≤ n+2 by omega, ite_true,
    show n+2-2=n by omega, sumBelow, typeMultiplicity, choose,
    Nat.pow_zero, Nat.pow_one, Nat.one_mul, Nat.mul_one,
    Nat.zero_add, Nat.add_zero, Nat.reduceSub, Nat.mul_assoc]
  simp only [Nat.reduceAdd,
    show ∀ k, ¬ (k ≤ 1 ∧ 2+k ≤ 1) by intro k; omega,
    show ∀ k, (1+k ≤ 1 ∧ 1+k ≤ 1) ↔ k ≤ 0 by intro k; omega,
    show ∀ k, ¬ (2+k ≤ 1 ∧ k ≤ 1) by intro k; omega,
    show ∀ k, ¬ (1+k ≤ 1 ∧ 2+k ≤ 1) by intro k; omega,
    show ∀ k, ¬ (2+k ≤ 1 ∧ 1+k ≤ 1) by intro k; omega,
    show ∀ k, ¬ (2+k ≤ 1 ∧ 2+k ≤ 1) by intro k; omega,
    ite_false, sumBelow_zero (by intros; rfl), Nat.zero_add, Nat.add_zero]
  let f : Nat → Nat := fun k => if k ≤ 0 then shell n k else 0
  have h : sumBelow (n+1) f = volume n 0 := sumBelow_cut (shell n) n 0 (by omega)
  have h2 : sumBelow (n+1) (fun k => 2*f k) = 2*volume n 0 := by
    have he : (fun k => 2*f k) = (fun k => f k*2) := by funext k; exact Nat.mul_comm _ _
    rw [he, sumBelow_mul_right, h, Nat.mul_comm]
  simp only [Nat.mul_comm (choose n _) (3^_)]
  simp only [show ∀ k, (if k ≤ 0 then 2*(3^k*choose n k) else 0) = 2*f k by
    intro k; by_cases hk : k = 0 <;> simp [f, shell, hk]]
  change sumBelow (n+1) (fun k => 2*f k) = 2
  rw [h2]
  simp [volume, sumBelow, shell, choose]

/-- The overlap inequality at separation one in the long-length regime. -/
theorem overlap_one (n t : Nat) (hlen : 6*(t+1) ≤ n+2) :
    (volume (n+1) (t+1) : Int) * intersection (n+1) 1 (t+1) ≤
      (lloyd (n+1) 1 (t+1))^2 := by
  have hv := volume_three_halves n (t+1) (by omega)
  have hv' := volume_three_halves n t (by omega)
  have hs := shell_growth_twelve n t (by omega)
  have hsmall : 8*volume n t ≤ shell n (t+1) := by omega
  have hbig : 8*volume (n+1) (t+1) ≤ 15*shell n (t+1) := by
    rw [volume_extend]
    omega
  have hinter : 2*intersection (n+1) 1 (t+1) ≤ shell n (t+1) := by
    rw [intersection_one n t (by omega)]
    omega
  have hp := Nat.mul_le_mul hbig hinter
  have hnat : volume (n+1) (t+1)*intersection (n+1) 1 (t+1) ≤
      shell n (t+1)*shell n (t+1) := by
    apply Nat.le_of_mul_le_mul_left (c := 16) (hc := by omega)
    have hid : (8*volume (n+1) (t+1)) * (2*intersection (n+1) 1 (t+1)) =
        16*(volume (n+1) (t+1)*intersection (n+1) 1 (t+1)) := by
      change _ = (8*2)*(volume (n+1) (t+1)*intersection (n+1) 1 (t+1))
      ac_rfl
    have hid' : (15*shell n (t+1))*shell n (t+1) =
        15*(shell n (t+1)*shell n (t+1)) := by ac_rfl
    rw [hid, hid'] at hp
    omega
  rw [lloyd_shift n 0 (t+1) (by omega), krawtchouk_at_zero]
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  exact_mod_cast hnat

/-- The overlap inequality also holds whenever the two balls are disjoint. -/
theorem overlap_disjoint (n s t : Nat) (h : 2*t < s) :
    (volume n t : Int) * intersection n s t ≤ (lloyd n s t)^2 := by
  rw [intersection_disjoint n s t h]
  simp only [Int.natCast_zero, Int.mul_zero]
  exact Int.sq_nonneg _

/-- Long-length overlap inequality at separations zero and one, together with
the disjoint part of every larger support. -/
theorem overlap_low_or_disjoint (n s t : Nat) (hlen : 6*t ≤ n+1)
    (hs : s ≤ 1 ∨ 2*t < s) :
    (volume n t : Int) * intersection n s t ≤ (lloyd n s t)^2 := by
  rcases hs with hs | hs
  · have hs' : s = 0 ∨ s = 1 := by omega
    rcases hs' with rfl | rfl
    · exact Int.le_of_eq (overlap_zero n t (by omega))
    · cases t with
      | zero => exact overlap_disjoint n 1 0 (by omega)
      | succ t =>
        cases n with
        | zero => omega
        | succ n => exact overlap_one n t (by omega)
  · exact overlap_disjoint n s t hs

end QhbQubitCertify

end
