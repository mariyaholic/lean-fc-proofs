module

public import SidonC1a.PackedDigits

@[expose] public section

namespace SidonC1a

/-- One unit in each lane. Shifting a single bit constructs the geometric sum. -/
def laneOnes (width count : Nat) : Nat :=
  ((1 <<< (width * count)) - 1) / ((1 <<< width) - 1)

private theorem geometric (b n : Nat) (hb : 1 < b) :
    packed b n (fun _ => 1) * (b-1) + 1 = b^n := by
  induction n with
  | zero => simp [packed, sumUp]
  | succ n ih =>
    change (packed b n (fun _ => 1) + 1*b^n)*(b-1)+1 = b^(n+1)
    rw [Nat.one_mul, Nat.add_mul, Nat.pow_succ]
    have e : b-1+1=b := by omega
    calc
      _ = (packed b n (fun _ => 1)*(b-1)+1) + b^n*(b-1) := by omega
      _ = b^n*((b-1)+1) := by rw [ih, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ = b^n*b := by rw [e]

theorem laneOnes_eq (w n : Nat) (hw : 0 < w) :
    laneOnes w n = packed (2^w) n (fun _ => 1) := by
  have hb : 1 < 2^w := Nat.one_lt_two_pow (by omega)
  have e := geometric (2^w) n hb
  unfold laneOnes
  simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul]
  rw [show (2^w)^n-1 = packed (2^w) n (fun _ => 1)*(2^w-1) by omega]
  exact Nat.mul_div_cancel _ (by omega)

private theorem scalarOnes (d w n : Nat) (hw : 0 < w) :
    d * laneOnes w n = packed (2^w) n (fun _ => d) := by
  rw [laneOnes_eq w n hw]
  unfold packed
  rw [← sumUp_mul_left]
  simp

private theorem packed_add (b n : Nat) (f g : Nat → Nat) :
    packed b n f + packed b n g = packed b n (fun i => f i+g i) := by
  unfold packed
  rw [← sumUp_add]
  simp [Nat.add_mul]

private theorem packed_high_bit (k n m : Nat) (f : Nat → Nat)
    (hf : ∀ i, f i < 2^(k+1)) (hm : m < n) :
    (packed (2^(k+1)) n f).testBit (k+(k+1)*m) = (f m).testBit k := by
  have eq := series_digit (2^(k+1)) f 0 n m (Nat.two_pow_pos _) hf hm
  rw [series_eq_packed, Nat.zero_add, ← Nat.pow_mul] at eq
  have bitEq := congrArg (fun d : Nat => d.testBit k) eq
  simpa only [Nat.testBit_mod_two_pow, Nat.lt_succ_self, decide_true,
    Bool.true_and, Nat.testBit_div_two_pow] using bitEq

private theorem mask_high_bit (k n i : Nat) (hi : i < n) :
    (2^k * laneOnes (k+1) n).testBit (k+(k+1)*i) = true := by
  have h : 2^k < 2^(k+1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
  rw [scalarOnes _ _ _ (by omega), packed_high_bit k n i _ (fun _ => h) hi]
  exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_refl _) h

/-- A zero intersection with the lane guards bounds every unadjusted digit. -/
theorem raw_bound (k count P : Nat) (f : Nat → Nat)
    (hp : P = packed (2^(k+1)) count f) (hf : ∀ i, f i < 2^(k+1))
    (check : P &&& (2^k * laneOnes (k+1) count) = 0) (i : Nat) (hi : i < count) :
    f i < 2^k := by
  apply Nat.lt_of_not_ge
  intro h
  have e := congrArg (fun v : Nat => v.testBit (k+(k+1)*i)) check
  rw [hp, Nat.testBit_and, packed_high_bit k count i f hf hi, mask_high_bit k count i hi,
    Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h (hf i)] at e
  simp at e

/-- Adding high-1-M to each digit sets its guard precisely when its value exceeds M. -/
theorem swar_bound (k count M P : Nat) (f : Nat → Nat)
    (hp : P = packed (2^(k+1)) count f) (hf : ∀ i, f i < 2^k) (hM : M < 2^k)
    (check : (P + (2^k-1-M) * laneOnes (k+1) count) &&& (2^k * laneOnes (k+1) count) = 0)
    (i : Nat) (hi : i < count) : f i ≤ M := by
  let d := 2^k-1-M
  have hadj : P + d * laneOnes (k+1) count = packed (2^(k+1)) count (fun j => f j+d) := by
    rw [hp, scalarOnes _ _ _ (by omega), packed_add]
  have hd (j : Nat) : f j+d < 2^(k+1) := by
    have := hf j
    dsimp [d]
    rw [Nat.pow_succ]
    omega
  have e := raw_bound k count _ _ hadj hd check i hi
  dsimp [d] at e
  omega

end SidonC1a
