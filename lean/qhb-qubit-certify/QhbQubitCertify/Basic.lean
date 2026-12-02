module

@[expose] public section

namespace QhbQubitCertify

/-- Pascal's triangle, including its zero entries above the diagonal. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n+1, j+1 => choose n j + choose n (j+1)

/-- Sum over the indices strictly below the first argument. -/
def sumBelow {α : Type} [Zero α] [Add α] : Nat → (Nat → α) → α
  | 0, _ => 0
  | n+1, f => sumBelow n f + f n

def shell (n j : Nat) : Nat := 3^j * choose n j

def volume (n t : Nat) : Nat := sumBelow (t+1) (shell n)

/-- Coefficient of degree j in the quaternary shell character polynomial (S1). -/
def krawtchouk (n s j : Nat) : Int :=
  sumBelow (j+1) fun i =>
    (-1 : Int)^i * (3 : Int)^(j-i) * choose s i * choose (n-s) (j-i)

def lloyd (n s t : Nat) : Int := sumBelow (t+1) (krawtchouk n s)

theorem volume_pos (n t : Nat) : 0 < volume n t := by
  induction t with
  | zero => simp [volume, sumBelow, shell, choose]
  | succ t ih =>
    change 0 < volume n t + shell n (t+1)
    omega

theorem choose_zero_succ (j : Nat) : choose 0 (j+1) = 0 := rfl

private theorem sumBelow_single_zero {α : Type} [Zero α] [Add α]
    (hz : ∀ a : α, 0 + a = a) (h0 : ∀ a : α, a + 0 = a)
    (f : Nat → α) (h : ∀ j, f (j+1) = 0) (n : Nat) :
    sumBelow (n+1) f = f 0 := by
  induction n with
  | zero => exact hz _
  | succ n ih => rw [sumBelow, h, h0, ih]

theorem krawtchouk_at_zero (n j : Nat) : krawtchouk n 0 j = shell n j := by
  unfold krawtchouk
  rw [sumBelow_single_zero Int.zero_add Int.add_zero _ (by simp [choose_zero_succ]) j]
  simp [shell, choose]

theorem lloyd_at_zero (n t : Nat) : lloyd n 0 t = volume n t := by
  induction t with
  | zero => simpa [lloyd, volume, sumBelow] using krawtchouk_at_zero n 0
  | succ t ih =>
    change lloyd n 0 t + krawtchouk n 0 (t+1) = ((volume n t + shell n (t+1) : Nat) : Int)
    rw [ih, krawtchouk_at_zero, Int.natCast_add]

end QhbQubitCertify

end
