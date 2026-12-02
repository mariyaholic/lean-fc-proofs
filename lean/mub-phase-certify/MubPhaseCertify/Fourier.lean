module

public import MubPhaseCertify.Cyclotomic
public import MubPhaseCertify.PhaseVectors

@[expose] public section

namespace MubPhaseCertify

/-- The twelfth roots of unity in the integral basis 1, i, ω, iω. -/
def root12 (n : Int) : Cyc :=
  match n % 12 with
  | 0 => ⟨1,0,0,0⟩ | 1 => ⟨0,0,0,-1⟩ | 2 => ⟨1,0,1,0⟩
  | 3 => ⟨0,1,0,0⟩ | 4 => ⟨0,0,1,0⟩ | 5 => ⟨0,1,0,1⟩
  | 6 => ⟨-1,0,0,0⟩ | 7 => ⟨0,0,0,1⟩ | 8 => ⟨-1,0,-1,0⟩
  | 9 => ⟨0,-1,0,0⟩ | 10 => ⟨0,0,-1,0⟩ | _ => ⟨0,-1,0,-1⟩

/-- Exponent of a tensor-product Fourier character for the specified factors.
    The last coordinate varies fastest. -/
def character (factors : List Nat) (r k : Nat) : Int :=
  match factors with
  | [] => 0
  | n :: ns =>
      let block := ns.foldl (· * ·) 1
      let x := (r / block) % n
      let y := (k / block) % n
      (12 / n : Nat) * x * y + character ns r k

def spectrum (d : Nat) (factors : List Nat) (phase : Nat → Nat → Int)
    (a b k : Nat) : Cyc :=
  (List.range d).foldl (fun s r => s + root12 (phase b r - phase a r + character factors r k)) 0

def spectrumCheck (d m : Nat) (factors : List Nat) (phase : Nat → Nat → Int) : Bool :=
  (List.range m).all fun a => (List.range m).all fun b =>
    a >= b || (List.range d).all fun k =>
      Cyc.normSq (spectrum d factors phase a b k) == Cyc.ofInt d

end MubPhaseCertify

namespace MubPhaseCertify

private theorem foldl_equal_on_members {α β : Type} (xs : List α) (f g : β → α → β)
    (h : ∀ x ∈ xs, ∀ acc, f acc x = g acc x) (init : β) :
    xs.foldl f init = xs.foldl g init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x (by simp)]
    apply ih
    intro y hy acc
    exact h y (by simp [hy]) acc

theorem spectrum_congr_on_rows (d : Nat) (factors : List Nat)
    (p q : Nat → Nat → Int) (a b k : Nat)
    (h : ∀ r < d, p a r = q a r ∧ p b r = q b r) :
    spectrum d factors p a b k = spectrum d factors q a b k := by
  unfold spectrum
  apply foldl_equal_on_members
  intro r hr acc
  have hr' := List.mem_range.mp hr
  rw [(h r hr').1, (h r hr').2]

theorem spectrumCheck_congr (d m : Nat) (factors : List Nat)
    (p q : Nat → Nat → Int)
    (h : ∀ a < m, ∀ r < d, p a r = q a r)
    (hq : spectrumCheck d m factors q = true) :
    spectrumCheck d m factors p = true := by
  unfold spectrumCheck at hq ⊢
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  have hq' := List.all_eq_true.mp (List.all_eq_true.mp hq a ha) b hb
  by_cases hab : a >= b
  · simp [hab]
  · simp only [hab] at hq' ⊢
    apply List.all_eq_true.mpr
    intro k hk
    have hs := spectrum_congr_on_rows d factors p q a b k
      (fun r hr => ⟨h a (List.mem_range.mp ha) r hr, h b (List.mem_range.mp hb) r hr⟩)
    rw [hs]
    exact List.all_eq_true.mp hq' k hk

end MubPhaseCertify
