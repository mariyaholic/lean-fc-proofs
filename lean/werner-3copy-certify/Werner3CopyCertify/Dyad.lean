module

public import Werner3CopyCertify.OneSite

@[expose] public section

namespace Werner3CopyCertify

def dyad {d : Nat} (u v : Index d → Rat) : Matrix d := fun i j => u i*v j

def combine {d : Nat} (s t : Rat) (A B : Matrix d) : Matrix d :=
  fun i j => s*A i j + t*B i j

def polarQ {d : Nat} (a : Rat) (A B : Matrix d) : Rat :=
  (q a (combine 1 1 A B) - q a A - q a B)/2

private def Quadratic {d : Nat} (f : Matrix d → Rat) : Prop :=
  ∀ s t A B, f (combine s t A B) =
    s*(s-t)*f A + s*t*f (combine 1 1 A B) + t*(t-s)*f B

private def Linear {d : Nat} (f : Matrix d → Rat) : Prop :=
  ∀ s t A B, f (combine s t A B) = s*f A+t*f B

private theorem quad_square {d} {f : Matrix d → Rat} (hf : Linear f) :
    Quadratic (fun M => f M * f M) := by
  intro s t A B
  dsimp only
  rw [hf s t, hf 1 1]; grind only

private theorem lin_sum {d n} {f : Fin n → Matrix d → Rat} (h : ∀ i, Linear (f i)) :
    Linear (fun M => sumFin n fun i => f i M) := by
  intro s t A B
  have hh (i : Fin n) := h i s t A B
  simp only [hh, sumFin_linear]

private theorem quad_sum {d n} {f : Fin n → Matrix d → Rat} (h : ∀ i, Quadratic (f i)) :
    Quadratic (fun M => sumFin n fun i => f i M) := by
  intro s t A B
  have aux (i : Fin n) : f i (combine s t A B) = 1*(s*(s-t)*f i A +
      s*t*f i (combine 1 1 A B)) + t*(t-s)*f i B := by rw [h]; grind only
  dsimp only
  rw [show (fun i => f i (combine s t A B)) = _ from funext aux, sumFin_linear, sumFin_linear, Rat.one_mul]

private theorem quad_add {d} {f g : Matrix d → Rat} (hf : Quadratic f) (hg : Quadratic g) :
    Quadratic (fun C => f C+g C) := by
  intro s t A B; simp only [hf s t, hg s t]; grind only

private theorem lin_entry {d} (i j : Index d) : Linear (fun M : Matrix d => M i j) :=
  fun _ _ _ _ => rfl

private theorem quadratic_q {d} (a : Rat) : Quadratic (q (d := d) a) := by
  have sq0 : Quadratic (t0 (d := d)) := by
    unfold t0 normSq
    repeat' (apply quad_sum; intro)
    exact quad_square (lin_entry _ _)
  have sq1 : Quadratic (t1 (d := d)) := by
    unfold t1
    apply quad_add; apply quad_add
    all_goals
      repeat' (apply quad_sum; intro)
      apply quad_square
      apply lin_sum; intro
      exact lin_entry _ _
  have sq2 : Quadratic (t2 (d := d)) := by
    unfold t2
    apply quad_add; apply quad_add
    all_goals
      repeat' (apply quad_sum; intro)
      apply quad_square
      apply lin_sum; intro
      apply lin_sum; intro
      exact lin_entry _ _
  have sq3 : Quadratic (t3 (d := d)) := by
    apply quad_square
    apply lin_sum; intro
    apply lin_sum; intro
    apply lin_sum; intro
    exact lin_entry _ _
  intro s t A B
  simp only [q, sq0 s t, sq1 s t, sq2 s t, sq3 s t]
  grind only

theorem q_combine {d} (a s t : Rat) (A B : Matrix d) :
    q a (combine s t A B) =
    s*s*q a A + 2*s*t*polarQ a A B + t*t*q a B := by
  have h := quadratic_q (d := d) a s t A B
  unfold polarQ; grind only

theorem q_combine_of_det {d} (a s t : Rat) (A B : Matrix d)
    (hA : 0 < q a A)
    (hdet : polarQ a A B * polarQ a A B ≤ q a A * q a B) :
    0 ≤ q a (combine s t A B) := by
  have hs := square_nonneg (q a A*s + polarQ a A B*t)
  have hd := Rat.mul_le_mul_of_nonneg_right hdet (square_nonneg t)
  have eqn : q a A * q a (combine s t A B) =
      (q a A*s+polarQ a A B*t)*(q a A*s+polarQ a A B*t) +
        (q a A*q a B)*(t*t) - (polarQ a A B * polarQ a A B)*(t*t) := by
    rw [q_combine]; grind only
  apply Classical.byContradiction
  intro neg
  have hm : q a (combine s t A B) < 0 := by grind only
  have bad := Rat.mul_lt_mul_of_pos_left hm hA
  rw [eqn, Rat.mul_zero] at bad
  grind only

end Werner3CopyCertify

end
