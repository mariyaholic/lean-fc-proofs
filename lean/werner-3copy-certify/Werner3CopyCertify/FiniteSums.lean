module

public import Werner3CopyCertify.Basic

@[expose] public section

namespace Werner3CopyCertify

theorem square_nonneg (a : Rat) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -a := by grind
    have := Rat.mul_nonneg hn hn
    grind

private theorem map_sum_linear (l : List ι) (f g : ι → Rat) (a b : Rat) :
    (l.map fun i => a*f i + b*g i).sum = a*(l.map f).sum + b*(l.map g).sum := by
  induction l with
  | nil => simp <;> grind
  | cons x l ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; grind

theorem sumFin_linear (d : Nat) (f g : Fin d → Rat) (a b : Rat) :
    (sumFin d fun i => a*f i + b*g i) = a*sumFin d f + b*sumFin d g :=
  map_sum_linear _ _ _ _ _

theorem sumFin_scale (d : Nat) (f : Fin d → Rat) (a : Rat) :
    (sumFin d fun i => a*f i) = a*sumFin d f := by
  simpa [Rat.add_zero] using sumFin_linear d f f a 0

theorem sumFin_add (d : Nat) (f g : Fin d → Rat) :
    (sumFin d fun i => f i+g i) = sumFin d f + sumFin d g := by
  simpa using sumFin_linear d f g 1 1

private theorem map_sum_nonneg (l : List ι) (f : ι → Rat) (h : ∀ i, 0 ≤ f i) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => exact Rat.le_refl
  | cons x l ih => simp only [List.map_cons, List.sum_cons]; exact Rat.add_nonneg (h x) ih

theorem sumFin_nonneg (d : Nat) (f : Fin d → Rat) (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin d f := map_sum_nonneg _ f h

private theorem const_sum (l : List ι) (c : Rat) :
    (l.map fun _ => c).sum = (l.length : Rat)*c := by
  induction l with
  | nil => simp <;> grind
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih, Rat.natCast_add]
    grind

theorem sumFin_const (d : Nat) (c : Rat) : (sumFin d fun _ => c) = (d : Rat)*c := by
  simp only [sumFin, const_sum, List.length_finRange]

theorem sumFin_delta (d : Nat) (i : Fin d) (f : Fin d → Rat) :
    (sumFin d fun j => if j = i then f j else 0) = f i := by
  have aux (l : List (Fin d)) (hn : l.Nodup) :
      (l.map fun j => if j = i then f j else 0).sum = (if i ∈ l then f i else 0) := by
    induction l with
    | nil => simp <;> grind
    | cons x xs ih =>
      obtain ⟨hx, hd⟩ := List.nodup_cons.mp hn
      simp only [List.map_cons, List.sum_cons, ih hd, List.mem_cons]
      by_cases he : x = i
      · subst x; simp [hx, Rat.add_zero]
      · simp [he, Ne.symm he, Rat.zero_add]
  simpa [sumFin] using aux (List.finRange d) (List.nodup_finRange d)

private theorem discriminant_nonpos (U V T : Rat) (pU : 0 ≤ U)
    (quad : ∀ a b : Rat, 0 ≤ a*a*U + 2*a*b*T + b*b*V) : T*T ≤ U*V := by
  by_cases hU : U = 0
  · have h : T = 0 := by
      apply Classical.byContradiction
      intro ht
      have bad := quad (-((V+1)/T)) 1
      rw [hU] at bad
      have cancel := Rat.div_mul_cancel (a := V+1) ht
      have hh := quad 0 1
      have he : -((V+1)/T) * -((V+1)/T) * 0 + 2 * -((V+1)/T) * 1 * T + 1 * 1 * V = -(V+2) := by grind only
      rw [he] at bad
      grind only
    rw [h, hU]; simp
  · have h := quad (-T) U
    have hp : 0 < U := by grind only
    apply Classical.byContradiction
    intro hn
    have hneg : 0 < T*T-U*V := by grind only
    have hpneg := Rat.mul_pos hp hneg
    have he : (-T)*(-T)*U + 2*(-T)*U*T + U*U*V = -(U*(T*T-U*V)) := by grind only
    rw [he] at h
    grind only
/-- A finite sum satisfies Cauchy's inequality over the rationals. -/
theorem sum_cauchy {ι : Type} (S : (ι → Rat) → Rat)
    (lin : ∀ f g a b, S (fun i => a*f i + b*g i) = a*S f + b*S g)
    (pos : ∀ f, (∀ i, 0 ≤ f i) → 0 ≤ S f) (u v : ι → Rat) :
    let U := S (fun i => u i*u i)
    let V := S (fun i => v i*v i)
    let T := S (fun i => u i*v i)
    T*T ≤ U*V := by
  dsimp only
  let U := S fun i => u i*u i
  let V := S fun i => v i*v i
  let T := S fun i => u i*v i
  change T*T ≤ U*V
  have pU : 0 ≤ U := pos _ fun i => square_nonneg _
  have pV : 0 ≤ V := pos _ fun i => square_nonneg _
  have quad (a b : Rat) : 0 ≤ a*a*U + 2*a*b*T + b*b*V := by
    have h := pos (fun i => (a*u i+b*v i)*(a*u i+b*v i)) (fun _ => square_nonneg _)
    have eqn : (fun i => (a*u i+b*v i)*(a*u i+b*v i)) =
        (fun i => 1*(a*a*(u i*u i) + 2*a*b*(u i*v i)) + b*b*(v i*v i)) := by
      funext i; grind
    rw [eqn, lin, lin] at h
    simpa [U,T,V] using h
  exact discriminant_nonpos U V T pU quad

end Werner3CopyCertify

end
