module

public import Werner3CopyCertify.FiniteSums
public import Werner3CopyCertify.Minimizers

@[expose] public section

namespace Werner3CopyCertify

def vectorSum {d : Nat} (f : Index d → Rat) : Rat :=
  sumFin d fun i => sumFin d fun j => sumFin d fun k => f (i,j,k)

theorem vectorSum_linear {d : Nat} (f g : Index d → Rat) (a b : Rat) :
    vectorSum (fun i => a*f i+b*g i) = a*vectorSum f+b*vectorSum g := by
  unfold vectorSum
  simp only [sumFin_linear]

theorem vectorSum_nonneg {d : Nat} (f : Index d → Rat) (h : ∀ i, 0 ≤ f i) :
    0 ≤ vectorSum f :=
  sumFin_nonneg d _ fun i => sumFin_nonneg d _ fun j => sumFin_nonneg d _ fun k => h (i,j,k)

def dot {d : Nat} (u v : Index d → Rat) : Rat := vectorSum fun i => u i*v i

theorem dot_comm {d : Nat} (u v : Index d → Rat) : dot u v = dot v u := by
  simp only [dot, Rat.mul_comm]

theorem dot_cauchy {d : Nat} (u v : Index d → Rat) : dot u v * dot u v ≤ dot u u * dot v v :=
  sum_cauchy vectorSum vectorSum_linear vectorSum_nonneg u v

private theorem dot_linear {d : Nat} (x y z : Index d → Rat) (a b : Rat) :
    dot x (fun i => a*y i + b*z i) = a*dot x y + b*dot x z := by
  unfold dot
  rw [show (fun i => x i * (a*y i+b*z i)) =
      (fun i => a*(x i*y i)+b*(x i*z i)) by funext i; grind only]
  exact vectorSum_linear _ _ _ _

private theorem orthogonal_rows {d : Nat} (c : Matrix d) (h : RankAtMostTwo c) :
    ∃ u v x y : Index d → Rat, dot v y = 0 ∧ ∀ i j, c i j = u i*v j + x i*y j := by
  rcases h with ⟨u,v,x,y,h⟩
  by_cases hv : dot v v = 0
  · refine ⟨u,v,x,y,?_,h⟩
    have hh := dot_cauchy v y
    rw [hv, Rat.zero_mul] at hh
    by_cases hz : dot v y = 0
    · exact hz
    · by_cases hp : 0 < dot v y
      · have := Rat.mul_pos hp hp; grind only
      · have hn : 0 < -dot v y := by grind only
        have := Rat.mul_pos hn hn
        grind only
  · let k := dot v y / dot v v
    refine ⟨fun i => u i+k*x i,v,x,fun j => 1*y j+(-k)*v j,?_,?_⟩
    · rw [dot_linear]
      have : k*dot v v = dot v y := Rat.div_mul_cancel hv
      grind only
    · intro i j; rw [h]; grind only

private theorem norm_of_orthogonal_rows {d : Nat} (c : Matrix d) (u v x y : Index d → Rat)
    (orth : dot v y = 0) (hc : ∀ i j, c i j = u i*v j+x i*y j) :
    normSq c = dot u u * dot v v + dot x x * dot y y := by
  change vectorSum (fun i => vectorSum (fun j => c i j*c i j)) = _
  have inner (i : Index d) : vectorSum (fun j => c i j*c i j) =
      dot v v*(u i*u i) + dot y y*(x i*x i) := by
    have he : (fun j => c i j*c i j) = (fun j => 1*((u i*u i)*(v j*v j) +
        (2*u i*x i)*(v j*y j)) + (x i*x i)*(y j*y j)) := by
      funext j; rw [hc]; grind only
    rw [he, vectorSum_linear, vectorSum_linear]
    change 1*(u i*u i*dot v v + 2*u i*x i*dot v y) + x i*x i*dot y y = _
    rw [orth]; grind only
  rw [show (fun i => _) = _ from funext inner, vectorSum_linear]
  change dot v v * dot u u + dot y y * dot x x = _
  grind only

theorem oneSite_of_rank_two {d : Nat} (c : Matrix d) (hr : RankAtMostTwo c) : 0 ≤ oneSite c := by
  rcases orthogonal_rows c hr with ⟨u,v,x,y,orth,h⟩
  have hn := norm_of_orthogonal_rows c u v x y orth h
  have ht : trace c = dot u v + dot x y := by
    change vectorSum (fun i => c i i) = _
    have he : (fun i => c i i) = (fun i => 1*(u i*v i)+1*(x i*y i)) := by
      funext i; rw [h]; grind only
    rw [he, vectorSum_linear]; simp [dot]
  have h1 := dot_cauchy u v
  have h2 := dot_cauchy x y
  have hs := square_nonneg (dot u v - dot x y)
  simp only [oneSite, t0, t3, sq, ht, hn]
  grind only

theorem curve_of_rank_two {d : Nat} (c : Matrix d) (hr : RankAtMostTwo c)
    {a : Rat} (ha : 0 ≤ a) (hb : a ≤ 1/2) (he : 0 ≤ endpoint c)
    (hcuts : 0 ≤ cutAverage c) : curve a * t0 c ≤ q a c :=
  curve_lower_bound a c ha hb he (oneSite_of_rank_two c hr) hcuts

end Werner3CopyCertify

end
