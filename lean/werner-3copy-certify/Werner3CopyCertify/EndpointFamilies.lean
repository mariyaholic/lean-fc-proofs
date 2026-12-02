module

public import Werner3CopyCertify.Minimizers

@[expose] public section

namespace Werner3CopyCertify

def bitFlip (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

def spinSign (i : Fin 2) : Rat := if i = 0 then 1 else -1

def flipIndex (i : Index 2) : Index 2 := (bitFlip i.1, bitFlip i.2.1, bitFlip i.2.2)

def spinSign3 (i : Index 2) : Rat := spinSign i.1 * spinSign i.2.1 * spinSign i.2.2

/-- The unnormalised three-qubit spin-flip bivector for arbitrary rational vectors. -/
def betaThree (x y : Index 2 → Rat) : Matrix 2 := fun i j =>
  (x i * y (flipIndex j) - y i * x (flipIndex j)) * spinSign3 j

theorem betaThree_rank_bound (x y : Index 2 → Rat) : RankAtMostTwo (betaThree x y) := by
  refine ⟨x, fun j => y (flipIndex j)*spinSign3 j, y,
    fun j => -(x (flipIndex j)*spinSign3 j), ?_⟩
  intro i j
  dsimp [betaThree]
  grind only

theorem betaThree_endpoint (x y : Index 2 → Rat) : endpoint (betaThree x y) = 0 := by
  simp [endpoint, q, t0, t1, t2, t3, normSq, tr1, tr2, tr3, tr12, tr13, tr23, trace,
    sq, sumFin, List.finRange, betaThree, flipIndex, bitFlip, spinSign3, spinSign]
  <;> grind only

/-- Identity on one qubit tensored with an arbitrary two-qubit dyad. -/
def familyOne (x y : Fin 2 → Fin 2 → Rat) : Matrix 2 := fun i j =>
  (if i.1 = j.1 then 1 else 0) * x i.2.1 i.2.2 * y j.2.1 j.2.2

theorem familyOne_rank_bound (x y : Fin 2 → Fin 2 → Rat) : RankAtMostTwo (familyOne x y) := by
  refine ⟨fun i => (if i.1 = 0 then 1 else 0) * x i.2.1 i.2.2,
    fun j => (if j.1 = 0 then 1 else 0) * y j.2.1 j.2.2,
    fun i => (if i.1 = 1 then 1 else 0) * x i.2.1 i.2.2,
    fun j => (if j.1 = 1 then 1 else 0) * y j.2.1 j.2.2, ?_⟩
  intro i j
  rcases i with ⟨i, k, l⟩
  rcases j with ⟨j, m, n⟩
  have hi : i = 0 ∨ i = 1 := by omega
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hi with hi | hi <;> rcases hj with hj | hj <;>
    subst i <;> subst j <;> simp [familyOne] <;> grind only

theorem familyOne_endpoint (x y : Fin 2 → Fin 2 → Rat) : endpoint (familyOne x y) = 0 := by
  simp [endpoint, q, t0, t1, t2, t3, normSq, tr1, tr2, tr3, tr12, tr13, tr23, trace,
    sq, sumFin, List.finRange, familyOne]
  <;> grind only

/-- A one-qubit dyad tensored with a two-qubit spin-flip bivector. -/
def familyTwo (u v : Fin 2 → Rat) (x y : Fin 2 → Fin 2 → Rat) : Matrix 2 := fun i j =>
  u i.1 * v j.1 *
    (x i.2.1 i.2.2 * y (bitFlip j.2.1) (bitFlip j.2.2) -
     y i.2.1 i.2.2 * x (bitFlip j.2.1) (bitFlip j.2.2)) *
    spinSign j.2.1 * spinSign j.2.2

theorem familyTwo_rank_bound (u v : Fin 2 → Rat) (x y : Fin 2 → Fin 2 → Rat) :
    RankAtMostTwo (familyTwo u v x y) := by
  refine ⟨fun i => u i.1*x i.2.1 i.2.2,
    fun j => v j.1*y (bitFlip j.2.1) (bitFlip j.2.2)*spinSign j.2.1*spinSign j.2.2,
    fun i => u i.1*y i.2.1 i.2.2,
    fun j => -(v j.1*x (bitFlip j.2.1) (bitFlip j.2.2)*spinSign j.2.1*spinSign j.2.2), ?_⟩
  intro i j
  dsimp [familyTwo]
  grind only

theorem familyTwo_endpoint (u v : Fin 2 → Rat) (x y : Fin 2 → Fin 2 → Rat) :
    endpoint (familyTwo u v x y) = 0 := by
  simp [endpoint, q, t0, t1, t2, t3, normSq, tr1, tr2, tr3, tr12, tr13, tr23, trace,
    sq, sumFin, List.finRange, familyTwo, bitFlip, spinSign]
  <;> grind only

end Werner3CopyCertify

end
