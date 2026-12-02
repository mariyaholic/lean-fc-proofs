module

public import QhbQubitCertify.Basic

@[expose] public section

namespace QhbQubitCertify

theorem sumBelow_mono {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i ≤ g i) : sumBelow n f ≤ sumBelow n g := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    simp only [sumBelow]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem sumBelow_zero {n : Nat} {f : Nat → Nat}
    (h : ∀ i, i < n → f i = 0) : sumBelow n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumBelow, ih (fun i hi => h i (by omega)), h n (by omega), Nat.add_zero]

/-- The number of words of one coordinate type. On the differing support, `c`
coordinates match neither center and `b` match the second center. Outside it,
`k` coordinates are nonzero. -/
def typeMultiplicity (n s c b k : Nat) : Nat :=
  choose s c * 2 ^ c * choose (s - c) b * choose (n - s) k * 3 ^ k

/-- The exact type sum for the intersection of radius-`t` balls at separation
`s` in `n` quaternary coordinates. Invalid center separation has count zero. -/
def intersection (n s t : Nat) : Nat :=
  if s ≤ n then
    sumBelow (s + 1) fun c =>
      sumBelow (s - c + 1) fun b =>
        sumBelow (n - s + 1) fun k =>
          if b + c + k ≤ t ∧ s - b + k ≤ t then
            typeMultiplicity n s c b k
          else 0
  else 0

/-- The type sum for the intersection of the two exact radius-`t` shells. -/
def shellIntersection (n s t : Nat) : Nat :=
  if s ≤ n then
    sumBelow (s + 1) fun c =>
      sumBelow (s - c + 1) fun b =>
        sumBelow (n - s + 1) fun k =>
          if b + c + k = t ∧ s - b + k = t then
            typeMultiplicity n s c b k
          else 0
  else 0

theorem intersection_invalid (n s t : Nat) (h : n < s) :
    intersection n s t = 0 := by
  simp [intersection, Nat.not_le_of_gt h]

theorem shellIntersection_invalid (n s t : Nat) (h : n < s) :
    shellIntersection n s t = 0 := by
  simp [shellIntersection, Nat.not_le_of_gt h]

/-- Enlarging both radii includes every previous type. -/
theorem intersection_radius_mono (n s t u : Nat) (h : t ≤ u) :
    intersection n s t ≤ intersection n s u := by
  unfold intersection
  split
  · apply sumBelow_mono
    intro c _
    apply sumBelow_mono
    intro b _
    apply sumBelow_mono
    intro k _
    split <;> split <;> simp_all <;> omega
  · exact Nat.le_refl 0

/-- Exact shell intersections are included in the corresponding ball overlap. -/
theorem shellIntersection_le_intersection (n s t : Nat) :
    shellIntersection n s t ≤ intersection n s t := by
  unfold shellIntersection intersection
  split
  · apply sumBelow_mono
    intro c _
    apply sumBelow_mono
    intro b _
    apply sumBelow_mono
    intro k _
    split <;> split <;> simp_all <;> omega
  · exact Nat.le_refl 0

/-- Two balls with center separation greater than twice their radius are disjoint. -/
theorem intersection_disjoint (n s t : Nat) (h : 2 * t < s) :
    intersection n s t = 0 := by
  unfold intersection
  split
  · apply sumBelow_zero
    intro c hc
    apply sumBelow_zero
    intro b hb
    apply sumBelow_zero
    intro k _
    have hb' : b ≤ s := by omega
    split
    · rename_i hh
      omega
    · rfl
  · rfl

end QhbQubitCertify

end
