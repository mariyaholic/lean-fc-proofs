module

public import QhbQubitCertify.RowBounds
public import QhbQubitCertify.LoadCertificates

@[expose] public section

namespace QhbQubitCertify
open Load

private theorem ratio_from_twice (N k a g b : Nat) (hk : 2*k ≤ a)
    (hN : b ≤ 2*(N-k+1)) (h : a+g = 3*b) :
    (a+g)*k ≤ a*(3*(N-k+1)) := by
  have bound := Nat.mul_le_mul hk hN
  apply Nat.le_of_mul_le_mul_left (c := 2) (hc := by decide)
  rw [h]
  grind only

/-- Specialization of the finite imbalance sums to the shell ratios of S47,
S49 and S54. The parameter u is respectively 0, 2 or 1 for the three cases. -/
private theorem uniform_row (t s r c e u : Nat) (ht : 0 < t) (hr : s+r=2*t)
    (hc : c ≤ s) (he : (s-c)%2=e) (hu : u ≤ c+e) (hur : u ≤ r) :
    (r+12*t+2*u-3)^2 * overlapTypeRow (6*t-1) s t c ≤
    (if e=0 then 3*(r+4*t-1)*(2*r+12*t+u-3)
     else 9*(r+8*t+u-2)*(r+4*t-1)) * middleWeight (6*t-2) s t c := by
  let p := (s-c)/2
  let k := t-(c+p+e)
  let N := 6*t-2-s
  have hs : s=c+2*p+e := by dsimp [p]; omega
  have hbit : e ≤ 1 := by omega
  have half : (s-c+1)/2 = p+e := by dsimp [p]; omega
  by_cases ok : c+p+e ≤ t
  · have htk : t=c+p+e+k := by dsimp [k]; omega
    have hden : r-u + 2*(r+12*t+2*u-3) = 3*(r+8*t+u-2) := by omega
    have ratio := ratio_from_twice N k (r-u) (2*(r+12*t+2*u-3)) (r+8*t+u-2)
      (by omega) (by dsimp [N]; omega) hden
    have step := overlap_row_load (6*t-1) s t c N p e k (r-u) (2*(r+12*t+2*u-3))
      (by omega) (by dsimp [N]; omega) hs htk hbit (by dsimp [N]; omega) ratio
    have mw : middleWeight (6*t-2) s t c =
        choose s c * 2^c * choose (s-c) p * shell N k := by
      simp only [middleWeight, half, ← Nat.add_assoc, ok, ite_true]
      rfl
    rw [← mw] at step
    have hn : 2*(r+12*t+2*u-3) + 4*(r-u) = 6*(r+4*t-1) := by omega
    have ha : 2*(r+12*t+2*u-3) + 2*(r-u) = 2*(2*r+12*t+u-3) := by omega
    have hb : 2*(r+12*t+2*u-3) + (r-u) = 3*(r+8*t+u-2) := by omega
    rw [hn,ha,hb] at step
    generalize r+12*t+2*u-3 = d, r+4*t-1 = v, 2*r+12*t+u-3 = a,
      r+8*t+u-2 = b, overlapTypeRow (6*t-1) s t c = row,
      middleWeight (6*t-2) s t c = w at step ⊢
    split at step <;> simp_all only [ite_true, ite_false] <;> grind only
  · have zero : overlapTypeRow (6*t-1) s t c = 0 := by
      unfold overlapTypeRow
      apply sumBelow_zero
      intro b hb
      apply sumBelow_zero
      intro k _
      exact ite_eq_right (by omega)
    simp [zero]

theorem node_row_load (t s r c : Nat) (ht : 0<t) (hr : s+r=2*t)
    (hc : c ≤ s) (hp : c%2=s%2) :
    nodeDen t r * overlapTypeRow (6*t-1) s t c ≤
      nodeNum t r * boundaryNodeWeight (6*t-2) s t c := by
  have h := uniform_row t s r c 0 0 ht hr hc (by omega) (by omega) (by omega)
  have id : middleWeight (6*t-2) s t c = boundaryNodeWeight (6*t-2) s t c := by
    have half : (s-c+1)/2 = (s-c)/2 := by omega
    simp only [middleWeight, boundaryNodeWeight, half, hp, true_and, Nat.add_comm c ((s-c)/2)]
    split <;> split <;> first | rfl | omega | rename_i bad; exfalso; apply bad; omega
  simpa only [id, nodeDen, nodeNum, Nat.mul_zero, Nat.add_zero, ite_true] using h

theorem ordinary_row_load (t s r c : Nat) (ht : 0<t) (hr : s+r=2*t)
    (hc : c ≤ s) (hc' : 1 ≤ c) (hp : c%2≠s%2) (hr' : 2 ≤ r) :
    edgeDen t r * overlapTypeRow (6*t-1) s t c ≤
      edgeNum t r * middleWeight (6*t-2) s t c := by
  have h := uniform_row t s r c 1 2 ht hr hc (by omega) (by omega) hr'
  have hd : r+12*t+2*2-3 = r+12*t+1 := by omega
  simpa only [hd, edgeDen, edgeNum, Nat.add_sub_cancel, Nat.reduceEqDiff, ite_false] using h

theorem special_row_load (t s r : Nat) (ht : 0<t) (hr : s+r=2*t)
    (hp : s%2=1) :
    (r+12*t-1)^2 * overlapTypeRow (6*t-1) s t 0 ≤
      endNum t r * middleWeight (6*t-2) s t 0 := by
  have h := uniform_row t s r 0 1 1 ht hr (by omega) (by omega) (by omega) (by omega)
  have hd : r+12*t+2*1-3 = r+12*t-1 := by omega
  have hb : r+8*t+1-2 = r+8*t-1 := by omega
  simpa only [hd, hb, endNum, Nat.reduceEqDiff, ite_false] using h

end QhbQubitCertify

end
