module

public import KissingCodesCertify.Dim13Checks

@[expose] public section

namespace KissingCodesCertify

theorem dim13_limit_read (i : Nat) (hi : i < 1146) : PackedGram.read i dim13Limit = 144 := by
  have hpow : (2^1146-1).testBit i = true := by
    simpa only [hi, decide_true] using Nat.testBit_two_pow_sub_one 1146 i
  have heq := congrArg (fun n : Nat => (n-1).testBit i) (Nat.one_shiftLeft 1146)
  have hb : (((1 : Nat) <<< 1146) - 1).testBit i = true := heq.trans hpow
  change (Nat.testBit 0 i).toNat + 2 * ((Nat.testBit 0 i).toNat + 2 *
    ((Nat.testBit 0 i).toNat + 2 * ((Nat.testBit 0 i).toNat + 2 *
    ((((1 <<< 1146) - 1).testBit i).toNat + 2 * ((Nat.testBit 0 i).toNat + 2 *
    ((Nat.testBit 0 i).toNat + 2 * ((((1 <<< 1146) - 1).testBit i).toNat + 2 * 0))))))) = 144
  rw [hb]
  simp

theorem dim13_row_sound (i j : Nat) (hj : j < 1146) (hij : i ≠ j)
    (h : dim13RowCheck i = true) :
    dot (dim13_weight (dim13Point i)) (dim13Point i) = 288 ∧
    dot (dim13_weight (dim13Point i)) (dim13Point j) ≤ 144 := by
  simp only [dim13RowCheck, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, ?_⟩
  let a := PackedGram.linear (dim13_weight (dim13Point i)) dim13Column
  have hp : PackedGram.greater a.pos (PackedGram.add a.neg dim13Limit) = 2^i := by
    simpa [a, Nat.one_shiftLeft] using h.2
  have hv := PackedGram.offDiagonal a dim13Limit i j hij hp
  rw [dim13_limit_read j hj] at hv
  rw [show PackedGram.value a j = dot (dim13_weight (dim13Point i)) (dim13Point j) from PackedGram.value_linear _ _ _] at hv
  exact hv

theorem dim13_block_sound (start count i : Nat) (hlo : start ≤ i) (hhi : i < start + count)
    (h : dim13CheckBlock start count = true) : dim13RowCheck i = true := by
  have hh := (List.all_eq_true.mp h) (i-start) (List.mem_range.mpr (by omega))
  have heq : start + (i-start) = i := by omega
  simpa [dim13CheckBlock, heq] using hh

end KissingCodesCertify
