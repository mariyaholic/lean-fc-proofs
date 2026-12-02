module

public import KissingCodesCertify.Basic
public import KissingCodesCertify.Dim11
public import KissingCodesCertify.Dim11Packed
public import KissingCodesCertify.Dim11Rows00
public import KissingCodesCertify.Dim11Rows01
public import KissingCodesCertify.Dim11Rows02
public import KissingCodesCertify.Dim11Rows03
public import KissingCodesCertify.Dim11Rows04
public import KissingCodesCertify.Dim11Rows05
public import KissingCodesCertify.Dim11Rows06
public import KissingCodesCertify.Dim11Rows07
public import KissingCodesCertify.Dim11Rows08
public import KissingCodesCertify.Dim11Rows09
public import KissingCodesCertify.Dim11Rows10
public import KissingCodesCertify.Dim11Rows11
public import KissingCodesCertify.Dim11Rows12
public import KissingCodesCertify.Dim11Rows13
public import KissingCodesCertify.Dim11Rows14
public import KissingCodesCertify.Dim11Rows15
public import KissingCodesCertify.Dim11Rows16
public import KissingCodesCertify.Dim11Rows17
public import KissingCodesCertify.Dim11Rows18
public import KissingCodesCertify.Dim11Rows19
public import KissingCodesCertify.Dim11Rows20
public import KissingCodesCertify.Dim11Rows21
public import KissingCodesCertify.Dim11Rows22
public import KissingCodesCertify.Dim11Rows23
public import KissingCodesCertify.Dim11Rows24
public import KissingCodesCertify.Dim11Rows25
public import KissingCodesCertify.Dim11Rows26
public import KissingCodesCertify.Dim11Rows27
public import KissingCodesCertify.Dim11Rows28
public import KissingCodesCertify.Dim11Rows29
public import KissingCodesCertify.Dim11Rows30
public import KissingCodesCertify.Dim13Checks
public import KissingCodesCertify.Dim13Data
public import KissingCodesCertify.Dim13Geometry
public import KissingCodesCertify.Dim13
public import KissingCodesCertify.Dim13Part00
public import KissingCodesCertify.Dim13Part01
public import KissingCodesCertify.Dim13Part02
public import KissingCodesCertify.Dim13Part03
public import KissingCodesCertify.Dim13Part04
public import KissingCodesCertify.Dim13Part05
public import KissingCodesCertify.Dim13Part06
public import KissingCodesCertify.Dim13Part07
public import KissingCodesCertify.Dim13Part08
public import KissingCodesCertify.Dim13Part09
public import KissingCodesCertify.Dim13Part10
public import KissingCodesCertify.Dim13Part11
public import KissingCodesCertify.Dim13Part12
public import KissingCodesCertify.Dim13Part13
public import KissingCodesCertify.Dim13Part14
public import KissingCodesCertify.Dim13Part15
public import KissingCodesCertify.Dim13Part16
public import KissingCodesCertify.Dim13Part17
public import KissingCodesCertify.Dim13Part18
public import KissingCodesCertify.Dim13Part19
public import KissingCodesCertify.Dim13Part20
public import KissingCodesCertify.Dim13Part21
public import KissingCodesCertify.Dim13Part22
public import KissingCodesCertify.Dim13Sound
public import KissingCodesCertify.Dim25to31
public import KissingCodesCertify.LeechAssembly
public import KissingCodesCertify.LeechE7Integral
public import KissingCodesCertify.LeechLattice
public import KissingCodesCertify.LeechPartitionD5
public import KissingCodesCertify.LeechPartitionE7
public import KissingCodesCertify.LeechSubset
public import KissingCodesCertify.PackedGram
public import KissingCodesCertify.QSqrt2
public import KissingCodesCertify.Refutations

@[expose] public section

namespace KissingCodesCertify

open Dim11Packed

private theorem checkedSlice (start length : Nat) (bound : start + length ≤ 604)
    (rows : ∀ k : Fin length, checkRow ⟨start + k.val, by omega⟩)
    (i : Fin 604) (lo : start ≤ i.val) (hi : i.val < start + length) : checkRow i := by
  let k : Fin length := ⟨i.val - start, by omega⟩
  have eq : (⟨start + k.val, by omega⟩ : Fin 604) = i := Fin.ext (by dsimp [k]; omega)
  exact eq ▸ rows k

private theorem dim11_rows (i : Fin 604) : checkRow i := by
  by_cases h0 : i.val < 20
  · exact checkedSlice 0 20 (by decide) rows00 i (by omega) (by omega)
  by_cases h1 : i.val < 40
  · exact checkedSlice 20 20 (by decide) rows01 i (by omega) (by omega)
  by_cases h2 : i.val < 60
  · exact checkedSlice 40 20 (by decide) rows02 i (by omega) (by omega)
  by_cases h3 : i.val < 80
  · exact checkedSlice 60 20 (by decide) rows03 i (by omega) (by omega)
  by_cases h4 : i.val < 100
  · exact checkedSlice 80 20 (by decide) rows04 i (by omega) (by omega)
  by_cases h5 : i.val < 120
  · exact checkedSlice 100 20 (by decide) rows05 i (by omega) (by omega)
  by_cases h6 : i.val < 140
  · exact checkedSlice 120 20 (by decide) rows06 i (by omega) (by omega)
  by_cases h7 : i.val < 160
  · exact checkedSlice 140 20 (by decide) rows07 i (by omega) (by omega)
  by_cases h8 : i.val < 180
  · exact checkedSlice 160 20 (by decide) rows08 i (by omega) (by omega)
  by_cases h9 : i.val < 200
  · exact checkedSlice 180 20 (by decide) rows09 i (by omega) (by omega)
  by_cases h10 : i.val < 220
  · exact checkedSlice 200 20 (by decide) rows10 i (by omega) (by omega)
  by_cases h11 : i.val < 240
  · exact checkedSlice 220 20 (by decide) rows11 i (by omega) (by omega)
  by_cases h12 : i.val < 260
  · exact checkedSlice 240 20 (by decide) rows12 i (by omega) (by omega)
  by_cases h13 : i.val < 280
  · exact checkedSlice 260 20 (by decide) rows13 i (by omega) (by omega)
  by_cases h14 : i.val < 300
  · exact checkedSlice 280 20 (by decide) rows14 i (by omega) (by omega)
  by_cases h15 : i.val < 320
  · exact checkedSlice 300 20 (by decide) rows15 i (by omega) (by omega)
  by_cases h16 : i.val < 340
  · exact checkedSlice 320 20 (by decide) rows16 i (by omega) (by omega)
  by_cases h17 : i.val < 360
  · exact checkedSlice 340 20 (by decide) rows17 i (by omega) (by omega)
  by_cases h18 : i.val < 380
  · exact checkedSlice 360 20 (by decide) rows18 i (by omega) (by omega)
  by_cases h19 : i.val < 400
  · exact checkedSlice 380 20 (by decide) rows19 i (by omega) (by omega)
  by_cases h20 : i.val < 420
  · exact checkedSlice 400 20 (by decide) rows20 i (by omega) (by omega)
  by_cases h21 : i.val < 440
  · exact checkedSlice 420 20 (by decide) rows21 i (by omega) (by omega)
  by_cases h22 : i.val < 460
  · exact checkedSlice 440 20 (by decide) rows22 i (by omega) (by omega)
  by_cases h23 : i.val < 480
  · exact checkedSlice 460 20 (by decide) rows23 i (by omega) (by omega)
  by_cases h24 : i.val < 500
  · exact checkedSlice 480 20 (by decide) rows24 i (by omega) (by omega)
  by_cases h25 : i.val < 520
  · exact checkedSlice 500 20 (by decide) rows25 i (by omega) (by omega)
  by_cases h26 : i.val < 540
  · exact checkedSlice 520 20 (by decide) rows26 i (by omega) (by omega)
  by_cases h27 : i.val < 560
  · exact checkedSlice 540 20 (by decide) rows27 i (by omega) (by omega)
  by_cases h28 : i.val < 580
  · exact checkedSlice 560 20 (by decide) rows28 i (by omega) (by omega)
  by_cases h29 : i.val < 600
  · exact checkedSlice 580 20 (by decide) rows29 i (by omega) (by omega)
  exact checkedSlice 600 4 (by decide) rows30 i (by omega) (by omega)

private theorem dim11_bound (a b : Int) (hp : 2*a + 3*b ≤ 36) (hm : 2*a - 3*b ≤ 36) :
    nonneg ⟨36 - 2*a, -2*b⟩ := by
  have ha : 0 ≤ 36 - 2*a := by omega
  by_cases hb : b ≤ 0
  · unfold nonneg
    dsimp only
    rw [if_pos ha, if_pos (show 0 ≤ -2*b by omega)]
    trivial
  · have hb' : 0 < b := by omega
    have hs := Int.mul_self_le_mul_self (a := 3*b) (b := 36-2*a) (by omega) (by omega)
    have hh := Int.mul_nonneg (Int.le_of_lt hb') (Int.le_of_lt hb')
    have hn : 2*(-2*b)*(-2*b) ≤ (36-2*a)*(36-2*a) := by grind
    unfold nonneg
    dsimp only
    rw [if_pos ha, if_neg (show ¬0 ≤ -2*b by omega)]
    exact hn

/-- The 604 Appendix vectors over the ordered algebraic integers in √2. -/
theorem kissing_11 : IsKissingCode 11 dim11Radius 604 dim11Point := by
  refine ⟨dim11_radius_positive, dim11_norm, ?_⟩
  intro i j hij
  have h := dim11_rows i
  have ne : i.val ≠ j.val := fun e => hij (Fin.ext e)
  have hp := PackedGram.offDiagonal (formPlus i) bound i j ne (by
    simpa only [Nat.one_shiftLeft] using h.1)
  have hm := PackedGram.offDiagonal (formMinus i) bound i j ne (by
    simpa only [Nat.one_shiftLeft] using h.2)
  rw [formPlus_value, bound_value] at hp
  rw [formMinus_value, bound_value] at hm
  let x := dot (dim11Point i) (dim11Point j)
  change nonneg ⟨36 - (x.a + x.a), 0 - (x.b + x.b)⟩
  simpa only [Int.two_mul, Int.zero_sub, Int.neg_add, Int.neg_mul] using
    dim11_bound x.a x.b hp hm

/-- A positive rational quadratic form on 13 coordinates with 1146 points.
Dividing its inner products by 288 gives the unit Gram matrix. -/
theorem rational_kissing_13 :
    (∃ p : Fin 1146 → Fin 13 → Int,
      (∀ i, dot (dim13_weight (p i)) (p i) = 288) ∧
      (∀ i j, i ≠ j → 2 * dot (dim13_weight (p i)) (p j) ≤ 288)) ∧
    1130 < 1146 := by
  refine ⟨⟨dim13Points, dim13_norm, ?_⟩, by decide⟩
  intro i j h
  simpa only [Int.two_mul] using dim13_separated i j h

end KissingCodesCertify
