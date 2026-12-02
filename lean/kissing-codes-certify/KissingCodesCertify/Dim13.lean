module

public import KissingCodesCertify.Dim13Sound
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

@[expose] public section

namespace KissingCodesCertify

theorem dim13_rows (i : Nat) (hi : i < 1146) : dim13RowCheck i = true := by
  by_cases h0 : i < 50
  · exact dim13_block_sound 0 50 i (by omega) (by omega) dim13_part_00
  by_cases h1 : i < 100
  · exact dim13_block_sound 50 50 i (by omega) (by omega) dim13_part_01
  by_cases h2 : i < 150
  · exact dim13_block_sound 100 50 i (by omega) (by omega) dim13_part_02
  by_cases h3 : i < 200
  · exact dim13_block_sound 150 50 i (by omega) (by omega) dim13_part_03
  by_cases h4 : i < 250
  · exact dim13_block_sound 200 50 i (by omega) (by omega) dim13_part_04
  by_cases h5 : i < 300
  · exact dim13_block_sound 250 50 i (by omega) (by omega) dim13_part_05
  by_cases h6 : i < 350
  · exact dim13_block_sound 300 50 i (by omega) (by omega) dim13_part_06
  by_cases h7 : i < 400
  · exact dim13_block_sound 350 50 i (by omega) (by omega) dim13_part_07
  by_cases h8 : i < 450
  · exact dim13_block_sound 400 50 i (by omega) (by omega) dim13_part_08
  by_cases h9 : i < 500
  · exact dim13_block_sound 450 50 i (by omega) (by omega) dim13_part_09
  by_cases h10 : i < 550
  · exact dim13_block_sound 500 50 i (by omega) (by omega) dim13_part_10
  by_cases h11 : i < 600
  · exact dim13_block_sound 550 50 i (by omega) (by omega) dim13_part_11
  by_cases h12 : i < 650
  · exact dim13_block_sound 600 50 i (by omega) (by omega) dim13_part_12
  by_cases h13 : i < 700
  · exact dim13_block_sound 650 50 i (by omega) (by omega) dim13_part_13
  by_cases h14 : i < 750
  · exact dim13_block_sound 700 50 i (by omega) (by omega) dim13_part_14
  by_cases h15 : i < 800
  · exact dim13_block_sound 750 50 i (by omega) (by omega) dim13_part_15
  by_cases h16 : i < 850
  · exact dim13_block_sound 800 50 i (by omega) (by omega) dim13_part_16
  by_cases h17 : i < 900
  · exact dim13_block_sound 850 50 i (by omega) (by omega) dim13_part_17
  by_cases h18 : i < 950
  · exact dim13_block_sound 900 50 i (by omega) (by omega) dim13_part_18
  by_cases h19 : i < 1000
  · exact dim13_block_sound 950 50 i (by omega) (by omega) dim13_part_19
  by_cases h20 : i < 1050
  · exact dim13_block_sound 1000 50 i (by omega) (by omega) dim13_part_20
  by_cases h21 : i < 1100
  · exact dim13_block_sound 1050 50 i (by omega) (by omega) dim13_part_21
  exact dim13_block_sound 1100 46 i (by omega) (by omega) dim13_part_22

/-- The 1146 source vectors, in the exact integer coordinates of the
    diagonal form with weights 18,...,18,6,1. -/
noncomputable def dim13Points (i : Fin 1146) : Fin 13 → Int := dim13Point i.val

theorem dim13_norm (i : Fin 1146) :
    dot (dim13_weight (dim13Points i)) (dim13Points i) = 288 := by
  have h := dim13_rows i.val i.isLt
  simp only [dim13RowCheck, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem dim13_separated (i j : Fin 1146) (hij : i ≠ j) :
    dot (dim13_weight (dim13Points i)) (dim13Points j) +
      dot (dim13_weight (dim13Points i)) (dim13Points j) ≤ 288 := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have h := (dim13_row_sound i.val j.val j.isLt hne (dim13_rows i.val i.isLt)).2
  exact Int.add_le_add h h

open Lean.Grind Std
attribute [local instance] Lean.Grind.Ring.intCast
attribute [local instance] Lean.Grind.Semiring.natCast

/-- Realization of the 1146-vector code in a Euclidean ordered ring that
    contains roots of 18 and 6. -/
theorem dim13_kissing_code {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [Lean.Grind.OrderedRing R]
    (s t : R) (hs : s*s = 18) (ht : t*t = 6) :
    IsKissingCode 13 (288 : R) 1146 (fun i => dim13_realize s t (dim13Points i)) :=
  dim13_weighted_realization s t hs ht dim13Points dim13_norm dim13_separated

end KissingCodesCertify
