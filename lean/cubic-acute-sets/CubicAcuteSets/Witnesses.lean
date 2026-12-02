module

public import CubicAcuteSets.Basic
public import CubicAcuteSets.FastCheck
public import CubicAcuteSets.Structure

/-!
# Cubic Acute Sets: Certified Baseline Witnesses and Lifted Bounds

Encodes explicit acute witnesses for dimensions `0` through `15`, verifies each via
`checkAcuteMatrix_sound` using kernel `decide`, and derives lifted lower bounds for
higher dimensions from the general composition theorems in `Structure.lean`.
-/

@[expose] public section

namespace CubicAcuteSets

section BaselineWitnesses

def witnessMasks0 : List Nat :=
  [0]

def witness0 : List (Point 0) :=
  witnessMasks0.map (ofMask 0)

theorem isAcute_witness0 : IsAcute witness0 :=
  (checkAcuteMatrix_sound (n := 0) (xs := witnessMasks0) (by decide)).2

theorem hasAcuteSet_0_1 : HasAcuteSet 0 1 :=
  ⟨witness0, isAcute_witness0, rfl⟩

def witnessMasks1 : List Nat :=
  [0, 1]

def witness1 : List (Point 1) :=
  witnessMasks1.map (ofMask 1)

theorem isAcute_witness1 : IsAcute witness1 :=
  (checkAcuteMatrix_sound (n := 1) (xs := witnessMasks1) (by decide)).2

theorem hasAcuteSet_1_2 : HasAcuteSet 1 2 :=
  ⟨witness1, isAcute_witness1, rfl⟩

def witnessMasks2 : List Nat :=
  [0, 3]

def witness2 : List (Point 2) :=
  witnessMasks2.map (ofMask 2)

theorem isAcute_witness2 : IsAcute witness2 :=
  (checkAcuteMatrix_sound (n := 2) (xs := witnessMasks2) (by decide)).2

theorem hasAcuteSet_2_2 : HasAcuteSet 2 2 :=
  ⟨witness2, isAcute_witness2, rfl⟩

def witnessMasks3 : List Nat :=
  [0, 3, 5, 6]

def witness3 : List (Point 3) :=
  witnessMasks3.map (ofMask 3)

theorem isAcute_witness3 : IsAcute witness3 :=
  (checkAcuteMatrix_sound (n := 3) (xs := witnessMasks3) (by decide)).2

theorem hasAcuteSet_3_4 : HasAcuteSet 3 4 :=
  ⟨witness3, isAcute_witness3, rfl⟩

def witnessMasks4 : List Nat :=
  [1, 6, 10, 12, 15]

def witness4 : List (Point 4) :=
  witnessMasks4.map (ofMask 4)

theorem isAcute_witness4 : IsAcute witness4 :=
  (checkAcuteMatrix_sound (n := 4) (xs := witnessMasks4) (by decide)).2

theorem hasAcuteSet_4_5 : HasAcuteSet 4 5 :=
  ⟨witness4, isAcute_witness4, rfl⟩

def witnessMasks5 : List Nat :=
  [0, 15, 17, 18, 20, 24]

def witness5 : List (Point 5) :=
  witnessMasks5.map (ofMask 5)

theorem isAcute_witness5 : IsAcute witness5 :=
  (checkAcuteMatrix_sound (n := 5) (xs := witnessMasks5) (by decide)).2

theorem hasAcuteSet_5_6 : HasAcuteSet 5 6 :=
  ⟨witness5, isAcute_witness5, rfl⟩

def witnessMasks6 : List Nat :=
  [0, 11, 21, 30, 38, 45, 51, 56]

def witness6 : List (Point 6) :=
  witnessMasks6.map (ofMask 6)

theorem isAcute_witness6 : IsAcute witness6 :=
  (checkAcuteMatrix_sound (n := 6) (xs := witnessMasks6) (by decide)).2

theorem hasAcuteSet_6_8 : HasAcuteSet 6 8 :=
  ⟨witness6, isAcute_witness6, rfl⟩

def witnessMasks7 : List Nat :=
  [0, 45, 51, 62, 70, 75, 85, 88, 96]

def witness7 : List (Point 7) :=
  witnessMasks7.map (ofMask 7)

theorem isAcute_witness7 : IsAcute witness7 :=
  (checkAcuteMatrix_sound (n := 7) (xs := witnessMasks7) (by decide)).2

theorem hasAcuteSet_7_9 : HasAcuteSet 7 9 :=
  ⟨witness7, isAcute_witness7, rfl⟩

def witnessMasks8 : List Nat :=
  [0, 109, 115, 126, 134, 139, 149, 152, 160, 192]

def witness8 : List (Point 8) :=
  witnessMasks8.map (ofMask 8)

theorem isAcute_witness8 : IsAcute witness8 :=
  (checkAcuteMatrix_sound (n := 8) (xs := witnessMasks8) (by decide)).2

theorem hasAcuteSet_8_10 : HasAcuteSet 8 10 :=
  ⟨witness8, isAcute_witness8, rfl⟩

def witnessMasks9 : List Nat :=
  [
    0, 30, 45, 51, 195, 216, 238, 245, 325, 347, 360, 374,
    390, 413, 427, 432
  ]

def witness9 : List (Point 9) :=
  witnessMasks9.map (ofMask 9)

theorem isAcute_witness9 : IsAcute witness9 :=
  (checkAcuteMatrix_sound (n := 9) (xs := witnessMasks9) (by decide)).2

theorem hasAcuteSet_9_16 : HasAcuteSet 9 16 :=
  ⟨witness9, isAcute_witness9, rfl⟩

def witnessMasks10 : List Nat :=
  [
    0, 106, 154, 213, 309, 431, 481, 502, 631, 675, 701, 740,
    775, 889, 944, 973, 979
  ]

def witness10 : List (Point 10) :=
  witnessMasks10.map (ofMask 10)

theorem isAcute_witness10 : IsAcute witness10 :=
  (checkAcuteMatrix_sound (n := 10) (xs := witnessMasks10) (by decide)).2

theorem hasAcuteSet_10_17 : HasAcuteSet 10 17 :=
  ⟨witness10, isAcute_witness10, rfl⟩

def witnessMasks11 : List Nat :=
  [
    3, 48, 249, 329, 418, 574, 683, 732, 791, 848, 869, 909,
    1100, 1151, 1157, 1333, 1502, 1602, 1696, 1751, 1817, 1836, 1899, 2033
  ]

def witness11 : List (Point 11) :=
  witnessMasks11.map (ofMask 11)

theorem isAcute_witness11 : IsAcute witness11 :=
  (checkAcuteMatrix_sound (n := 11) (xs := witnessMasks11) (by decide)).2

theorem hasAcuteSet_11_24 : HasAcuteSet 11 24 :=
  ⟨witness11, isAcute_witness11, rfl⟩

def witnessMasks12 : List Nat :=
  [
    139, 254, 274, 349, 583, 720, 801, 908, 1069, 1122, 1460, 1473,
    1566, 1715, 1912, 2031, 2103, 2208, 2411, 2502, 2585, 2668, 3002, 3061,
    3156, 3321, 3336, 3487, 3717, 3786, 3878, 3923
  ]

def witness12 : List (Point 12) :=
  witnessMasks12.map (ofMask 12)

theorem isAcute_witness12 : IsAcute witness12 :=
  (checkAcuteMatrix_sound (n := 12) (xs := witnessMasks12) (by decide)).2

theorem hasAcuteSet_12_32 : HasAcuteSet 12 32 :=
  ⟨witness12, isAcute_witness12, rfl⟩

def witnessMasks13 : List Nat :=
  [
    339, 414, 573, 870, 1102, 1445, 1704, 1749, 2055, 2170, 2785, 2824,
    3216, 3529, 3889, 4011, 4092, 4273, 4584, 4681, 4742, 5378, 5503, 5746,
    6041, 6367, 6454, 7085, 7120, 7209, 7396, 7708, 8005
  ]

def witness13 : List (Point 13) :=
  witnessMasks13.map (ofMask 13)

theorem isAcute_witness13 : IsAcute witness13 :=
  (checkAcuteMatrix_sound (n := 13) (xs := witnessMasks13) (by decide)).2

theorem hasAcuteSet_13_33 : HasAcuteSet 13 33 :=
  ⟨witness13, isAcute_witness13, rfl⟩

def witnessMasks14 : List Nat :=
  [
    234, 339, 485, 624, 1063, 1725, 1796, 1970, 2092, 2265, 2495, 2918,
    3377, 3707, 3726, 4072, 4381, 4670, 4744, 4999, 5225, 5343, 5584, 5962,
    6155, 6866, 6977, 7092, 7301, 7446, 7651, 7772, 8193, 8462, 8632, 8859,
    9420, 9814, 10073, 10223, 10290, 10439, 10580, 11149, 11738, 11877, 11920, 12035,
    12790, 12899, 13013, 13164, 13364, 13442, 13627, 14241, 14560, 14905, 15199, 15274,
    15470, 15624, 15869, 16055
  ]

def witness14 : List (Point 14) :=
  witnessMasks14.map (ofMask 14)

theorem isAcute_witness14 : IsAcute witness14 :=
  (checkAcuteMatrix_sound (n := 14) (xs := witnessMasks14) (by decide)).2

theorem hasAcuteSet_14_64 : HasAcuteSet 14 64 :=
  ⟨witness14, isAcute_witness14, rfl⟩

def witnessMasks15 : List Nat :=
  [
    0, 444, 691, 854, 1134, 1419, 1757, 1889, 2381, 2530, 2680, 2702,
    3155, 3237, 3903, 3984, 4127, 4329, 4906, 4997, 5464, 5623, 5684, 5826,
    6356, 6449, 6759, 7131, 7354, 7430, 7689, 8172, 8487, 8657, 8779, 8932,
    9273, 9366, 9996, 10234, 10495, 10522, 10773, 11177, 11464, 11636, 11810, 12231,
    12402, 12750, 12952, 13181, 13381, 13728, 13999, 14099, 14380, 14467, 15168, 15286,
    15723, 15773, 15966, 16113, 16501, 16602, 17177, 17391, 17714, 17860, 17927, 18088,
    18475, 18839, 19137, 19236, 19484, 19961, 20214, 20298, 20646, 20803, 21068, 21488,
    21649, 21805, 22139, 22430, 22910, 22920, 23058, 23229, 23648, 23759, 24405, 24483,
    24717, 24936, 25150, 25474, 25827, 25951, 26192, 26549, 26694, 26800, 27507, 27612,
    27905, 28078, 28269, 28315, 28948, 29115, 29217, 29399, 29706, 29948, 30566, 30665,
    30809, 31205, 31466, 31503, 31799, 32210, 32388, 32568
  ]

def witness15 : List (Point 15) :=
  witnessMasks15.map (ofMask 15)

theorem isAcute_witness15 : IsAcute witness15 :=
  (checkAcuteMatrix_sound (n := 15) (xs := witnessMasks15) (by decide)).2

theorem hasAcuteSet_15_128 : HasAcuteSet 15 128 :=
  ⟨witness15, isAcute_witness15, rfl⟩

end BaselineWitnesses

section DerivedLiftedBounds

theorem hasAcuteSet_16_128 : HasAcuteSet 16 128 :=
  hasAcuteSet_mono hasAcuteSet_15_128

theorem hasAcuteSet_17_129 : HasAcuteSet 17 129 :=
  hasAcuteSet_bevan_add_two (by omega) hasAcuteSet_15_128

theorem hasAcuteSet_18_129 : HasAcuteSet 18 129 :=
  hasAcuteSet_mono hasAcuteSet_17_129

theorem hasAcuteSet_19_130 : HasAcuteSet 19 130 :=
  hasAcuteSet_bevan_add_two (by omega) hasAcuteSet_17_129

theorem hasAcuteSet_20_130 : HasAcuteSet 20 130 :=
  hasAcuteSet_mono hasAcuteSet_19_130

theorem hasAcuteSet_21_131 : HasAcuteSet 21 131 :=
  hasAcuteSet_bevan_add_two (by omega) hasAcuteSet_19_130

theorem hasAcuteSet_22_131 : HasAcuteSet 22 131 :=
  hasAcuteSet_mono hasAcuteSet_21_131

theorem hasAcuteSet_23_132 : HasAcuteSet 23 132 :=
  hasAcuteSet_bevan_add_two (by omega) hasAcuteSet_21_131

theorem hasAcuteSet_27_256 : HasAcuteSet 27 256 :=
  hasAcuteSet_bevan_sq hasAcuteSet_9_16

theorem hasAcuteSet_30_289 : HasAcuteSet 30 289 :=
  hasAcuteSet_bevan_sq hasAcuteSet_10_17

theorem hasAcuteSet_33_512 : HasAcuteSet 33 512 :=
  hasAcuteSet_bevan_mul (by omega) hasAcuteSet_9_16 hasAcuteSet_12_32

theorem hasAcuteSet_36_1024 : HasAcuteSet 36 1024 :=
  hasAcuteSet_bevan_sq hasAcuteSet_12_32

theorem hasAcuteSet_39_2048 : HasAcuteSet 39 2048 := by
  have h := hasAcuteSet_harangi_s2 (N := 128) (by omega) (by omega) (by omega) (by omega)
    hasAcuteSet_15_128 hasAcuteSet_15_128 hasAcuteSet_9_16
  simpa using h

theorem hasAcuteSet_41_3072 : HasAcuteSet 41 3072 := by
  have h := hasAcuteSet_harangi_s2 (N := 128) (by omega) (by omega) (by omega) (by omega)
    hasAcuteSet_15_128 hasAcuteSet_15_128 hasAcuteSet_11_24
  simpa using h

theorem hasAcuteSet_42_4096 : HasAcuteSet 42 4096 :=
  hasAcuteSet_bevan_sq hasAcuteSet_14_64

theorem hasAcuteSet_43_4224 : HasAcuteSet 43 4224 := by
  have h := hasAcuteSet_harangi_s2 (N := 128) (by omega) (by omega) (by omega) (by omega)
    hasAcuteSet_15_128 hasAcuteSet_15_128 hasAcuteSet_13_33
  simpa using h

theorem hasAcuteSet_44_8192 : HasAcuteSet 44 8192 := by
  have h := hasAcuteSet_harangi_s2 (N := 128) (by omega) (by omega) (by omega) (by omega)
    hasAcuteSet_15_128 hasAcuteSet_15_128 hasAcuteSet_14_64
  simpa using h

theorem hasAcuteSet_45_16384 : HasAcuteSet 45 16384 :=
  hasAcuteSet_bevan_sq hasAcuteSet_15_128

theorem hasAcuteSet_47_16385 : HasAcuteSet 47 16385 :=
  hasAcuteSet_bevan_add_two (by omega) hasAcuteSet_45_16384

theorem hasAcuteSet_49_16386 : HasAcuteSet 49 16386 :=
  hasAcuteSet_bevan_add_two (by omega) hasAcuteSet_47_16385

theorem hasAcuteSet_90_2097152 : HasAcuteSet 90 2097152 := by
  have h := hasAcuteSet_bevan_triple (Nat.le_refl 128) (Nat.le_refl 128)
    hasAcuteSet_15_128 hasAcuteSet_15_128 hasAcuteSet_15_128
  simpa using h

end DerivedLiftedBounds

end CubicAcuteSets

end
