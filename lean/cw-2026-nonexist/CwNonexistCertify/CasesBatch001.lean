module

public import CwNonexistCertify.Orbits

@[expose] public section

namespace CwNonexistCertify

def parts677_13 : List (Nat × Nat) := [
  (0, 1), (1, 169), (2, 169), (3, 169), (4, 169)
]

theorem rejected677_13 : orbitRejected (n := 677) 13 0 13 parts677_13 := by decide +kernel

def parts688_13 : List (Nat × Nat) := [
  (0, 1), (1, 84), (2, 42), (3, 84), (4, 21), (5, 84),
  (6, 42), (8, 21), (10, 42), (11, 84), (12, 21), (16, 21),
  (20, 21), (22, 42), (24, 21), (32, 21), (43, 4), (44, 21),
  (86, 2), (129, 4), (172, 1), (258, 2), (344, 1), (516, 1)
]

theorem rejected688_13 : orbitRejected (n := 688) 13 0 13 parts688_13 := by decide +kernel

def parts694_13 : List (Nat × Nat) := [
  (0, 1), (1, 173), (2, 173), (4, 173), (5, 173), (347, 1)
]

theorem rejected694_13 : orbitRejected (n := 694) 13 0 13 parts694_13 := by decide +kernel

def parts695_13 : List (Nat × Nat) := [
  (0, 1), (1, 276), (2, 276), (5, 69), (10, 69), (139, 4)
]

theorem rejected695_13 : orbitRejected (n := 695) 13 0 13 parts695_13 := by decide +kernel

def parts697_13 : List (Nat × Nat) := [
  (0, 1), (1, 40), (2, 40), (3, 40), (4, 40), (6, 40),
  (7, 40), (8, 40), (9, 40), (12, 40), (16, 40), (17, 40),
  (21, 40), (23, 40), (32, 40), (37, 40), (41, 4), (46, 40),
  (61, 40), (82, 4), (123, 4), (246, 4)
]

theorem rejected697_13 : orbitRejected (n := 697) 13 0 13 parts697_13 := by decide +kernel

def parts701_13 : List (Nat × Nat) := [
  (0, 1), (1, 25), (2, 25), (3, 25), (4, 25), (5, 25),
  (6, 25), (7, 25), (8, 25), (9, 25), (10, 25), (12, 25),
  (14, 25), (16, 25), (18, 25), (19, 25), (21, 25), (23, 25),
  (24, 25), (27, 25), (28, 25), (36, 25), (38, 25), (42, 25),
  (46, 25), (61, 25), (72, 25), (81, 25), (84, 25)
]

theorem rejected701_13 : orbitRejected (n := 701) 13 0 13 parts701_13 := by decide +kernel

end CwNonexistCertify
