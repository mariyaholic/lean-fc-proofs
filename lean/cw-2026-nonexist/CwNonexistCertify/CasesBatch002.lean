module

public import CwNonexistCertify.Orbits

@[expose] public section

namespace CwNonexistCertify

def parts703_13 : List (Nat × Nat) := [
  (0, 1), (1, 36), (2, 36), (3, 36), (4, 36), (5, 36),
  (6, 36), (7, 36), (9, 36), (14, 36), (17, 36), (19, 36),
  (21, 36), (29, 36), (37, 18), (42, 36), (43, 36), (47, 36),
  (51, 36), (53, 36), (106, 36)
]

theorem rejected703_13 : orbitRejected (n := 703) 13 0 13 parts703_13 := by decide +kernel

def parts705_13 : List (Nat × Nat) := [
  (0, 1), (1, 92), (2, 92), (3, 92), (5, 46), (6, 92),
  (7, 92), (10, 46), (14, 92), (15, 46), (47, 4), (94, 4),
  (141, 4), (235, 1), (470, 1)
]

theorem rejected705_13 : orbitRejected (n := 705) 13 0 13 parts705_13 := by decide +kernel

def parts711_13 : List (Nat × Nat) := [
  (0, 1), (1, 39), (2, 39), (3, 39), (4, 39), (5, 39),
  (6, 39), (7, 39), (8, 39), (9, 39), (14, 39), (16, 39),
  (17, 39), (21, 39), (27, 39), (28, 39), (34, 39), (35, 39),
  (42, 39), (79, 3), (158, 3), (237, 1), (474, 1)
]

theorem rejected711_13 : orbitRejected (n := 711) 13 0 13 parts711_13 := by decide +kernel

def parts713_13 : List (Nat × Nat) := [
  (0, 1), (1, 330), (5, 330), (23, 30), (31, 11), (155, 11)
]

theorem rejected713_13 : orbitRejected (n := 713) 13 0 13 parts713_13 := by decide +kernel

def parts716_13 : List (Nat × Nat) := [
  (0, 1), (1, 89), (2, 89), (3, 89), (4, 89), (7, 89),
  (8, 89), (14, 89), (21, 89), (179, 1), (358, 1), (537, 1)
]

theorem rejected716_13 : orbitRejected (n := 716) 13 0 13 parts716_13 := by decide +kernel

def parts719_13 : List (Nat × Nat) := [
  (0, 1), (1, 359), (11, 359)
]

theorem rejected719_13 : orbitRejected (n := 719) 13 0 13 parts719_13 := by decide +kernel

end CwNonexistCertify
