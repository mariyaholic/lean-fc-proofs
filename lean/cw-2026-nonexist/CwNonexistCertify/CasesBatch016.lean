module

public import CwNonexistCertify.Orbits

@[expose] public section

namespace CwNonexistCertify

def parts707_19 : List (Nat × Nat) := [
  (0, 1), (1, 150), (2, 150), (4, 150), (7, 25), (8, 150),
  (14, 25), (28, 25), (56, 25), (101, 6)
]

theorem rejected707_19 : orbitRejected (n := 707) 19 0 19 parts707_19 := by decide +kernel

def parts708_19 : List (Nat × Nat) := [
  (0, 1), (1, 58), (2, 29), (3, 58), (4, 29), (5, 58),
  (6, 29), (8, 29), (10, 29), (11, 58), (12, 29), (13, 58),
  (20, 29), (22, 29), (24, 29), (26, 29), (33, 58), (40, 29),
  (59, 2), (66, 29), (118, 1), (177, 2), (236, 1), (295, 2),
  (354, 1), (472, 1), (590, 1)
]

theorem rejected708_19 : orbitRejected (n := 708) 19 0 19 parts708_19 := by decide +kernel

def parts709_19 : List (Nat × Nat) := [
  (0, 1), (1, 177), (2, 177), (4, 177), (8, 177)
]

theorem rejected709_19 : orbitRejected (n := 709) 19 0 19 parts709_19 := by decide +kernel

def parts710_19 : List (Nat × Nat) := [
  (0, 1), (1, 70), (2, 70), (3, 70), (4, 70), (5, 35),
  (7, 70), (10, 35), (11, 70), (14, 70), (22, 70), (35, 35),
  (70, 35), (71, 2), (142, 2), (213, 2), (284, 2), (355, 1)
]

theorem rejected710_19 : orbitRejected (n := 710) 19 0 19 parts710_19 := by decide +kernel

def parts711_19 : List (Nat × Nat) := [
  (0, 1), (1, 39), (2, 39), (3, 39), (4, 39), (5, 39),
  (6, 39), (7, 39), (8, 39), (9, 39), (14, 39), (16, 39),
  (17, 39), (21, 39), (27, 39), (28, 39), (29, 39), (42, 39),
  (58, 39), (79, 1), (158, 1), (237, 1), (316, 1), (395, 1),
  (474, 1), (553, 1), (632, 1)
]

theorem rejected711_19 : orbitRejected (n := 711) 19 0 19 parts711_19 := by decide +kernel

def parts713_19 : List (Nat × Nat) := [
  (0, 1), (1, 330), (3, 330), (23, 15), (31, 22), (69, 15)
]

theorem rejected713_19 : orbitRejected (n := 713) 19 0 19 parts713_19 := by decide +kernel

end CwNonexistCertify
