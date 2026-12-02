module

public import CwNonexistCertify.Orbits

@[expose] public section

namespace CwNonexistCertify

def parts721_13 : List (Nat × Nat) := [
  (0, 1), (1, 34), (2, 34), (3, 34), (4, 34), (5, 34),
  (6, 34), (7, 17), (9, 34), (11, 34), (14, 17), (15, 34),
  (18, 34), (21, 17), (22, 34), (28, 17), (29, 34), (33, 34),
  (35, 17), (37, 34), (42, 17), (44, 34), (66, 34), (71, 34),
  (74, 34), (103, 2), (206, 2), (309, 2)
]

theorem rejected721_13 : orbitRejected (n := 721) 13 0 13 parts721_13 := by decide +kernel

def parts724_13 : List (Nat × Nat) := [
  (0, 1), (1, 45), (2, 45), (3, 45), (4, 45), (7, 45),
  (8, 45), (11, 45), (14, 45), (16, 45), (17, 45), (22, 45),
  (23, 45), (28, 45), (33, 45), (46, 45), (53, 45), (181, 1),
  (362, 1), (543, 1)
]

theorem rejected724_13 : orbitRejected (n := 724) 13 0 13 parts724_13 := by decide +kernel

def parts725_13 : List (Nat × Nat) := [
  (0, 1), (1, 140), (2, 140), (4, 140), (5, 28), (8, 140),
  (10, 28), (20, 28), (25, 14), (29, 20), (40, 28), (50, 14),
  (145, 4)
]

theorem rejected725_13 : orbitRejected (n := 725) 13 0 13 parts725_13 := by decide +kernel

def parts727_13 : List (Nat × Nat) := [
  (0, 1), (1, 363), (3, 363)
]

theorem rejected727_13 : orbitRejected (n := 727) 13 0 13 parts727_13 := by decide +kernel

def parts731_13 : List (Nat × Nat) := [
  (0, 1), (1, 84), (2, 84), (3, 84), (6, 84), (7, 84),
  (9, 84), (14, 84), (17, 21), (18, 84), (34, 21), (43, 4),
  (86, 4), (129, 4), (258, 4)
]

theorem rejected731_13 : orbitRejected (n := 731) 13 0 13 parts731_13 := by decide +kernel

def parts734_13 : List (Nat × Nat) := [
  (0, 1), (1, 183), (2, 183), (3, 183), (6, 183), (367, 1)
]

theorem rejected734_13 : orbitRejected (n := 734) 13 0 13 parts734_13 := by decide +kernel

end CwNonexistCertify
