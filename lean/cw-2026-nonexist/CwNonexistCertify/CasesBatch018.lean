module

public import CwNonexistCertify.Orbits

@[expose] public section

namespace CwNonexistCertify

def parts751_19 : List (Nat × Nat) := [
  (0, 1), (1, 375), (3, 375)
]

theorem rejected751_19 : orbitRejected (n := 751) 19 0 19 parts751_19 := by decide +kernel

def parts758_19 : List (Nat × Nat) := [
  (0, 1), (1, 189), (2, 189), (3, 189), (4, 189), (379, 1)
]

theorem rejected758_19 : orbitRejected (n := 758) 19 0 19 parts758_19 := by decide +kernel

def parts766_19 : List (Nat × Nat) := [
  (0, 1), (1, 191), (2, 191), (5, 191), (10, 191), (383, 1)
]

theorem rejected766_19 : orbitRejected (n := 766) 19 0 19 parts766_19 := by decide +kernel

def parts767_19 : List (Nat × Nat) := [
  (0, 1), (1, 348), (2, 348), (13, 29), (26, 29), (59, 12)
]

theorem rejected767_19 : orbitRejected (n := 767) 19 0 19 parts767_19 := by decide +kernel

def parts831_19 : List (Nat × Nat) := [
  (0, 1), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23),
  (6, 23), (7, 23), (8, 23), (9, 23), (10, 23), (11, 23),
  (12, 23), (15, 23), (18, 23), (21, 23), (23, 23), (24, 23),
  (25, 23), (27, 23), (29, 23), (31, 23), (33, 23), (35, 23),
  (36, 23), (37, 23), (41, 23), (43, 23), (49, 23), (50, 23),
  (58, 23), (72, 23), (82, 23), (86, 23), (116, 23), (131, 23),
  (172, 23), (277, 1), (554, 1)
]

theorem rejected831_19 : orbitRejected (n := 831) 19 0 19 parts831_19 := by decide +kernel

def parts844_19 : List (Nat × Nat) := [
  (0, 1), (1, 30), (2, 15), (3, 30), (4, 15), (5, 30),
  (6, 15), (7, 30), (8, 15), (9, 30), (10, 15), (11, 30),
  (13, 30), (14, 15), (15, 30), (16, 15), (17, 30), (18, 15),
  (20, 15), (22, 15), (25, 30), (26, 15), (28, 15), (29, 30),
  (30, 15), (32, 15), (33, 30), (34, 15), (35, 30), (40, 15),
  (43, 30), (44, 15), (50, 15), (52, 15), (58, 15), (66, 15),
  (70, 15), (86, 15), (88, 15), (100, 15), (104, 15), (116, 15),
  (172, 15), (211, 2), (422, 1)
]

theorem rejected844_19 : orbitRejected (n := 844) 19 0 19 parts844_19 := by decide +kernel

end CwNonexistCertify
