module

public import CwNonexistCertify.Orbits

@[expose] public section

namespace CwNonexistCertify

def parts775_17 : List (Nat × Nat) := [
  (0, 1), (1, 60), (2, 60), (3, 60), (5, 60), (6, 60),
  (9, 60), (10, 60), (11, 60), (18, 60), (19, 60), (22, 60),
  (25, 30), (31, 20), (33, 60), (155, 4)
]

theorem rejected775_17 : orbitRejected (n := 775) 17 0 17 parts775_17 := by decide +kernel

def parts777_17 : List (Nat × Nat) := [
  (0, 1), (1, 36), (2, 36), (3, 36), (4, 36), (6, 36),
  (7, 36), (8, 36), (9, 36), (11, 36), (12, 36), (16, 36),
  (19, 36), (21, 36), (22, 36), (23, 36), (24, 36), (27, 36),
  (37, 6), (38, 36), (43, 36), (74, 6), (76, 36), (77, 36),
  (111, 6), (259, 2)
]

theorem rejected777_17 : orbitRejected (n := 777) 17 0 17 parts777_17 := by decide +kernel

def parts778_17 : List (Nat × Nat) := [
  (0, 1), (1, 97), (2, 97), (3, 97), (4, 97), (6, 97),
  (8, 97), (9, 97), (23, 97), (389, 1)
]

theorem rejected778_17 : orbitRejected (n := 778) 17 0 17 parts778_17 := by decide +kernel

def parts779_17 : List (Nat × Nat) := [
  (0, 1), (1, 360), (2, 360), (19, 40), (41, 9), (82, 9)
]

theorem rejected779_17 : orbitRejected (n := 779) 17 0 17 parts779_17 := by decide +kernel

def parts785_17 : List (Nat × Nat) := [
  (0, 1), (1, 156), (2, 156), (3, 156), (5, 39), (6, 156),
  (10, 39), (15, 39), (30, 39), (157, 4)
]

theorem rejected785_17 : orbitRejected (n := 785) 17 0 17 parts785_17 := by decide +kernel

def parts789_17 : List (Nat × Nat) := [
  (0, 1), (1, 262), (3, 131), (5, 262), (15, 131), (263, 2)
]

theorem rejected789_17 : orbitRejected (n := 789) 17 0 17 parts789_17 := by decide +kernel

end CwNonexistCertify
