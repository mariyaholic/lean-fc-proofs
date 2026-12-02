module

public import CwNonexistCertify.Orbits

@[expose] public section

namespace CwNonexistCertify

def parts739_17 : List (Nat × Nat) := [
  (0, 1), (1, 369), (2, 369)
]

theorem rejected739_17 : orbitRejected (n := 739) 17 0 17 parts739_17 := by decide +kernel

def parts745_17 : List (Nat × Nat) := [
  (0, 1), (1, 148), (2, 148), (3, 148), (4, 148), (5, 37),
  (10, 37), (15, 37), (20, 37), (149, 4)
]

theorem rejected745_17 : orbitRejected (n := 745) 17 0 17 parts745_17 := by decide +kernel

def parts747_17 : List (Nat × Nat) := [
  (0, 1), (1, 82), (2, 82), (3, 82), (4, 82), (5, 82),
  (6, 82), (7, 82), (8, 82), (9, 41), (18, 41), (83, 2),
  (166, 2), (249, 2), (332, 2)
]

theorem rejected747_17 : orbitRejected (n := 747) 17 0 17 parts747_17 := by decide +kernel

def parts752_17 : List (Nat × Nat) := [
  (0, 1), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23),
  (6, 23), (7, 23), (8, 23), (9, 23), (10, 23), (11, 23),
  (12, 23), (13, 23), (14, 23), (15, 23), (16, 23), (19, 23),
  (20, 23), (21, 23), (22, 23), (23, 23), (27, 23), (30, 23),
  (33, 23), (40, 23), (41, 23), (42, 23), (44, 23), (47, 1),
  (61, 23), (63, 23), (66, 23), (80, 23), (94, 1), (141, 1),
  (188, 1), (235, 1), (282, 1), (329, 1), (376, 1), (423, 1),
  (470, 1), (517, 1), (564, 1), (611, 1), (658, 1), (705, 1)
]

theorem rejected752_17 : orbitRejected (n := 752) 17 0 17 parts752_17 := by decide +kernel

def parts753_17 : List (Nat × Nat) := [
  (0, 1), (1, 250), (2, 250), (3, 125), (6, 125), (251, 2)
]

theorem rejected753_17 : orbitRejected (n := 753) 17 0 17 parts753_17 := by decide +kernel

def parts755_17 : List (Nat × Nat) := [
  (0, 1), (1, 300), (3, 300), (5, 75), (15, 75), (151, 4)
]

theorem rejected755_17 : orbitRejected (n := 755) 17 0 17 parts755_17 := by decide +kernel

end CwNonexistCertify
