module

public import CwNonexistCertify.Orbits

@[expose] public section

namespace CwNonexistCertify

def parts663_19 : List (Nat × Nat) := [
  (0, 1), (1, 24), (2, 24), (3, 24), (5, 24), (7, 24),
  (9, 24), (10, 24), (11, 24), (13, 8), (14, 24), (15, 24),
  (17, 12), (22, 24), (23, 24), (25, 24), (26, 8), (27, 24),
  (31, 24), (33, 24), (34, 12), (39, 8), (47, 24), (49, 24),
  (50, 24), (51, 12), (55, 24), (65, 8), (69, 24), (75, 24),
  (91, 8), (101, 24), (117, 8), (165, 24), (221, 1), (442, 1)
]

theorem rejected663_19 : orbitRejected (n := 663) 19 0 19 parts663_19 := by decide +kernel

def parts667_19 : List (Nat × Nat) := [
  (0, 1), (1, 308), (2, 308), (23, 28), (29, 22)
]

theorem rejected667_19 : orbitRejected (n := 667) 19 0 19 parts667_19 := by decide +kernel

def parts668_19 : List (Nat × Nat) := [
  (0, 1), (1, 166), (2, 83), (4, 83), (5, 166), (10, 83),
  (20, 83), (167, 2), (334, 1)
]

theorem rejected668_19 : orbitRejected (n := 668) 19 0 19 parts668_19 := by decide +kernel

def parts669_19 : List (Nat × Nat) := [
  (0, 1), (1, 111), (2, 111), (3, 111), (5, 111), (9, 111),
  (10, 111), (223, 1), (446, 1)
]

theorem rejected669_19 : orbitRejected (n := 669) 19 0 19 parts669_19 := by decide +kernel

def parts670_19 : List (Nat × Nat) := [
  (0, 1), (1, 66), (2, 66), (3, 66), (4, 66), (5, 33),
  (10, 33), (11, 66), (15, 33), (17, 66), (20, 33), (22, 66),
  (34, 66), (67, 2), (134, 2), (201, 2), (268, 2), (335, 1)
]

theorem rejected670_19 : orbitRejected (n := 670) 19 0 19 parts670_19 := by decide +kernel

def parts681_19 : List (Nat × Nat) := [
  (0, 1), (1, 113), (2, 113), (3, 113), (6, 113), (11, 113),
  (13, 113), (227, 1), (454, 1)
]

theorem rejected681_19 : orbitRejected (n := 681) 19 0 19 parts681_19 := by decide +kernel

end CwNonexistCertify
