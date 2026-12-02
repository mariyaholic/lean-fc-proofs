module

public import CwNonexistCertify.Orbits

@[expose] public section

namespace CwNonexistCertify

def parts826_17 : List (Nat × Nat) := [
  (0, 1), (1, 174), (2, 174), (4, 174), (7, 29), (11, 174),
  (14, 29), (28, 29), (59, 6), (77, 29), (118, 6), (413, 1)
]

theorem rejected826_17 : orbitRejected (n := 826) 17 0 17 parts826_17 := by decide +kernel

def parts829_17 : List (Nat × Nat) := [
  (0, 1), (1, 207), (2, 207), (4, 207), (8, 207)
]

theorem rejected829_17 : orbitRejected (n := 829) 17 0 17 parts829_17 := by decide +kernel

def parts830_17 : List (Nat × Nat) := [
  (0, 1), (1, 164), (2, 164), (4, 164), (5, 41), (10, 41),
  (13, 164), (20, 41), (25, 41), (83, 4), (166, 4), (415, 1)
]

theorem rejected830_17 : orbitRejected (n := 830) 17 0 17 parts830_17 := by decide +kernel

def parts836_17 : List (Nat × Nat) := [
  (0, 1), (1, 90), (2, 90), (3, 90), (4, 90), (6, 90),
  (7, 90), (8, 90), (11, 9), (13, 90), (19, 10), (22, 9),
  (33, 9), (38, 10), (44, 9), (57, 10), (66, 9), (76, 10),
  (77, 9), (88, 9), (143, 9), (209, 1), (418, 1), (627, 1)
]

theorem rejected836_17 : orbitRejected (n := 836) 17 0 17 parts836_17 := by decide +kernel

def parts846_17 : List (Nat × Nat) := [
  (0, 1), (1, 46), (2, 46), (3, 46), (4, 46), (5, 46),
  (6, 46), (7, 46), (8, 46), (9, 23), (10, 46), (11, 46),
  (15, 46), (18, 23), (19, 46), (20, 46), (22, 46), (30, 46),
  (45, 23), (47, 2), (49, 46), (90, 23), (94, 2), (141, 2),
  (188, 2), (235, 2), (282, 2), (329, 2), (376, 2), (423, 1)
]

theorem rejected846_17 : orbitRejected (n := 846) 17 0 17 parts846_17 := by decide +kernel

def parts851_17 : List (Nat × Nat) := [
  (0, 1), (1, 396), (2, 396), (23, 36), (37, 22)
]

theorem rejected851_17 : orbitRejected (n := 851) 17 0 17 parts851_17 := by decide +kernel

end CwNonexistCertify
