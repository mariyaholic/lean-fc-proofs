module

public import CwNonexistCertify.Orbits

@[expose] public section

namespace CwNonexistCertify

def parts757_17 : List (Nat × Nat) := [
  (0, 1), (1, 189), (2, 189), (4, 189), (5, 189)
]

theorem rejected757_17 : orbitRejected (n := 757) 17 0 17 parts757_17 := by decide +kernel

def parts762_17 : List (Nat × Nat) := [
  (0, 1), (1, 126), (2, 126), (3, 63), (5, 126), (6, 63),
  (9, 63), (10, 126), (18, 63), (127, 2), (254, 2), (381, 1)
]

theorem rejected762_17 : orbitRejected (n := 762) 17 0 17 parts762_17 := by decide +kernel

def parts764_17 : List (Nat × Nat) := [
  (0, 1), (1, 95), (2, 95), (3, 95), (4, 95), (7, 95),
  (14, 95), (21, 95), (28, 95), (191, 1), (382, 1), (573, 1)
]

theorem rejected764_17 : orbitRejected (n := 764) 17 0 17 parts764_17 := by decide +kernel

def parts766_17 : List (Nat × Nat) := [
  (0, 1), (1, 191), (2, 191), (5, 191), (10, 191), (383, 1)
]

theorem rejected766_17 : orbitRejected (n := 766) 17 0 17 parts766_17 := by decide +kernel

def parts767_17 : List (Nat × Nat) := [
  (0, 1), (1, 174), (2, 174), (5, 174), (10, 174), (13, 29),
  (26, 29), (59, 6), (118, 6)
]

theorem rejected767_17 : orbitRejected (n := 767) 17 0 17 parts767_17 := by decide +kernel

def parts773_17 : List (Nat × Nat) := [
  (0, 1), (1, 193), (2, 193), (4, 193), (5, 193)
]

theorem rejected773_17 : orbitRejected (n := 773) 17 0 17 parts773_17 := by decide +kernel

end CwNonexistCertify
