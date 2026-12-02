module

public import CwNonexistCertify.Orbits

@[expose] public section

namespace CwNonexistCertify

def parts642_19 : List (Nat × Nat) := [
  (0, 1), (1, 53), (2, 53), (3, 53), (4, 53), (5, 53),
  (6, 53), (7, 53), (11, 53), (12, 53), (14, 53), (15, 53),
  (22, 53), (107, 1), (214, 1), (321, 1), (428, 1), (535, 1)
]

theorem rejected642_19 : orbitRejected (n := 642) 19 0 19 parts642_19 := by decide +kernel

def parts649_19 : List (Nat × Nat) := [
  (0, 1), (1, 290), (2, 290), (11, 29), (22, 29), (59, 10)
]

theorem rejected649_19 : orbitRejected (n := 649) 19 0 19 parts649_19 := by decide +kernel

def parts651_19 : List (Nat × Nat) := [
  (0, 1), (1, 30), (2, 30), (3, 30), (4, 30), (5, 30),
  (6, 30), (7, 15), (8, 30), (9, 30), (11, 30), (12, 30),
  (13, 30), (14, 15), (16, 30), (17, 30), (18, 30), (21, 15),
  (26, 30), (31, 6), (33, 30), (34, 30), (37, 30), (62, 6),
  (63, 15), (77, 15), (91, 15), (93, 6), (217, 1), (434, 1)
]

theorem rejected651_19 : orbitRejected (n := 651) 19 0 19 parts651_19 := by decide +kernel

def parts653_19 : List (Nat × Nat) := [
  (0, 1), (1, 163), (2, 163), (3, 163), (4, 163)
]

theorem rejected653_19 : orbitRejected (n := 653) 19 0 19 parts653_19 := by decide +kernel

def parts659_19 : List (Nat × Nat) := [
  (0, 1), (1, 329), (2, 329)
]

theorem rejected659_19 : orbitRejected (n := 659) 19 0 19 parts659_19 := by decide +kernel

def parts662_19 : List (Nat × Nat) := [
  (0, 1), (1, 165), (2, 165), (3, 165), (4, 165), (331, 1)
]

theorem rejected662_19 : orbitRejected (n := 662) 19 0 19 parts662_19 := by decide +kernel

end CwNonexistCertify
