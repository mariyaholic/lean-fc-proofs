module

public import CwNonexistCertify.Orbits

@[expose] public section

namespace CwNonexistCertify

def parts716_19 : List (Nat × Nat) := [
  (0, 1), (1, 178), (2, 89), (4, 89), (7, 178), (8, 89),
  (14, 89), (179, 2), (358, 1)
]

theorem rejected716_19 : orbitRejected (n := 716) 19 0 19 parts716_19 := by decide +kernel

def parts721_19 : List (Nat × Nat) := [
  (0, 1), (1, 102), (3, 102), (7, 51), (9, 102), (11, 102),
  (21, 51), (29, 102), (37, 102), (103, 6)
]

theorem rejected721_19 : orbitRejected (n := 721) 19 0 19 parts721_19 := by decide +kernel

def parts737_19 : List (Nat × Nat) := [
  (0, 1), (1, 330), (2, 330), (11, 33), (22, 33), (67, 10)
]

theorem rejected737_19 : orbitRejected (n := 737) 19 0 19 parts737_19 := by decide +kernel

def parts743_19 : List (Nat × Nat) := [
  (0, 1), (1, 371), (5, 371)
]

theorem rejected743_19 : orbitRejected (n := 743) 19 0 19 parts743_19 := by decide +kernel

def parts745_19 : List (Nat × Nat) := [
  (0, 1), (1, 74), (2, 74), (3, 74), (4, 74), (5, 37),
  (7, 74), (10, 37), (11, 74), (14, 74), (15, 37), (17, 74),
  (20, 37), (149, 2), (298, 2)
]

theorem rejected745_19 : orbitRejected (n := 745) 19 0 19 parts745_19 := by decide +kernel

def parts749_19 : List (Nat × Nat) := [
  (0, 1), (1, 318), (2, 318), (7, 53), (14, 53), (107, 6)
]

theorem rejected749_19 : orbitRejected (n := 749) 19 0 19 parts749_19 := by decide +kernel

end CwNonexistCertify
