module

public import CwNonexistCertify.Orbits

@[expose] public section

namespace CwNonexistCertify

def parts716_17 : List (Nat × Nat) := [
  (0, 1), (1, 89), (2, 89), (3, 89), (4, 89), (7, 89),
  (8, 89), (14, 89), (21, 89), (179, 1), (358, 1), (537, 1)
]

theorem rejected716_17 : orbitRejected (n := 716) 17 0 17 parts716_17 := by decide +kernel

def parts717_17 : List (Nat × Nat) := [
  (0, 1), (1, 238), (3, 119), (7, 238), (21, 119), (239, 2)
]

theorem rejected717_17 : orbitRejected (n := 717) 17 0 17 parts717_17 := by decide +kernel

def parts718_17 : List (Nat × Nat) := [
  (0, 1), (1, 179), (2, 179), (7, 179), (14, 179), (359, 1)
]

theorem rejected718_17 : orbitRejected (n := 718) 17 0 17 parts718_17 := by decide +kernel

def parts721_17 : List (Nat × Nat) := [
  (0, 1), (1, 102), (3, 102), (7, 51), (9, 102), (11, 102),
  (21, 51), (29, 102), (37, 102), (103, 6)
]

theorem rejected721_17 : orbitRejected (n := 721) 17 0 17 parts721_17 := by decide +kernel

def parts727_17 : List (Nat × Nat) := [
  (0, 1), (1, 363), (3, 363)
]

theorem rejected727_17 : orbitRejected (n := 727) 17 0 17 parts727_17 := by decide +kernel

def parts737_17 : List (Nat × Nat) := [
  (0, 1), (1, 330), (2, 330), (11, 33), (22, 33), (67, 10)
]

theorem rejected737_17 : orbitRejected (n := 737) 17 0 17 parts737_17 := by decide +kernel

end CwNonexistCertify
