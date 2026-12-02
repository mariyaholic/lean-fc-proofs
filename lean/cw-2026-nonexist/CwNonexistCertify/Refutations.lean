module

public import CwNonexistCertify.Orbits

@[expose] public section

namespace CwNonexistCertify

/-- These checked partitions admit the indicated signed counts, so the
    orbit-count test alone cannot rule them out. -/
def orderSevenParts : List (Nat × Nat) := [(0,1), (1,3), (3,3)]
def orderThirteenParts : List (Nat × Nat) := [(0,1), (1,3), (2,3), (4,3), (7,3)]
def orderTwentyOneParts : List (Nat × Nat) :=
  [(0,1), (1,6), (3,3), (5,6), (7,2), (9,3)]
def orderThirtyOneParts : List (Nat × Nat) :=
  [(0,1), (1,3), (2,3), (3,3), (4,3), (6,3), (8,3), (11,3), (12,3), (16,3), (17,3)]

theorem order_seven_not_rejected :
    orbitPartition (n := 7) 2 0 orderSevenParts ∧
      (signedTable 8 (orbitSizes orderSevenParts)).testBit (3*8+1) = true := by
  constructor <;> decide +kernel

theorem order_thirteen_not_rejected :
    orbitPartition (n := 13) 3 0 orderThirteenParts ∧
      (signedTable 14 (orbitSizes orderThirteenParts)).testBit (6*14+3) = true := by
  constructor <;> decide +kernel

theorem order_twenty_one_not_rejected :
    orbitPartition (n := 21) 2 0 orderTwentyOneParts ∧
      (signedTable 22 (orbitSizes orderTwentyOneParts)).testBit (10*22+6) = true := by
  constructor <;> decide +kernel

theorem order_thirty_one_not_rejected :
    orbitPartition (n := 31) 5 0 orderThirtyOneParts ∧
      (signedTable 32 (orbitSizes orderThirtyOneParts)).testBit (15*32+10) = true := by
  constructor <;> decide +kernel

/-- A purported partition with overlapping walks does not pass the coverage check. -/
theorem repeated_walk_rejected :
    ¬ orbitPartition (n := 7) 2 0 [(0,1), (1,3), (1,3)] := by decide +kernel

/-- Multiplication by 2 modulo 6 identifies distinct residues. -/
theorem noncoprime_multiplier_not_injective :
    ((2 : Fin 6) * 0 = 2 * 3) ∧ ((0 : Fin 6) ≠ 3) := by decide +kernel

/-- These noncoprime overlapping walks do not constitute a partition, even
    though their lengths sum to the order. -/
theorem noncoprime_walks_rejected :
    ¬ orbitPartition (n := 6) 2 0 [(0,1), (1,3), (3,2)] := by decide +kernel

end CwNonexistCertify
