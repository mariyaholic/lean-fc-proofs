module

public import KissingCodesCertify.LeechAssembly
public import KissingCodesCertify.LeechPartitionD5
public import KissingCodesCertify.LeechPartitionE7

@[expose] public section

namespace KissingCodesCertify

/-- Counts appearing in the original Leech-lift table. These identities alone
    do not assert that the corresponding disjoint subcodes or placements exist. -/
theorem leech_table_counts :
    196560 + 1 * 496 = 197056 ∧
    196560 + 4 * 496 + 6 = 198550 ∧
    196560 + 7 * 496 + 12 = 200044 ∧
    196560 + 16 * 496 + 24 = 204520 ∧
    196560 + 26 * 496 + 40 = 209496 ∧
    196560 + 48 * 496 + 72 = 220440 ∧
    196560 + 84 * 496 + 126 = 238350 := by
  decide

/-- The auxiliary partition multiplicities used in dimensions 29 and 31. -/
theorem partition_multiplicities :
    12 * (3 - 1) + 2 * (2 - 1) = 26 ∧ 42 * (3 - 1) = 84 := by
  decide

end KissingCodesCertify
