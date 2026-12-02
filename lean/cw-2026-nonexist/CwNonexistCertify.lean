module

public import CwNonexistCertify.Algebra
public import CwNonexistCertify.Basic
public import CwNonexistCertify.Binomial
public import CwNonexistCertify.BitmaskDP
public import CwNonexistCertify.Cases2026
public import CwNonexistCertify.CasesBatch000
public import CwNonexistCertify.CasesBatch001
public import CwNonexistCertify.CasesBatch002
public import CwNonexistCertify.CasesBatch003
public import CwNonexistCertify.CasesBatch004
public import CwNonexistCertify.CasesBatch005
public import CwNonexistCertify.CasesBatch006
public import CwNonexistCertify.CasesBatch007
public import CwNonexistCertify.CasesBatch008
public import CwNonexistCertify.CasesBatch009
public import CwNonexistCertify.CasesBatch010
public import CwNonexistCertify.CasesBatch011
public import CwNonexistCertify.CasesBatch012
public import CwNonexistCertify.CasesBatch013
public import CwNonexistCertify.CasesBatch014
public import CwNonexistCertify.CasesBatch015
public import CwNonexistCertify.CasesBatch016
public import CwNonexistCertify.CasesBatch017
public import CwNonexistCertify.CasesBatch018
public import CwNonexistCertify.CasesBatch019
public import CwNonexistCertify.Contraction
public import CwNonexistCertify.Frobenius
public import CwNonexistCertify.GroupRing
public import CwNonexistCertify.Multiplier
public import CwNonexistCertify.Normalization
public import CwNonexistCertify.Orbits
public import CwNonexistCertify.PrimePower
public import CwNonexistCertify.Refutations
public import CwNonexistCertify.Substitution

@[expose] public section

namespace CwNonexistCertify
attribute [local instance] Lean.Grind.Semiring.natCast

/-- Multiplication by the prime fixes a translate of every row of weight p^(2r). -/
theorem prime_power_multiplier_fixed_translate {n p r : Nat} [NeZero n] {a : Fin n → Int}
    (prime : IsPrime p) (coprime : Nat.Coprime p n) (h : IsCW n (p^(2*r)) a) :
    ∃ w : Fin n, ∀ i, a ((p : Fin n)*i+w) = a (i+w) := by
  obtain ⟨u, hu⟩ := prime_power_multiplier prime coprime h
  have weight : p^(2*r) = p^r * p^r := by rw [Nat.two_mul, Nat.pow_add]
  obtain ⟨w, _, fixed⟩ := normalize_affine_shift (weight ▸ h) (coprime.pow_left r) coprime u hu
  exact ⟨w, fixed⟩

/-- A rejected orbit partition rules out every row at the given prime-power weight. -/
theorem no_CW_of_prime_power_rejection {n s p e : Nat} [NeZero n]
    (prime : IsPrime p) (coprime : Nat.Coprime p n) (sizeCoprime : Nat.Coprime s n)
    (weight : s*s = p^e) {parts : List (Nat × Nat)}
    (rejected : orbitRejected (n := n) p 0 s parts) : ∀ a, ¬ IsCW n (s*s) a := by
  intro a h
  obtain ⟨u, hu⟩ := prime_power_multiplier prime coprime (weight ▸ h)
  obtain ⟨b, hb, inv⟩ := normalize_affine h sizeCoprime coprime u hu
  apply no_invariant_CW_of_orbitRejected parts rejected b hb
  intro i
  have index : ((p : Fin n)*i).val = (p*i.val+0)%n := by
    change (p % n * i.val) % n = (p * i.val + 0) % n
    rw [Nat.add_zero, Nat.mod_mul_mod]
  exact (congrArg b (Fin.ext index)).symm.trans (inv i)

theorem noCW_215_121 : ∀ a, ¬ IsCW 215 121 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected215_11

theorem noCW_870_121 : ∀ a, ¬ IsCW 870 121 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected870_11

theorem noCW_419_169 : ∀ a, ¬ IsCW 419 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected419_13

theorem noCW_516_169 : ∀ a, ¬ IsCW 516 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected516_13

theorem noCW_667_169 : ∀ a, ¬ IsCW 667 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected667_13

theorem noCW_674_169 : ∀ a, ¬ IsCW 674 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected674_13

theorem noCW_677_169 : ∀ a, ¬ IsCW 677 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected677_13

theorem noCW_688_169 : ∀ a, ¬ IsCW 688 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected688_13

theorem noCW_694_169 : ∀ a, ¬ IsCW 694 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected694_13

theorem noCW_695_169 : ∀ a, ¬ IsCW 695 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected695_13

theorem noCW_697_169 : ∀ a, ¬ IsCW 697 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected697_13

theorem noCW_701_169 : ∀ a, ¬ IsCW 701 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected701_13

theorem noCW_703_169 : ∀ a, ¬ IsCW 703 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected703_13

theorem noCW_705_169 : ∀ a, ¬ IsCW 705 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected705_13

theorem noCW_711_169 : ∀ a, ¬ IsCW 711 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected711_13

theorem noCW_713_169 : ∀ a, ¬ IsCW 713 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected713_13

theorem noCW_716_169 : ∀ a, ¬ IsCW 716 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected716_13

theorem noCW_719_169 : ∀ a, ¬ IsCW 719 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected719_13

theorem noCW_721_169 : ∀ a, ¬ IsCW 721 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected721_13

theorem noCW_724_169 : ∀ a, ¬ IsCW 724 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected724_13

theorem noCW_725_169 : ∀ a, ¬ IsCW 725 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected725_13

theorem noCW_727_169 : ∀ a, ¬ IsCW 727 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected727_13

theorem noCW_731_169 : ∀ a, ¬ IsCW 731 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected731_13

theorem noCW_734_169 : ∀ a, ¬ IsCW 734 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected734_13

theorem noCW_838_169 : ∀ a, ¬ IsCW 838 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected838_13

theorem noCW_859_169 : ∀ a, ¬ IsCW 859 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected859_13

theorem noCW_861_169 : ∀ a, ¬ IsCW 861 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected861_13

theorem noCW_886_169 : ∀ a, ¬ IsCW 886 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected886_13

theorem noCW_948_169 : ∀ a, ¬ IsCW 948 169 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected948_13

theorem noCW_381_256 : ∀ a, ¬ IsCW 381 256 a :=
  no_CW_of_prime_power_rejection (e := 8) (by decide) (by decide) (by decide) rfl rejected381_16

theorem noCW_635_256 : ∀ a, ¬ IsCW 635 256 a :=
  no_CW_of_prime_power_rejection (e := 8) (by decide) (by decide) (by decide) rfl rejected635_16

theorem noCW_657_256 : ∀ a, ¬ IsCW 657 256 a :=
  no_CW_of_prime_power_rejection (e := 8) (by decide) (by decide) (by decide) rfl rejected657_16

theorem noCW_687_289 : ∀ a, ¬ IsCW 687 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected687_17

theorem noCW_703_289 : ∀ a, ¬ IsCW 703 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected703_17

theorem noCW_705_289 : ∀ a, ¬ IsCW 705 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected705_17

theorem noCW_708_289 : ∀ a, ¬ IsCW 708 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected708_17

theorem noCW_716_289 : ∀ a, ¬ IsCW 716 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected716_17

theorem noCW_717_289 : ∀ a, ¬ IsCW 717 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected717_17

theorem noCW_718_289 : ∀ a, ¬ IsCW 718 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected718_17

theorem noCW_721_289 : ∀ a, ¬ IsCW 721 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected721_17

theorem noCW_727_289 : ∀ a, ¬ IsCW 727 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected727_17

theorem noCW_737_289 : ∀ a, ¬ IsCW 737 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected737_17

theorem noCW_739_289 : ∀ a, ¬ IsCW 739 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected739_17

theorem noCW_745_289 : ∀ a, ¬ IsCW 745 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected745_17

theorem noCW_747_289 : ∀ a, ¬ IsCW 747 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected747_17

theorem noCW_752_289 : ∀ a, ¬ IsCW 752 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected752_17

theorem noCW_753_289 : ∀ a, ¬ IsCW 753 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected753_17

theorem noCW_755_289 : ∀ a, ¬ IsCW 755 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected755_17

theorem noCW_757_289 : ∀ a, ¬ IsCW 757 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected757_17

theorem noCW_762_289 : ∀ a, ¬ IsCW 762 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected762_17

theorem noCW_764_289 : ∀ a, ¬ IsCW 764 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected764_17

theorem noCW_766_289 : ∀ a, ¬ IsCW 766 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected766_17

theorem noCW_767_289 : ∀ a, ¬ IsCW 767 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected767_17

theorem noCW_773_289 : ∀ a, ¬ IsCW 773 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected773_17

theorem noCW_775_289 : ∀ a, ¬ IsCW 775 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected775_17

theorem noCW_777_289 : ∀ a, ¬ IsCW 777 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected777_17

theorem noCW_778_289 : ∀ a, ¬ IsCW 778 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected778_17

theorem noCW_779_289 : ∀ a, ¬ IsCW 779 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected779_17

theorem noCW_785_289 : ∀ a, ¬ IsCW 785 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected785_17

theorem noCW_789_289 : ∀ a, ¬ IsCW 789 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected789_17

theorem noCW_804_289 : ∀ a, ¬ IsCW 804 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected804_17

theorem noCW_813_289 : ∀ a, ¬ IsCW 813 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected813_17

theorem noCW_817_289 : ∀ a, ¬ IsCW 817 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected817_17

theorem noCW_818_289 : ∀ a, ¬ IsCW 818 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected818_17

theorem noCW_824_289 : ∀ a, ¬ IsCW 824 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected824_17

theorem noCW_825_289 : ∀ a, ¬ IsCW 825 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected825_17

theorem noCW_826_289 : ∀ a, ¬ IsCW 826 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected826_17

theorem noCW_829_289 : ∀ a, ¬ IsCW 829 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected829_17

theorem noCW_830_289 : ∀ a, ¬ IsCW 830 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected830_17

theorem noCW_836_289 : ∀ a, ¬ IsCW 836 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected836_17

theorem noCW_846_289 : ∀ a, ¬ IsCW 846 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected846_17

theorem noCW_851_289 : ∀ a, ¬ IsCW 851 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected851_17

theorem noCW_944_289 : ∀ a, ¬ IsCW 944 289 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected944_17

theorem noCW_546_361 : ∀ a, ¬ IsCW 546 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected546_19

theorem noCW_599_361 : ∀ a, ¬ IsCW 599 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected599_19

theorem noCW_621_361 : ∀ a, ¬ IsCW 621 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected621_19

theorem noCW_633_361 : ∀ a, ¬ IsCW 633 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected633_19

theorem noCW_639_361 : ∀ a, ¬ IsCW 639 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected639_19

theorem noCW_642_361 : ∀ a, ¬ IsCW 642 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected642_19

theorem noCW_649_361 : ∀ a, ¬ IsCW 649 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected649_19

theorem noCW_651_361 : ∀ a, ¬ IsCW 651 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected651_19

theorem noCW_653_361 : ∀ a, ¬ IsCW 653 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected653_19

theorem noCW_659_361 : ∀ a, ¬ IsCW 659 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected659_19

theorem noCW_662_361 : ∀ a, ¬ IsCW 662 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected662_19

theorem noCW_663_361 : ∀ a, ¬ IsCW 663 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected663_19

theorem noCW_667_361 : ∀ a, ¬ IsCW 667 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected667_19

theorem noCW_668_361 : ∀ a, ¬ IsCW 668 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected668_19

theorem noCW_669_361 : ∀ a, ¬ IsCW 669 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected669_19

theorem noCW_670_361 : ∀ a, ¬ IsCW 670 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected670_19

theorem noCW_681_361 : ∀ a, ¬ IsCW 681 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected681_19

theorem noCW_682_361 : ∀ a, ¬ IsCW 682 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected682_19

theorem noCW_683_361 : ∀ a, ¬ IsCW 683 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected683_19

theorem noCW_687_361 : ∀ a, ¬ IsCW 687 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected687_19

theorem noCW_698_361 : ∀ a, ¬ IsCW 698 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected698_19

theorem noCW_699_361 : ∀ a, ¬ IsCW 699 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected699_19

theorem noCW_701_361 : ∀ a, ¬ IsCW 701 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected701_19

theorem noCW_707_361 : ∀ a, ¬ IsCW 707 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected707_19

theorem noCW_708_361 : ∀ a, ¬ IsCW 708 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected708_19

theorem noCW_709_361 : ∀ a, ¬ IsCW 709 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected709_19

theorem noCW_710_361 : ∀ a, ¬ IsCW 710 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected710_19

theorem noCW_711_361 : ∀ a, ¬ IsCW 711 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected711_19

theorem noCW_713_361 : ∀ a, ¬ IsCW 713 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected713_19

theorem noCW_716_361 : ∀ a, ¬ IsCW 716 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected716_19

theorem noCW_721_361 : ∀ a, ¬ IsCW 721 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected721_19

theorem noCW_737_361 : ∀ a, ¬ IsCW 737 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected737_19

theorem noCW_743_361 : ∀ a, ¬ IsCW 743 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected743_19

theorem noCW_745_361 : ∀ a, ¬ IsCW 745 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected745_19

theorem noCW_749_361 : ∀ a, ¬ IsCW 749 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected749_19

theorem noCW_751_361 : ∀ a, ¬ IsCW 751 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected751_19

theorem noCW_758_361 : ∀ a, ¬ IsCW 758 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected758_19

theorem noCW_766_361 : ∀ a, ¬ IsCW 766 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected766_19

theorem noCW_767_361 : ∀ a, ¬ IsCW 767 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected767_19

theorem noCW_831_361 : ∀ a, ¬ IsCW 831 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected831_19

theorem noCW_844_361 : ∀ a, ¬ IsCW 844 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected844_19

theorem noCW_884_361 : ∀ a, ¬ IsCW 884 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected884_19

theorem noCW_909_361 : ∀ a, ¬ IsCW 909 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected909_19

theorem noCW_974_361 : ∀ a, ¬ IsCW 974 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected974_19

theorem noCW_999_361 : ∀ a, ¬ IsCW 999 361 a :=
  no_CW_of_prime_power_rejection (e := 2) (by decide) (by decide) (by decide) rfl rejected999_19

private def excluded (row : Nat × Nat × Nat) : Prop :=
  ∀ a, ¬ IsCW row.1 (row.2.1 * row.2.1) a

private theorem excluded000 : ∀ row ∈ cases000, excluded row := by
  simp only [cases000, List.forall_mem_cons]
  exact ⟨
    noCW_215_121, noCW_870_121, noCW_419_169, noCW_516_169,
    noCW_667_169, noCW_674_169, noCW_677_169, noCW_688_169,
    noCW_694_169, noCW_695_169, noCW_697_169, noCW_701_169,
    noCW_703_169, noCW_705_169, noCW_711_169, noCW_713_169,
    noCW_716_169, noCW_719_169, noCW_721_169, noCW_724_169,
    by simp⟩

private theorem excluded001 : ∀ row ∈ cases001, excluded row := by
  simp only [cases001, List.forall_mem_cons]
  exact ⟨
    noCW_725_169, noCW_727_169, noCW_731_169, noCW_734_169,
    noCW_838_169, noCW_859_169, noCW_861_169, noCW_886_169,
    noCW_948_169, noCW_381_256, noCW_635_256, noCW_657_256,
    noCW_687_289, noCW_703_289, noCW_705_289, noCW_708_289,
    noCW_716_289, noCW_717_289, noCW_718_289, noCW_721_289,
    by simp⟩

private theorem excluded002 : ∀ row ∈ cases002, excluded row := by
  simp only [cases002, List.forall_mem_cons]
  exact ⟨
    noCW_727_289, noCW_737_289, noCW_739_289, noCW_745_289,
    noCW_747_289, noCW_752_289, noCW_753_289, noCW_755_289,
    noCW_757_289, noCW_762_289, noCW_764_289, noCW_766_289,
    noCW_767_289, noCW_773_289, noCW_775_289, noCW_777_289,
    noCW_778_289, noCW_779_289, noCW_785_289, noCW_789_289,
    by simp⟩

private theorem excluded003 : ∀ row ∈ cases003, excluded row := by
  simp only [cases003, List.forall_mem_cons]
  exact ⟨
    noCW_804_289, noCW_813_289, noCW_817_289, noCW_818_289,
    noCW_824_289, noCW_825_289, noCW_826_289, noCW_829_289,
    noCW_830_289, noCW_836_289, noCW_846_289, noCW_851_289,
    noCW_944_289, noCW_546_361, noCW_599_361, noCW_621_361,
    noCW_633_361, noCW_639_361, noCW_642_361, noCW_649_361,
    by simp⟩

private theorem excluded004 : ∀ row ∈ cases004, excluded row := by
  simp only [cases004, List.forall_mem_cons]
  exact ⟨
    noCW_651_361, noCW_653_361, noCW_659_361, noCW_662_361,
    noCW_663_361, noCW_667_361, noCW_668_361, noCW_669_361,
    noCW_670_361, noCW_681_361, noCW_682_361, noCW_683_361,
    noCW_687_361, noCW_698_361, noCW_699_361, noCW_701_361,
    noCW_707_361, noCW_708_361, noCW_709_361, noCW_710_361,
    by simp⟩

private theorem excluded005 : ∀ row ∈ cases005, excluded row := by
  simp only [cases005, List.forall_mem_cons]
  exact ⟨
    noCW_711_361, noCW_713_361, noCW_716_361, noCW_721_361,
    noCW_737_361, noCW_743_361, noCW_745_361, noCW_749_361,
    noCW_751_361, noCW_758_361, noCW_766_361, noCW_767_361,
    noCW_831_361, noCW_844_361, noCW_884_361, noCW_909_361,
    noCW_974_361, noCW_999_361,
    by simp⟩

/-- Every listed August case excludes every circulant weighing matrix of its order and weight. -/
theorem all2026 {n s p : Nat} (member : (n, s, p) ∈ cases2026) :
    ∀ a, ¬ IsCW n (s*s) a := by
  have allRows : ∀ row ∈ cases2026, excluded row := by
    simp only [cases2026, List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨excluded000, excluded001⟩, excluded002⟩, excluded003⟩, excluded004⟩, excluded005⟩
  exact allRows _ member

theorem cases2026_count : cases2026.length = 118 := by decide

/-- Order, square root of the weight, and prime multiplier for every certified case. -/
def certified2026 : List (Nat × Nat × Nat) := (858, 19, 19) :: cases2026

theorem all_certified_2026 {n s p : Nat} (member : (n, s, p) ∈ certified2026) :
    ∀ a, ¬ IsCW n (s*s) a := by
  rcases List.mem_cons.mp member with eqn | aug
  · cases eqn
    exact noCW_858_361
  · exact all2026 aug

theorem certified2026_count : certified2026.length = 119 := by decide

theorem certified2026_distinct :
    (certified2026.map fun (n, s, _) => (n, s*s)).Nodup := by decide +kernel

end CwNonexistCertify
