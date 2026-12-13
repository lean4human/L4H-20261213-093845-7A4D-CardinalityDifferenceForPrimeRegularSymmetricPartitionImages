import Target
import PrimeRegular.PairInjection
import PrimeRegular.Counting

private theorem PrimeRegular.injOn_two (p n : ℕ) :
    Set.InjOn (elementarySymmetricParts 2) (partitions p n 2) := by
  intro a ha b hb eq
  have sum : a.sum = b.sum := ha.2.1.trans hb.2.1.symm
  have posA : ∀ x ∈ a, 0 < x := ha.1
  have posB : ∀ x ∈ b, 0 < x := hb.1
  clear ha hb
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      exact Quot.sound (positiveParts_perm_of_pairProducts_eq sum posA posB eq)

theorem wishpool_solution : wishpool_target_prop := by
  intro p n hp
  rw [PrimeRegular.regular_one, PrimeRegular.regular_two hp,
    (PrimeRegular.injOn_two p n).ncard_image]
  have cards := Set.ncard_sdiff_add_ncard_of_subset
    (PrimeRegular.partitions_subset p n) (PrimeRegular.partitions_finite p n 1)
  rw [PrimeRegular.partitions_diff] at cards
  by_cases divides : p ∣ n
  · simp [divides] at cards ⊢
    omega
  · simp [divides] at cards ⊢
    omega
