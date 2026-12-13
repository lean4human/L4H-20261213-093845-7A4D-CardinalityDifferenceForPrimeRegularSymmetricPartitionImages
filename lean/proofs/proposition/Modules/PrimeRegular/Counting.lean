import Target

namespace PrimeRegular

def partitions (p n k : ℕ) : Set (Multiset ℕ) :=
  {s | (∀ a ∈ s, 0 < a) ∧ s.sum = n ∧ (∀ a ∈ s, ¬ p ∣ a) ∧ k ≤ s.card}

theorem partitions_finite (p n k : ℕ) : (partitions p n k).Finite := by
  apply (Set.finite_range (fun q : n.Partition => q.parts)).subset
  intro s hs
  exact ⟨⟨s, fun {_} hi => hs.1 _ hi, hs.2.1⟩, rfl⟩

theorem elementary_one (s : Multiset ℕ) : elementarySymmetricParts 1 s = s := by
  unfold elementarySymmetricParts
  rw [Multiset.powersetCard_one, Multiset.map_map]
  simp

private theorem selected_pair {s : Multiset ℕ} {a : ℕ}
    (ha : a ∈ s) (hcard : 2 ≤ s.card) :
    ∃ b, a * b ∈ elementarySymmetricParts 2 s := by
  have leftOver : s.erase a ≠ 0 := by
    intro eq
    have length : (s.erase a).card + 1 = s.card := by
      rw [← Multiset.card_cons, Multiset.cons_erase ha]
    rw [eq, Multiset.card_zero] at length
    omega
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero leftOver
  refine ⟨b, Multiset.mem_map.mpr ⟨a ::ₘ ({b} : Multiset ℕ), ?_, by simp⟩⟩
  exact Multiset.mem_powersetCard.mpr
    ⟨by
      rw [← Multiset.cons_erase ha]
      exact Multiset.cons_le_cons _ (Multiset.singleton_le.mpr hb),
     by simp⟩

private theorem prod_regular {s : Multiset ℕ} {p : ℕ} (hp : p.Prime)
    (h : ∀ a ∈ s, ¬ p ∣ a) : ¬ p ∣ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | cons a s ih =>
    rw [Multiset.prod_cons, hp.dvd_mul]
    exact not_or.mpr ⟨h a (Multiset.mem_cons_self a s),
      ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))⟩

theorem regular_one (p n : ℕ) : regularSymmetricImages p 1 n = partitions p n 1 := by
  ext y
  constructor
  · rintro ⟨h, s, pos, sum, card, eq⟩
    rw [elementary_one] at eq
    subst y
    exact ⟨pos, sum, h, card⟩
  · rintro ⟨pos, sum, h, card⟩
    exact ⟨h, y, pos, sum, card, elementary_one y⟩

theorem regular_two {p n : ℕ} (hp : p.Prime) :
    regularSymmetricImages p 2 n = elementarySymmetricParts 2 '' partitions p n 2 := by
  ext y
  constructor
  · rintro ⟨h, s, pos, sum, card, rfl⟩
    refine ⟨s, ⟨pos, sum, ?_, card⟩, rfl⟩
    intro a ha divisibility
    obtain ⟨b, hb⟩ := selected_pair ha card
    exact h (a * b) hb (dvd_mul_of_dvd_left divisibility b)
  · rintro ⟨s, ⟨pos, sum, h, card⟩, rfl⟩
    refine ⟨?_, s, pos, sum, card, rfl⟩
    intro a ha
    obtain ⟨zs, hz, rfl⟩ := Multiset.mem_map.mp ha
    exact prod_regular hp (fun b hb => h b (Multiset.mem_of_le
      (Multiset.mem_powersetCard.mp hz).1 hb))

theorem partitions_subset (p n : ℕ) : partitions p n 2 ⊆ partitions p n 1 := by
  rintro s ⟨pos, sum, regular, card⟩
  exact ⟨pos, sum, regular, by omega⟩

theorem partitions_diff (p n : ℕ) :
    partitions p n 1 \ partitions p n 2 =
      if p ∣ n then ∅ else ({({n} : Multiset ℕ)} : Set (Multiset ℕ)) := by
  classical
  ext s
  by_cases divides : p ∣ n
  · simp only [divides, ite_true, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨pos, sum, regular, card⟩, absent⟩
    have notTwo : ¬ 2 ≤ s.card := fun hc => absent ⟨pos, sum, regular, hc⟩
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp (by omega : s.card = 1)
    have eq : a = n := by simpa using sum
    subst a
    exact regular n (by simp) divides
  · simp only [divides, ite_false, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨pos, sum, regular, card⟩, absent⟩
      have notTwo : ¬ 2 ≤ s.card := fun hc => absent ⟨pos, sum, regular, hc⟩
      obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp (by omega : s.card = 1)
      have eq : a = n := by simpa using sum
      subst a
      rfl
    · rintro rfl
      have npos : 0 < n := by
        by_contra! h
        simp [Nat.eq_zero_of_le_zero h] at divides
      refine ⟨⟨?_, by simp, ?_, by simp⟩, ?_⟩
      · simpa using npos
      · simpa using divides
      · rintro ⟨_, _, _, card⟩
        simp at card

end PrimeRegular
