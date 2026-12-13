import Target

open Filter
open scoped Topology

namespace PrimeRegular

def powerSum (parts : List ℕ) (exponent : ℕ) : ℕ :=
  (parts.map (fun m => m ^ exponent)).sum

theorem powerSum_sq (parts : List ℕ) (exponent : ℕ) :
    powerSum parts exponent ^ 2 =
      powerSum parts (2 * exponent) +
        2 * ((elementarySymmetricParts 2 (parts : Multiset ℕ)).map (fun m => m ^ exponent)).sum := by
  induction parts with
  | nil => simp [powerSum, elementarySymmetricParts, Multiset.powersetCard_zero_right]
  | cons a as ih =>
    have diagonal : a ^ (2 * exponent) = (a ^ exponent)^2 := by
      rw [Nat.mul_comm, pow_mul]
    have cross :
        ((as : Multiset ℕ).map
          (fun m => (a * m)^exponent)).sum = a^exponent * powerSum as exponent := by
      simp only [mul_pow, Multiset.map_coe, Multiset.sum_coe, powerSum]
      clear ih
      induction as with
      | nil => simp
      | cons b bs ih' => simp [ih', Nat.mul_add]
    simp only [powerSum, List.map_cons, List.sum_cons]
    rw [← powerSum, ← powerSum, diagonal]
    simp only [elementarySymmetricParts, ← Multiset.cons_coe, Multiset.powersetCard_cons,
      Multiset.powersetCard_one, Multiset.map_add, Multiset.map_map, Multiset.sum_add,
      Function.comp_def, Multiset.prod_cons, Multiset.prod_singleton, cross] at ih ⊢
    nlinarith [ih]

theorem dyadicPowerSums_eq {a b : List ℕ} (weight : a.sum = b.sum)
    (pairs : elementarySymmetricParts 2 (a : Multiset ℕ) = elementarySymmetricParts 2 (b : Multiset ℕ))
    (k : ℕ) : powerSum a (2^k) = powerSum b (2^k) := by
  induction k with
  | zero => simpa [powerSum] using weight
  | succ k ih =>
    have left := powerSum_sq a (2^k)
    have right := powerSum_sq b (2^k)
    rw [pairs, ih] at left
    rw [pow_succ']
    omega

private theorem realPowerSum_eq (parts : List ℕ) (exponent : ℕ) :
    (powerSum parts exponent : ℝ) =
      ∑ x ∈ parts.toFinset, (parts.count x : ℝ) * (x : ℝ)^exponent := by
  have h : powerSum parts exponent = ∑ x ∈ parts.toFinset, parts.count x * x^exponent := by
    simpa [powerSum, nsmul_eq_mul] using (Finset.sum_list_map_count parts (fun x => x^exponent))
  exact_mod_cast h

theorem positiveParts_perm_of_pairProducts_eq {a b : List ℕ} (weight : a.sum = b.sum)
    (posA : ∀ x ∈ a, 0 < x) (posB : ∀ x ∈ b, 0 < x)
    (pairs : elementarySymmetricParts 2 (a : Multiset ℕ) = elementarySymmetricParts 2 (b : Multiset ℕ)) :
    a.Perm b := by
  classical
  apply List.perm_iff_count.mpr
  by_contra h
  push Not at h
  let supp := a.toFinset ∪ b.toFinset
  let coeff (x : ℕ) : ℝ := (a.count x : ℝ) - (b.count x : ℝ)
  let bad := supp.filter (fun x => coeff x ≠ 0)
  have memBad (x : ℕ) (hx : a.count x ≠ b.count x) : x ∈ bad := by
    have hm : x ∈ a ∨ x ∈ b := by
      by_contra! no
      rw [List.count_eq_zero.mpr no.1, List.count_eq_zero.mpr no.2] at hx
      exact hx rfl
    apply Finset.mem_filter.mpr
    refine ⟨by simpa [supp] using hm, ?_⟩
    simpa [coeff, sub_ne_zero] using hx
  obtain ⟨w, hw⟩ := h
  let n := bad.max' ⟨w, memBad w hw⟩
  have hn : n ∈ bad := Finset.max'_mem _ _
  have hn₀ : 0 < n := by
    have hm : n ∈ a ∨ n ∈ b := by
      simpa [supp] using (Finset.mem_filter.mp hn).1
    exact hm.elim (posA n) (posB n)
  have limit_exponents : Tendsto (fun k : ℕ => (2 : ℕ)^k) atTop atTop := by
    have lower (k : ℕ) : k ≤ (2 : ℕ)^k := by
      induction k with
      | zero => simp
      | succ k ih =>
        have pos : 0 < (2 : ℕ)^k := by positivity
        rw [pow_succ]
        omega
    exact tendsto_atTop_mono lower tendsto_id
  have hSum (k : ℕ) : ∑ x ∈ bad, coeff x * ((x : ℝ) / n)^((2 : ℕ)^k) = 0 := by
    let e := (2 : ℕ)^k
    have sumA : ∑ x ∈ supp, (a.count x : ℝ) * (x : ℝ)^e = (powerSum a e : ℝ) := by
      rw [realPowerSum_eq]
      symm
      apply Finset.sum_subset Finset.subset_union_left
      intro x _ hx
      simp [List.count_eq_zero.mpr (by simpa using hx)]
    have sumB : ∑ x ∈ supp, (b.count x : ℝ) * (x : ℝ)^e = (powerSum b e : ℝ) := by
      rw [realPowerSum_eq]
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro x _ hx
      simp [List.count_eq_zero.mpr (by simpa using hx)]
    have hZero : ∑ x ∈ bad, coeff x * (x : ℝ)^e = 0 := by
      rw [Finset.sum_subset (Finset.filter_subset _ _)]
      · simp only [coeff, sub_mul, Finset.sum_sub_distrib]
        rw [sumA, sumB, dyadicPowerSums_eq weight pairs k, sub_self]
      · intro x hx hnot
        have hz : coeff x = 0 := by
          simpa [bad, hx] using hnot
        simp [hz]
    change ∑ x ∈ bad, coeff x * ((x : ℝ) / n)^e = 0
    simp_rw [div_pow, ← mul_div_assoc]
    rw [← Finset.sum_div, hZero, zero_div]
  have limitTerms (x : ℕ) (hx : x ∈ bad) :
      Tendsto (fun k : ℕ => coeff x * ((x : ℝ) / n)^((2 : ℕ)^k)) atTop
        (𝓝 (if x = n then coeff x else 0)) := by
    by_cases eq : x = n
    · subst x
      have nonzero : (n : ℝ) ≠ 0 := by positivity
      simp [nonzero]
    · have less : x < n := lt_of_le_of_ne (Finset.le_max' _ _ hx) eq
      have decay := tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ (x : ℝ) / n by positivity)
        ((div_lt_one (by positivity : 0 < (n : ℝ))).mpr (by exact_mod_cast less))
      simpa [eq] using tendsto_const_nhds.mul (decay.comp limit_exponents)
  have limitSum := tendsto_finsetSum bad limitTerms
  have limitCoeff : Tendsto
      (fun k : ℕ => ∑ x ∈ bad, coeff x * ((x : ℝ) / n)^((2 : ℕ)^k)) atTop
      (𝓝 (coeff n)) := by
    simpa [Finset.sum_ite_eq', hn] using limitSum
  have limitZero : Tendsto
      (fun k : ℕ => ∑ x ∈ bad, coeff x * ((x : ℝ) / n)^((2 : ℕ)^k)) atTop
      (𝓝 0) := by
    simp_rw [hSum]
    exact tendsto_const_nhds
  exact (Finset.mem_filter.mp hn).2 (tendsto_nhds_unique limitCoeff limitZero)

end PrimeRegular
