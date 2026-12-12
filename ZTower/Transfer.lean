import ZTower.Basic

namespace ZTower

/-- Preserve a signed excess by reversing the sign of the half-sized divisor
and giving the new largest divisor the original sign of that half. -/
theorem diff_transfer {n : ℕ} {z : ℤ} (hn : 0 < n) (he : Even n)
    (h : Diff n.properDivisors z) : Diff n.divisors z := by
  obtain ⟨t, ht, hz⟩ := h
  obtain ⟨a, ha⟩ := he
  have hs : t ⊆ n.divisors := ht.trans Nat.properDivisors_subset_divisors
  have hsum : total n.divisors = total n.properDivisors + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  by_cases hmem : a ∈ t
  · have hnt : n ∉ t.erase a :=
      fun h => Nat.properDivisors.not_self_mem (ht (Finset.mem_of_mem_erase h))
    have ht' : total (t.erase a) + a = total t :=
      Finset.sum_erase_add _ (fun x => x) hmem
    refine ⟨insert n (t.erase a), Finset.insert_subset (Nat.mem_divisors.mpr
      ⟨dvd_refl _, hn.ne'⟩) ((Finset.erase_subset a t).trans hs), ?_⟩
    have hi : total (insert n (t.erase a)) = n + total (t.erase a) :=
      Finset.sum_insert hnt
    omega
  · have had : a ∈ n.divisors := Nat.mem_divisors.mpr
      ⟨⟨2, by rw [mul_two, ← ha]⟩, hn.ne'⟩
    refine ⟨insert a t, Finset.insert_subset had hs, ?_⟩
    have hi : total (insert a t) = a + total t := Finset.sum_insert hmem
    omega

theorem half_zum {n : ℕ} (hn : 0 < n) (he : Even n) (h : Half n) : Zum n :=
  diff_transfer hn he h

end ZTower
