import ZTower.Blocks
import ZTower.Signs
import ZTower.Transfer
import Mathlib.Data.Nat.Prime.Infinite

/-!
The towers with base `2*q` and prime three have no common onset of eventual
constancy. We give a direct proof of the family criterion using subset sums.
-/

namespace ZTower

private theorem ternary_sum (b : Bool) (k : ℕ) :
    total (layer b (2 * 3^(k+1))) = 3 + 3 * total (layer b (2 * 3^k)) := by
  rw [layer_split (by decide) (by decide) b k,
    blocks_total (by decide) (blocks_disjoint (by decide) _)]
  have ht : total (2 : ℕ).divisors = 3 := by
    simp [total, Nat.prime_two.divisors]
  rw [ht]

private theorem ternary_sigma (k : ℕ) :
    2 * total (2 * 3^k : ℕ).divisors + 3 = 3^(k+2) ∧
    total (2 * 3^k : ℕ).divisors % 2 + k % 2 = 1 := by
  induction k with
  | zero => simp [total, Nat.prime_two.divisors]
  | succ k ih =>
    have eq : total (2 * 3^(k+1) : ℕ).divisors =
        3 + 3 * total (2 * 3^k : ℕ).divisors := ternary_sum false k
    rw [eq, show k.succ + 2 = (k + 2) + 1 by omega, pow_succ _ (k+2)]
    omega

private theorem two_digit (x : ℕ) (hx : x ≤ 3) :
    ∃ t ⊆ (2 : ℕ).divisors, total t = x := by
  rw [Nat.prime_two.divisors]
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, by simp [total]⟩
  · exact ⟨{1}, by simp, by simp [total]⟩
  · exact ⟨{2}, by simp, by simp [total]⟩
  · exact ⟨_, Finset.Subset.refl _, by simp [total]⟩

private theorem ternary_cover (b : Bool) (k : ℕ) (x : ℕ)
    (hx : x ≤ total (layer b (2 * 3^k))) :
    ∃ t ⊆ layer b (2 * 3^k), total t = x := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, mul_one] at hx ⊢
    cases b
    · exact two_digit x (by simpa [layer, total, Nat.prime_two.divisors] using hx)
    · simp only [layer, if_true, Nat.prime_two.properDivisors] at hx ⊢
      simp [total] at hx
      rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
      · exact ⟨∅, Finset.empty_subset _, by simp [total]⟩
      · exact ⟨_, Finset.Subset.refl _, by simp [total]⟩
  | succ k ih =>
    rw [ternary_sum] at hx
    let y := min (x / 3) (total (layer b (2 * 3^k)))
    have hy : y ≤ total (layer b (2 * 3^k)) := min_le_right _ _
    have hxy : 3 * y ≤ x ∧ x - 3 * y ≤ 3 := by unfold y; omega
    obtain ⟨s, hs, es⟩ := two_digit (x - 3 * y) hxy.2
    obtain ⟨t, ht, et⟩ := ih y hy
    rw [layer_split (by decide) (by decide) b k]
    refine ⟨s ∪ t.image (3 * ·), Finset.union_subset_union hs
      (Finset.image_subset_image ht), ?_⟩
    have hd := (blocks_disjoint (p := 3) (m := 2) (by decide) t).mono_left hs
    rw [blocks_total (by decide) hd, es, et]
    omega

private theorem ternary_diff (b : Bool) (k : ℕ) (x : ℕ)
    (hx : x ≤ total (layer b (2 * 3^k)))
    (hpar : total (layer b (2 * 3^k)) % 2 = x % 2) :
    Diff (layer b (2 * 3^k)) x := by
  let y := (total (layer b (2 * 3^k)) - x) / 2
  obtain ⟨t, ht, et⟩ := ternary_cover b k y (by unfold y; omega)
  exact ⟨t, ht, by unfold y at et; omega⟩

/-- The first even exponent is controlled by the size of the other prime.
Odd exponents always give both partitions. -/
theorem delay_family {q : ℕ} (hq : q.Prime) (hgt : 3 < q) (k : ℕ) :
    (Zum (2 * q * 3^k) ↔ Odd k ∨ 2 * q + 3 ≤ 3^(k+2)) ∧
    (Half (2 * q * 3^k) ↔ Odd k ∨ 2 * q + 3 ≤ 3^(k+2)) := by
  let m := 2 * 3^k
  have hm : 0 < m := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have he : Even m := (show Even (2 : ℕ) by decide).mul_right _
  have hc : ¬ q ∣ m := by
    intro h
    rcases hq.dvd_mul.mp h with h2 | h3
    · have := Nat.le_of_dvd (by decide : 0 < 2) h2
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) (hq.dvd_of_dvd_pow h3)
      omega
  have sigma : 2 * total m.divisors + 3 = 3^(k+2) ∧
      total m.divisors % 2 + k % 2 = 1 := ternary_sigma k
  have proper : total m.divisors = total m.properDivisors + m :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have even := Nat.even_iff.mp he
  have split (b : Bool) : Diff (layer b (m * q)) 0 ↔
      ∃ x y : ℤ, Diff m.divisors x ∧ Diff (layer b m) y ∧ 0 = x + q * y := by
    simpa only [zero_add, pow_one, pow_zero, mul_one] using diff_step hm hq hc b 0 0
  rw [show 2 * q * 3^k = m * q by unfold m; ring]
  have necessary (h : Zum (m * q)) : Odd k ∨ 2 * q + 3 ≤ 3^(k+2) := by
    obtain ⟨x, y, hx, _, eq⟩ := (split false).mp h
    have bound := diff_bounds hx
    have hq' : 0 ≤ (q : ℤ) := by omega
    rw [Nat.odd_iff]
    rcases lt_trichotomy y 0 with hneg | rfl | hpos
    · have hle := mul_le_mul_of_nonneg_left (show y ≤ -1 by omega) hq'
      rw [mul_neg_one] at hle
      omega
    · obtain ⟨t, _, ht⟩ := hx
      rw [mul_zero] at eq
      omega
    · have hle := mul_le_mul_of_nonneg_left (show 1 ≤ y by omega) hq'
      rw [mul_one] at hle
      omega
  have sufficient (h : Odd k ∨ 2 * q + 3 ≤ 3^(k+2)) : Half (m * q) := by
    apply (split true).mpr
    by_cases hk : k % 2 = 1
    · have hx : Diff m.divisors (↑(0 : ℕ)) :=
        ternary_diff false k 0 (Nat.zero_le _) (show total m.divisors % 2 = 0 % 2 by omega)
      have hy : Diff m.properDivisors (↑(0 : ℕ)) :=
        ternary_diff true k 0 (Nat.zero_le _) (show total m.properDivisors % 2 = 0 % 2 by omega)
      exact ⟨_, _, hx, hy, by simp⟩
    · rw [Nat.odd_iff] at h
      have ho := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
      have hx : Diff m.divisors q := ternary_diff false k q
        (show q ≤ total m.divisors by omega) (show total m.divisors % 2 = q % 2 by omega)
      have hy : Diff m.properDivisors (↑(1 : ℕ)) := ternary_diff true k 1
        (show 1 ≤ total m.properDivisors by omega)
        (show total m.properDivisors % 2 = 1 % 2 by omega)
      exact ⟨_, _, hx, diff_neg hy, by simp⟩
  have transfer := half_zum (Nat.mul_pos hm hq.pos) (he.mul_right q)
  exact ⟨⟨necessary, transfer ∘ sufficient⟩, ⟨necessary ∘ transfer, sufficient⟩⟩

/-- There is no uniform cutoff. The initial segment can consist exactly of
the odd exponents, although all sufficiently large exponents work. -/
theorem delay_unbounded (B : ℕ) :
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧
      (∀ k ≤ B, (Zum (2 * q * 3^k) ↔ Odd k) ∧ (Half (2 * q * 3^k) ↔ Odd k)) ∧
      ∃ K > B, ∀ k ≥ K, Zum (2 * q * 3^k) ∧ Half (2 * q * 3^k) := by
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (3^(B+2) + 4)
  have hgt : 3 < q := (Nat.le_add_left _ _).trans hq
  refine ⟨q, hp, hgt, ?_, 2 * q + B + 3, by omega, ?_⟩
  · intro k hk
    have hle := Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.add_le_add_right hk 2)
    have bad : ¬ 2 * q + 3 ≤ 3^(k+2) := by omega
    simpa only [bad, or_false] using delay_family hp hgt k
  · intro k hk
    have hpow : k + 2 < 3^(k+2) := Nat.lt_pow_self (by decide)
    have ok : 2 * q + 3 ≤ 3^(k+2) := by omega
    exact ⟨(delay_family hp hgt k).1.mpr (Or.inr ok),
      (delay_family hp hgt k).2.mpr (Or.inr ok)⟩

end ZTower
