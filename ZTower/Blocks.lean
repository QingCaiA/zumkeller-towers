import ZTower.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
At positive height the divisors not divisible by the tower prime are exactly
the divisors of the base. The remaining block is the previous layer scaled by
the prime. The same split works after removing the largest divisor.
-/

namespace ZTower

private theorem layer_mem {u d : ℕ} (hu : 0 < u) (b : Bool) :
    d ∈ layer b u ↔ d ∣ u ∧ (b = true → d < u) := by
  cases b <;> simp [layer, Nat.mem_properDivisors, Nat.mem_divisors, hu.ne']

theorem layer_split {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (b : Bool) (k : ℕ) :
    layer b (m * p^(k+1)) =
      m.divisors ∪ (layer b (m * p^k)).image (p * ·) := by
  have h₀ := Nat.mul_pos hm (pow_pos hp.pos k)
  have h₁ := Nat.mul_pos hm (pow_pos hp.pos (k + 1))
  have he : m * p^(k+1) = p * (m * p^k) := by rw [pow_succ]; ring
  ext d
  rw [layer_mem h₁, Finset.mem_union]
  constructor
  · rintro ⟨hd, hlt⟩
    by_cases h : p ∣ d
    · right
      obtain ⟨e, rfl⟩ := h
      rw [he] at hd hlt
      exact Finset.mem_image.mpr ⟨e, (layer_mem h₀ b).mpr
        ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp hd,
         fun hb => (Nat.mul_lt_mul_left hp.pos).mp (hlt hb)⟩, rfl⟩
    · left
      have hcop := (hp.coprime_iff_not_dvd.mpr h).symm.pow_right (k + 1)
      exact Nat.mem_divisors.mpr ⟨hcop.dvd_of_dvd_mul_right hd, hm.ne'⟩
  · rintro (h | h)
    · have hd := Nat.dvd_of_mem_divisors h
      refine ⟨hd.trans (Nat.dvd_mul_right _ _), fun _ => ?_⟩
      have hlt := Nat.mul_lt_mul_of_pos_left
        (Nat.one_lt_pow (Nat.succ_ne_zero k) hp.one_lt) hm
      rw [mul_one] at hlt
      exact (Nat.le_of_dvd hm hd).trans_lt hlt
    · obtain ⟨e, he', rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hd, hlt⟩ := (layer_mem h₀ b).mp he'
      rw [he]
      exact ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mpr hd,
        fun hb => (Nat.mul_lt_mul_left hp.pos).mpr (hlt hb)⟩

theorem blocks_disjoint {m p : ℕ} (hc : ¬ p ∣ m) (s : Finset ℕ) :
    Disjoint m.divisors (s.image (p * ·)) := by
  apply Finset.disjoint_left.mpr
  intro d hd hd'
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hd'
  exact hc ((Nat.dvd_mul_right p e).trans (Nat.dvd_of_mem_divisors hd))

theorem blocks_total {p : ℕ} (hp : 0 < p) {s t : Finset ℕ}
    (h : Disjoint s (t.image (p * ·))) :
    total (s ∪ t.image (p * ·)) = total s + p * total t := by
  unfold total
  rw [Finset.sum_union h, Finset.sum_image, Finset.mul_sum]
  exact fun _ _ _ _ he => Nat.mul_left_cancel hp he

theorem diff_blocks {p : ℕ} (hp : 0 < p) {s t : Finset ℕ}
    (h : Disjoint s (t.image (p * ·))) (z : ℤ) :
    Diff (s ∪ t.image (p * ·)) z ↔
      ∃ x y : ℤ, Diff s x ∧ Diff t y ∧ z = x + p * y := by
  constructor
  · rintro ⟨u, hu, hz⟩
    have hleft : u ∩ s ⊆ s := Finset.inter_subset_right
    have hright : u ∩ t.image (p * ·) ⊆ t.image (p * ·) := Finset.inter_subset_right
    obtain ⟨v, hv, he⟩ := Finset.subset_image_iff.mp hright
    have hu' : u = u ∩ s ∪ v.image (p * ·) := by
      rw [he, ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hu]
    have hd := h.mono hleft (Finset.image_subset_image hv)
    refine ⟨_, _, ⟨u ∩ s, hleft, rfl⟩, ⟨v, hv, rfl⟩, ?_⟩
    rw [blocks_total hp h, hu', blocks_total hp hd] at hz
    rw [← hz]
    simp only [Nat.cast_add, Nat.cast_mul]
    ring
  · rintro ⟨_, _, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, rfl⟩
    have hd := h.mono hu (Finset.image_subset_image hv)
    refine ⟨u ∪ v.image (p * ·), Finset.union_subset_union hu
      (Finset.image_subset_image hv), ?_⟩
    rw [blocks_total hp h, blocks_total hp hd]
    simp only [Nat.cast_add, Nat.cast_mul]
    ring

/-- The full and proper divisor layers have the same one-step recursion. -/
theorem diff_step {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hc : ¬ p ∣ m)
    (b : Bool) (k : ℕ) (z : ℤ) :
    Diff (layer b (m * p^(k+1))) z ↔
      ∃ x y : ℤ, Diff m.divisors x ∧ Diff (layer b (m * p^k)) y ∧ z = x + p * y := by
  rw [layer_split hm hp b k]
  exact diff_blocks hp.pos (blocks_disjoint hc _) z

end ZTower
