import ZTower.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace ZTower

open Finset

/-- Every value from zero through the sum of the proper divisors is attainable.
This is quasi-practicality in Bhaskara Rao and Peng, Definition 4. -/
def QuasiPractical (a : ℕ) : Prop :=
  ∀ y ≤ total a.properDivisors, ∃ s ⊆ a.properDivisors, total s = y

/-- For attainable sums strictly below `l`, one can also attain the sum
increased by half of `a`. We use this only for positive even `a`. -/
def Raises (a l : ℕ) : Prop :=
  ∀ t ⊆ a.properDivisors, total t < l →
    ∃ u ⊆ a.properDivisors, total u = total t + a / 2

theorem total_mono_sub {s t : Finset ℕ} (h : s ⊆ t) : total s ≤ total t :=
  Finset.sum_le_sum_of_subset h

theorem total_scale {b : ℕ} (hb : 0 < b) (s : Finset ℕ) :
    total (s.image (b * ·)) = b * total s := by
  unfold total
  rw [Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hb h),
    Finset.mul_sum]

theorem total_proper_add {a : ℕ} (ha : 0 < a) :
    total a.properDivisors + a = total a.divisors := by
  have hn : a ∉ a.properDivisors := by simp [Nat.mem_properDivisors]
  unfold total
  rw [← Nat.insert_self_properDivisors ha.ne', Finset.sum_insert hn, add_comm]

private theorem proper_scale_subset {a b : ℕ} (hb : 0 < b) :
    a.properDivisors.image (b * ·) ⊆ (a * b).properDivisors := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hd, hl⟩ := Nat.mem_properDivisors.mp hx
  rw [mul_comm a b]
  exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left b hd,
    Nat.mul_lt_mul_of_pos_left hl hb⟩

/-- A local exchange among proper divisors lifts to every multiple.
The two factors need not be coprime. -/
theorem raises_mul {a b l : ℕ} (he : Even a) (hb : 0 < b)
    (hr : Raises a l) : Raises (a * b) (b * l) := by
  intro s hs hlt
  let t := a.properDivisors.filter (fun x => b * x ∈ s)
  have ht : t ⊆ a.properDivisors := Finset.filter_subset _ _
  have hsub : t.image (b * ·) ⊆ s := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hx).2
  have hlt' : total t < l := by
    have h := total_mono_sub hsub
    rw [total_scale hb] at h
    exact lt_of_mul_lt_mul_left (h.trans_lt hlt) (Nat.zero_le _)
  obtain ⟨u, hu, huval⟩ := hr t ht hlt'
  let out := s \ t.image (b * ·)
  have hd : Disjoint out (u.image (b * ·)) := by
    refine Finset.disjoint_left.mpr ?_
    intro y hy hy'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hy
    exact hnot (Finset.mem_image.mpr
      ⟨x, Finset.mem_filter.mpr ⟨hu hx, hmem⟩, rfl⟩)
  refine ⟨out ∪ u.image (b * ·), Finset.union_subset
    (Finset.Subset.trans Finset.sdiff_subset hs)
    (Finset.Subset.trans (Finset.image_subset_image hu) (proper_scale_subset hb)), ?_⟩
  have hout : total out + total (t.image (b * ·)) = total s :=
    Finset.sum_sdiff hsub
  have hsum : total (out ∪ u.image (b * ·)) = total out + total (u.image (b * ·)) :=
    Finset.sum_union hd
  have hdiv : a * b / 2 = b * (a / 2) := by
    rw [mul_comm a b, Nat.mul_div_assoc b (even_iff_two_dvd.mp he)]
  rw [hsum, total_scale hb, huval, mul_add, ← add_assoc, hdiv]
  rw [total_scale hb] at hout
  rw [hout]

private theorem oriented_partition {n : ℕ} (hn : 0 < n) (hz : Zum n) :
    ∃ t ⊆ n.properDivisors, 2 * (n + total t) = total n.divisors := by
  obtain ⟨s, hs, he⟩ := hz
  have hpart : ∃ u ⊆ n.divisors, n ∈ u ∧ 2 * total u = total n.divisors := by
    by_cases hn' : n ∈ s
    · exact ⟨s, hs, hn', by omega⟩
    · have hs' : total (n.divisors \ s) + total s = total n.divisors :=
        Finset.sum_sdiff hs
      exact ⟨_, Finset.sdiff_subset,
        Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩, hn'⟩, by omega⟩
  obtain ⟨u, hu, hmem, hsum⟩ := hpart
  refine ⟨u.erase n, ?_, ?_⟩
  · intro x hx
    obtain ⟨hne, hxu⟩ := Finset.mem_erase.mp hx
    have hxd := hu hxu
    rw [← Nat.insert_self_properDivisors hn.ne'] at hxd
    exact (Finset.mem_insert.mp hxd).resolve_left hne
  · have h : n + total (u.erase n) = total u :=
      Finset.add_sum_erase u (fun i => i) hmem
    rw [h, hsum]

/-- General obstruction, with no practicality hypothesis.
A balanced partition of all divisors could otherwise be repaired locally. -/
theorem counter_bound_of_raises {a b l : ℕ} (ha : 0 < a) (he : Even a)
    (hb : 0 < b) (hr : Raises a l) (hz : Zum (a * b)) (hf : ¬ Half (a * b)) :
    2 * b * (a + l) ≤ total (a * b).divisors := by
  have hn := Nat.mul_pos ha hb
  obtain ⟨t, ht, hval⟩ := oriented_partition hn hz
  by_cases hlt : total t < b * l
  · obtain ⟨u, hu, hsum⟩ := raises_mul he hb hr t ht hlt
    have hd := total_proper_add hn
    have htwo : 2 ∣ a * b := dvd_mul_of_dvd_left (even_iff_two_dvd.mp he) _
    have hh := Nat.mul_div_cancel' htwo
    exact False.elim (hf ⟨u, hu, by omega⟩)
  · rw [show 2 * b * (a + l) = 2 * (a * b + b * l) by ring]
    omega

theorem QuasiPractical.raises {a : ℕ} (hq : QuasiPractical a) :
    Raises a (total a.properDivisors + 1 - a / 2) := by
  intro s _ h
  exact hq _ (by omega)

/-- Uniform practical-divisor bound for a counterexample to Clark's conjecture.
The right side is σ(ab). The factors need not be coprime. -/
theorem practical_divisor_bound {a b : ℕ} (ha : 0 < a) (he : Even a)
    (hb : 0 < b) (hq : QuasiPractical a) (hz : Zum (a * b)) (hf : ¬ Half (a * b)) :
    b * (2 * total a.divisors - a + 2) ≤ total (a * b).divisors := by
  have ht := total_proper_add ha
  have he' := Nat.mul_div_cancel' (even_iff_two_dvd.mp he)
  have h : 2 * total a.divisors - a + 2 ≤
      2 * (a + (total a.properDivisors + 1 - a / 2)) := by omega
  calc
    _ ≤ b * (2 * (a + (total a.properDivisors + 1 - a / 2))) :=
      Nat.mul_le_mul_left b h
    _ = 2 * b * (a + (total a.properDivisors + 1 - a / 2)) := by ring
    _ ≤ _ := counter_bound_of_raises ha he hb hq.raises hz hf

end ZTower
