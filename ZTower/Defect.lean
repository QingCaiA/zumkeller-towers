import ZTower.Prefix
import ZTower.Carries
import ZTower.Window

namespace ZTower

open Finset

private theorem oriented_excess {n : ℕ} {z : ℤ} (hn : 0 < n)
    (hz : Diff n.divisors z) :
    ∃ t ⊆ n.properDivisors, ∃ w : ℤ, (w = z ∨ w = -z) ∧
      (total n.divisors : ℤ) - 2 * ((n : ℤ) + total t) = w := by
  obtain ⟨s, hs, he⟩ := hz
  have hpart : ∃ u ⊆ n.divisors, n ∈ u ∧ ∃ w : ℤ, (w = z ∨ w = -z) ∧
      (total n.divisors : ℤ) - 2 * total u = w := by
    by_cases h : n ∈ s
    · exact ⟨s, hs, h, z, Or.inl rfl, he⟩
    · have hsum := total_split hs
      exact ⟨_, Finset.sdiff_subset, Finset.mem_sdiff.mpr
        ⟨Nat.mem_divisors_self n hn.ne', h⟩, -z, Or.inr rfl, by omega⟩
  obtain ⟨u, hu, hm, w, hw, heq⟩ := hpart
  refine ⟨u.erase n, ?_, w, hw, ?_⟩
  · intro d hd
    obtain ⟨hne, hdu⟩ := Finset.mem_erase.mp hd
    have hdiv := hu hdu
    rw [← Nat.insert_self_properDivisors hn.ne'] at hdiv
    exact (Finset.mem_insert.mp hdiv).resolve_left hne
  · have h : n + total (u.erase n) = total u :=
      Finset.add_sum_erase u (fun x => x) hm
    omega

/-- A signed excess attainable with all divisors but lost on passing to
proper divisors forces the same local obstruction, up to its absolute value. -/
theorem defect_raises_bound {a b l : ℕ} {z : ℤ} (ha : 0 < a) (he : Even a)
    (hb : 0 < b) (hr : Raises a l) (hz : Diff (a * b).divisors z)
    (hf : ¬ Diff (a * b).properDivisors z) :
    2 * b * (a + l) ≤ total (a * b).divisors + z.natAbs := by
  have hn := Nat.mul_pos ha hb
  obtain ⟨t, ht, w, hw, hval⟩ := oriented_excess hn hz
  by_cases hlt : total t < b * l
  · obtain ⟨u, hu, hsum⟩ := raises_mul he hb hr t ht hlt
    have hd := total_proper_add hn
    have htwo : 2 ∣ a * b := dvd_mul_of_dvd_left (even_iff_two_dvd.mp he) _
    have hh := Nat.mul_div_cancel' htwo
    have h : Diff (a * b).properDivisors w := ⟨u, hu, by omega⟩
    exfalso
    apply hf
    rcases hw with rfl | rfl
    · exact h
    · exact diff_flip.mp h
  · rw [show 2 * b * (a + l) = 2 * (a * b + b * l) by ring]
    omega

theorem practical_defect_bound {a b : ℕ} {z : ℤ} (ha : 0 < a) (he : Even a)
    (hb : 0 < b) (hq : QuasiPractical a) (hz : Diff (a * b).divisors z)
    (hf : ¬ Diff (a * b).properDivisors z) :
    b * (2 * total a.divisors - a + 2) ≤ total (a * b).divisors + z.natAbs := by
  have ht := total_proper_add ha
  have he' := Nat.mul_div_cancel' (even_iff_two_dvd.mp he)
  have h : 2 * total a.divisors - a + 2 ≤
      2 * (a + (total a.properDivisors + 1 - a / 2)) := by omega
  calc
    _ ≤ b * (2 * (a + (total a.properDivisors + 1 - a / 2))) :=
      Nat.mul_le_mul_left b h
    _ = 2 * b * (a + (total a.properDivisors + 1 - a / 2)) := by ring
    _ ≤ _ := defect_raises_bound ha he hb hq.raises hz hf

/-- An obstruction on the base alone, uniform in the height of the tower.
The terminal carry witnesses a lost signed excess. -/
theorem tower_defect_bound {a b p k : ℕ} (ha : 0 < a) (he : Even a)
    (hb : 0 < b) (hq : QuasiPractical a) (hp : p.Prime) (hc : ¬ p ∣ a * b)
    (hz : Zum (a * b * p ^ k)) (hf : ¬ Half (a * b * p ^ k)) :
    b * (2 * total a.divisors - a + 2) ≤
      total (a * b).divisors + scale (a * b) * (states (a * b) p - 1) := by
  have hm := Nat.mul_pos ha hb
  have ho := hp.odd_of_ne_two
    (fun eq => hc (eq.symm ▸ even_iff_two_dvd.mp (he.mul_right b)))
  obtain ⟨c, w, ht⟩ := (balance_walk hm hp ho hc false k).mp hz
  have hbad : ¬ Diff (a * b).properDivisors (value c) :=
    fun h => hf ((balance_walk hm hp ho hc true k).mpr ⟨c, w, h⟩)
  have h := practical_defect_bound ha he hb hq ht hbad
  rw [value, Int.natAbs_ofNat] at h
  have hle : c.val ≤ states (a * b) p - 1 := Nat.le_sub_one_of_lt c.isLt
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _)

/-- In the odd-sum window only one unit of excess is needed. -/
theorem window_defect_bound {a b p k : ℕ} (ha : 0 < a) (he : Even a)
    (hb : 0 < b) (hq : QuasiPractical a) (hp : p.Prime) (hc : ¬ p ∣ a * b)
    (hs : Odd (total (a * b).divisors)) (hw : total (a * b).divisors ≤ 3 * p - 3)
    (hz : Zum (a * b * p ^ k)) (hf : ¬ Half (a * b * p ^ k)) :
    b * (2 * total a.divisors - a + 2) ≤ total (a * b).divisors + 1 := by
  have hm := Nat.mul_pos ha hb
  have hem := he.mul_right b
  have ho := hp.odd_of_ne_two (fun eq => hc (eq.symm ▸ even_iff_two_dvd.mp hem))
  obtain ⟨hk, hd, ht⟩ := (zum_window hm hem hp ho hc hs hw).mp hz
  have hbad : ¬ Diff (a * b).properDivisors 1 :=
    fun h => hf ((half_window hm hem hp ho hc hs hw).mpr ⟨hk, hd, h⟩)
  exact practical_defect_bound ha he hb hq ht hbad

end ZTower
