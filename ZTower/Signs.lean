import ZTower.Basic

namespace ZTower
variable {s : Finset ℕ} {z : ℤ}

theorem total_split {t : Finset ℕ} (h : t ⊆ s) :
    total (s \ t) + total t = total s := Finset.sum_sdiff h

theorem diff_neg (h : Diff s z) : Diff s (-z) := by
  obtain ⟨t, sub, e⟩ := h
  refine ⟨s \ t, Finset.sdiff_subset, ?_⟩
  have := total_split sub
  omega

theorem diff_bounds (h : Diff s z) :
    -(total s : ℤ) ≤ z ∧ z ≤ total s := by
  obtain ⟨t, sub, e⟩ := h
  have := total_split sub
  omega

theorem diff_flip : Diff s (-z) ↔ Diff s z :=
  ⟨fun h => by simpa only [neg_neg] using diff_neg h, diff_neg⟩

theorem diff_abs : Diff s (z.natAbs : ℤ) ↔ Diff s z := by
  rw [Int.natCast_natAbs]
  rcases le_total 0 z with hp | hn
  · rw [abs_of_nonneg hp]
  · rw [abs_of_nonpos hn, diff_flip]

end ZTower
