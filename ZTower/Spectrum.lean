import ZTower.Carries
import ZTower.Transfer
import Mathlib.Data.Nat.ModEq

namespace ZTower

def Holds (b : Bool) (m p k : ℕ) := Diff (layer b (m * p^k)) 0
variable {m p : ℕ}

theorem odd_tower (he : Even m) (hp : p.Prime) (hc : ¬ p ∣ m) : Odd p :=
  hp.odd_of_ne_two (fun eq => hc (eq.symm ▸ even_iff_two_dvd.mp he))

variable (hm : 0 < m) (he : Even m) (hp : p.Prime) (hc : ¬ p ∣ m)
include hm he hp hc

theorem short_exponent {b : Bool} {k d : ℕ} (h : Holds b m p k) (hd : 0 < d) :
    ∃ i, Holds b m p i ∧ i ≤ k ∧ i < states m p * d ∧ i % d = k % d := by
  have hw := balance_walk hm hp (odd_tower he hp hc) hc b
  obtain ⟨c, w, ht⟩ := (hw k).mp h
  obtain ⟨i, wi, hi, hb, hr⟩ := walk_short w hd
  rw [Fintype.card_fin] at hb
  exact ⟨i, (hw i).mpr ⟨c, wi, ht⟩, hi, hb, hr⟩

theorem first_bound {b : Bool} {k : ℕ} (h : Holds b m p k) :
    ∃ i < states m p, Holds b m p i := by
  obtain ⟨i, h₁, _, h₂, _⟩ := short_exponent hm he hp hc h Nat.zero_lt_one
  exact ⟨i, by simpa using h₂, h₁⟩

theorem return_walk {k : ℕ} (h : Zum (m * p^k)) :
    Walk Edge (start m p) (start m p) (k + 1) := by
  obtain ⟨c, w, ht⟩ := (balance_walk hm hp (odd_tower he hp hc) hc false k).mp h
  have last : Edge c (start m p) := by
    left
    rw [value_start, mul_zero, sub_zero]
    exact ht
  exact walk_append w (walk_succ_iff.mpr ⟨_, last, walk_zero _⟩)

theorem prepend {k j : ℕ} {b : Bool} (z : Zum (m * p^k)) (h : Holds b m p j) :
    Holds b m p (k + 1 + j) := by
  have hw := balance_walk hm hp (odd_tower he hp hc) hc b
  obtain ⟨c, w, ht⟩ := (hw j).mp h
  exact (hw _).mpr ⟨c, walk_append (return_walk hm he hp hc z) w, ht⟩

theorem extend_by {k j : ℕ} {b : Bool} (z : Zum (m * p^k)) (h : Holds b m p j)
    (t : ℕ) : Holds b m p (j + (k + 1) * t) := by
  induction t with
  | zero => simpa
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_comm _ (k + 1)]
    exact prepend hm he hp hc z ih

/-- Each residue modulo a full length is empty or filled from a bounded point. -/
theorem residue_test {k : ℕ} (z : Zum (m * p^k)) (b : Bool) (j : ℕ) :
    Holds b m p j ↔
      ∃ i, Holds b m p i ∧ i ≤ j ∧ i < states m p * (k+1) ∧ i % (k+1) = j % (k+1) := by
  constructor
  · exact fun h => short_exponent hm he hp hc h (show 0 < k + 1 from Nat.succ_pos k)
  · rintro ⟨i, hi, hle, _, heq⟩
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp heq
    rw [show j = i + (k+1)*t by omega]
    exact extend_by hm he hp hc z hi t

theorem periodic_after {k : ℕ} (z : Zum (m * p^k)) (b : Bool) {j : ℕ}
    (hj : states m p * (k+1) ≤ j) :
    Holds b m p (j + (k+1)) ↔ Holds b m p j := by
  constructor
  · intro h
    obtain ⟨i, hi, _, hb, hr⟩ := short_exponent hm he hp hc h (show 0 < k + 1 from Nat.succ_pos k)
    rw [Nat.add_mod_right] at hr
    exact (residue_test hm he hp hc z b j).mpr ⟨i, hi, by omega, hb, hr⟩
  · intro h
    simpa using extend_by hm he hp hc z h 1

/-- A shortened full return followed by at least one proper balance. -/
theorem agree_after {h k : ℕ} (hh : Half (m * p^h)) (hk : states m p * (h+1) ≤ k) :
    Zum (m * p^k) ↔ Half (m * p^k) := by
  have liftH (i : ℕ) : Half (m * p^i) → Zum (m * p^i) :=
    half_zum (Nat.mul_pos hm (pow_pos hp.pos _)) (he.mul_right _)
  refine ⟨fun z => ?_, liftH k⟩
  obtain ⟨i, hi, hle, hb, hr⟩ :=
    short_exponent hm he hp hc (b := false) (k := k) z (show 0 < h + 1 from Nat.succ_pos h)
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hr
  cases t with
  | zero => rw [mul_zero] at ht; omega
  | succ t =>
    rw [Nat.mul_succ] at ht
    have b := prepend hm he hp hc (k := i) (j := h) (b := true) hi hh
    rw [show k = i + 1 + h + (h+1)*t by omega]
    exact extend_by hm he hp hc (liftH h hh) b t

theorem tower_dichotomy :
    ((∃ h < states m p, Half (m * p^h)) ∧
      ∀ k ≥ states m p ^ 2, Zum (m * p^k) ↔ Half (m * p^k)) ∨
    ((∀ h, ¬ Half (m * p^h)) ∧
      ∀ k, Zum (m * p^k) → ∀ t, Zum (m * p^(k + (k+1)*t)) ∧
        ¬ Half (m * p^(k + (k+1)*t))) := by
  by_cases hex : ∃ h, Half (m * p^h)
  · obtain ⟨k, hk⟩ := hex
    obtain ⟨i, hi, hh⟩ := first_bound hm he hp hc (b := true) (k := k) hk
    refine Or.inl ⟨⟨i, hi, hh⟩, fun j hj => agree_after hm he hp hc (h := i) hh ?_⟩
    rw [sq] at hj
    exact le_trans (Nat.mul_le_mul_left _ hi) hj
  · push_neg at hex
    exact Or.inr ⟨hex, fun k z t =>
      ⟨extend_by hm he hp hc (k := k) (j := k) (b := false) z z t, hex _⟩⟩

theorem tower_test :
    (∀ k, Zum (m * p^k) → Half (m * p^k)) ↔
      ∀ k < states m p ^ 2, Zum (m * p^k) → Half (m * p^k) := by
  refine ⟨fun h k _ => h k, fun h k hz => ?_⟩
  by_cases hk : k < states m p ^ 2
  · exact h k hk hz
  obtain ⟨i, hi, zi⟩ := first_bound hm he hp hc (k := k) (b := false) hz
  have hlim : states m p * (i+1) ≤ states m p ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left _ hi
  have hi' : i < states m p ^ 2 := lt_of_lt_of_le hi
    (le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos i)) hlim)
  exact (agree_after hm he hp hc (h := i) (h i hi' zi)
    (hlim.trans (not_lt.mp hk))).mp hz

end ZTower
