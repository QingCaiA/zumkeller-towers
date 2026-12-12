import ZTower.Spectrum
import ZTower.Window
import Mathlib.Data.Nat.Prime.Infinite

namespace ZTower
variable {m p : ℕ}

theorem weight_le (m : ℕ) : weight m ≤ total m.divisors := Nat.div_le_self _ _

theorem large_prime (hm : 0 < m) (he : Even m) (hp : p.Prime) (hc : ¬ p ∣ m)
    (hbig : weight m < p) (k : ℕ) :
    (Zum (m * p^k) ↔ Zum m) ∧ (Half (m * p^k) ↔ Half m) := by
  have down (b : Bool) (h : Holds b m p k) : Diff (layer b m) 0 := by
    obtain ⟨i, hi, hi'⟩ := first_bound hm he hp hc h
    rw [one_state hbig] at hi
    simpa only [Holds, show i = 0 by omega, pow_zero, mul_one] using hi'
  have up (b : Bool) (h : Diff (layer b m) 0) (z : Zum m) : Holds b m p k := by
    have h₀ : Holds b m p 0 := by simpa [Holds]
    have z₀ : Zum (m * p^0) := by simpa
    simpa using extend_by hm he hp hc z₀ h₀ k
  exact ⟨⟨down false, fun z => up false z z⟩,
    ⟨down true, fun h => up true h (half_zum hm he h)⟩⟩

/-- Finite reduction for all new primes simultaneously. -/
theorem base_test (hm : 0 < m) (he : Even m) :
    (∀ p : ℕ, p.Prime → ¬ p ∣ m → ∀ k : ℕ, Zum (m * p^k) → Half (m * p^k)) ↔
    (Zum m → Half m) ∧
      ∀ p ≤ weight m, p.Prime → ¬ p ∣ m →
        ∀ k < states m p ^ 2, Zum (m * p^k) → Half (m * p^k) := by
  constructor
  · intro h
    obtain ⟨p, hb, hp⟩ := Nat.exists_infinite_primes (m+1)
    have hc : ¬ p ∣ m := fun hd => by have := Nat.le_of_dvd hm hd; omega
    exact ⟨by simpa using h p hp hc 0, fun p _ hp hc k _ => h p hp hc k⟩
  · rintro ⟨main, check⟩ p hp hc
    rcases le_or_gt p (weight m) with h | h
    · exact (tower_test hm he hp hc).mpr (check p h hp hc)
    · intro k z
      obtain ⟨hz, hh⟩ := large_prime hm he hp hc h k
      exact hh.mpr (main (hz.mp z))

theorem window_obstruction (hm : 0 < m) (he : Even m) (hp : p.Prime) (hc : ¬ p ∣ m)
    (hs : Odd (total m.divisors)) (hw : total m.divisors ≤ 3*p - 3) (k : ℕ) :
    (Zum (m * p^k) ∧ ¬ Half (m * p^k)) ↔
    Odd k ∧ Diff m.divisors p ∧ Diff m.divisors 1 ∧ ¬ Diff m.properDivisors 1 := by
  rw [zum_window hm he hp (odd_tower he hp hc) hc hs hw,
      half_window hm he hp (odd_tower he hp hc) hc hs hw]
  exact ⟨fun ⟨⟨o,u,v⟩,f⟩ => ⟨o,u,v,fun t => f ⟨o,u,t⟩⟩,
    fun ⟨o,u,v,f⟩ => ⟨⟨o,u,v⟩,fun h => f h.2.2⟩⟩

/-- Conditional propagation to arbitrarily large new primes. -/
theorem propagate (hm : 0 < m) (he : Even m) (hz : Zum m) (hf : ¬ Half m) (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ ¬ p ∣ m ∧
      ∀ k : ℕ, Zum (m * p^k) ∧ ¬ Half (m * p^k) := by
  obtain ⟨p, hb, hp⟩ := Nat.exists_infinite_primes (m + B + weight m + 1)
  have hc : ¬ p ∣ m := fun hd => by have := Nat.le_of_dvd hm hd; omega
  refine ⟨p, hp, by omega, hc, fun k => ?_⟩
  obtain ⟨hz', hf'⟩ := large_prime hm he hp hc (by omega) k
  exact ⟨hz'.mpr hz, fun h => hf (hf'.mp h)⟩

end ZTower
