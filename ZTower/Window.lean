import ZTower.Blocks
import ZTower.Signs
import ZTower.Transfer

/-! Odd divisor sums below three times the tower prime minus two. -/

namespace ZTower

variable {m p k : ℕ}

private theorem small_carry (hp : p.Prime) (hw : total m.divisors ≤ 3 * p - 3)
    {x y z : ℤ} (hx : Diff m.divisors x) (hz : -2 ≤ z ∧ z ≤ 2)
    (h : z = x + p * y) : -2 ≤ y ∧ y ≤ 2 := by
  have bounds := diff_bounds hx
  have hpos : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have width : (total m.divisors : ℤ) ≤ 3 * p - 3 := by omega
  constructor
  · by_contra hbad
    have hy : y ≤ -3 := by omega
    linarith [mul_le_mul_of_nonneg_left hy hpos.le]
  · by_contra hbad
    have hy : 3 ≤ y := by omega
    linarith [mul_le_mul_of_nonneg_left hy hpos.le]

private theorem layer_transfer {b : Bool} {z : ℤ} (hm : 0 < m) (he : Even m)
    (h : Diff (layer b m) z) : Diff m.divisors z := by
  cases b
  · exact h
  · exact diff_transfer hm he h

private theorem carry_parity (ho : Odd p) (hs : Odd (total m.divisors))
    {x y z : ℤ} (hx : Diff m.divisors x) (h : z = x + p * y) :
    z % 2 + y % 2 = 1 := by
  obtain ⟨s, hs'⟩ := ho
  obtain ⟨t, _, ht⟩ := hx
  obtain ⟨r, hr⟩ := hs
  have hp' : (p : ℤ) = 2 * s + 1 := by omega
  have eq : z = x + y + 2 * (s * y) := by rw [h, hp']; ring
  omega

/-- Every carry has absolute value at most two, and each move changes its parity.
The last carry is odd and can therefore only be one or minus one. -/
private theorem terminal (hm : 0 < m) (he : Even m) (hp : p.Prime)
    (ho : Odd p) (hc : ¬ p ∣ m) (hs : Odd (total m.divisors))
    (hw : total m.divisors ≤ 3 * p - 3) (b : Bool) (k : ℕ) {z : ℤ}
    (hz : -2 ≤ z ∧ z ≤ 2) (h : Diff (layer b (m * p^k)) z) :
    z % 2 + (k : ℤ) % 2 = 1 ∧ Diff (layer b m) 1 := by
  induction k generalizing z with
  | zero =>
    rw [pow_zero, mul_one] at h
    obtain ⟨t, _, ht⟩ := layer_transfer hm he h
    obtain ⟨r, hr⟩ := hs
    refine ⟨by omega, ?_⟩
    rcases (show z = -1 ∨ z = 1 by omega) with rfl | rfl
    · exact diff_flip.mp h
    · exact h
  | succ k ih =>
    obtain ⟨x, y, hx, hy, eq⟩ := (diff_step hm hp hc b k z).mp h
    have hp' := carry_parity ho hs hx eq
    obtain ⟨par, hd⟩ := ih (small_carry hp hw hx hz eq) hy
    exact ⟨by omega, hd⟩

theorem repeat_pair (hm : 0 < m) (he : Even m) (hp : p.Prime)
    (hc : ¬ p ∣ m) (b : Bool) (k : ℕ) (hk : Odd k)
    (hx : Diff m.divisors p) (hy : Diff (layer b m) 1) :
    Diff (layer b (m * p^k)) 0 := by
  induction k using Nat.twoStepInduction with
  | zero => rw [Nat.odd_iff] at hk; omega
  | one =>
    rw [diff_step hm hp hc b 0, pow_zero, mul_one]
    exact ⟨_, _, diff_neg hx, hy, by ring⟩
  | more k ih _ =>
    rw [diff_step hm hp hc b (k+1)]
    refine ⟨_, 1, diff_neg hx, ?_, by ring⟩
    rw [diff_step hm hp hc b k]
    have hk' : Odd k := by rw [Nat.odd_iff] at hk ⊢; omega
    exact ⟨_, _, layer_transfer hm he hy, ih hk', by ring⟩

private theorem layer_window (hm : 0 < m) (he : Even m) (hp : p.Prime)
    (ho : Odd p) (hc : ¬ p ∣ m) (hs : Odd (total m.divisors))
    (hw : total m.divisors ≤ 3 * p - 3) (b : Bool) (k : ℕ) :
    Diff (layer b (m * p^k)) 0 ↔
      Odd k ∧ Diff m.divisors p ∧ Diff (layer b m) 1 := by
  constructor
  · intro h
    obtain ⟨par, hd⟩ := terminal hm he hp ho hc hs hw b k (by constructor <;> decide) h
    refine ⟨Nat.odd_iff.mpr (by omega), ?_, hd⟩
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨x, y, hx, _, eq⟩ := (diff_step hm hp hc b k 0).mp h
      have bound := small_carry hp hw hx (by constructor <;> decide) eq
      have hy := carry_parity ho hs hx eq
      rcases (show y = -1 ∨ y = 1 by omega) with rfl | rfl
      · rw [mul_neg_one] at eq
        rwa [show (p : ℤ) = x by omega]
      · rw [mul_one] at eq
        rw [show x = -(p : ℤ) by omega] at hx
        exact diff_flip.mp hx
  · rintro ⟨hk, hx, hy⟩
    exact repeat_pair hm he hp hc b k hk hx hy

/-- For an odd divisor sum in the given range, the two endpoint conditions
are necessary and sufficient at every odd exponent. -/
theorem zum_window (hm : 0 < m) (he : Even m) (hp : p.Prime) (ho : Odd p)
    (hc : ¬ p ∣ m) (hs : Odd (total m.divisors)) (hw : total m.divisors ≤ 3 * p - 3) :
    Zum (m * p^k) ↔ Odd k ∧ Diff m.divisors p ∧ Diff m.divisors 1 :=
  layer_window hm he hp ho hc hs hw false k

/-- The last step of a half-Zumkeller partition uses the proper divisor set. -/
theorem half_window (hm : 0 < m) (he : Even m) (hp : p.Prime) (ho : Odd p)
    (hc : ¬ p ∣ m) (hs : Odd (total m.divisors)) (hw : total m.divisors ≤ 3 * p - 3) :
    Half (m * p^k) ↔ Odd k ∧ Diff m.divisors p ∧ Diff m.properDivisors 1 :=
  layer_window hm he hp ho hc hs hw true k

theorem total_factor {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hc : ¬ p ∣ m) (k : ℕ) :
    total (m * p^(k+1)).divisors =
      total m.divisors + p * total (m * p^k).divisors := by
  change total (layer false (m * p^(k+1))) = _
  rw [layer_split hm hp false k, blocks_total hp.pos (blocks_disjoint hc _)]
  rfl

theorem tower_parity {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (ho : Odd p) (hc : ¬ p ∣ m) (k : ℕ) :
    total (m * p^k).divisors % 2 = total m.divisors % 2 * ((k + 1) % 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [total_factor hm hp hc, Nat.add_mod, Nat.mul_mod p, Nat.odd_iff.mp ho, one_mul, ih]
    rcases (show total m.divisors % 2 = 0 ∨ total m.divisors % 2 = 1 by omega)
      with he | he <;> rw [he] <;> simp
    omega

end ZTower
