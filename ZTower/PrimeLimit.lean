import ZTower.Primes
import Mathlib.Data.Nat.Factorization.Basic

namespace ZTower

private theorem sigma_power_step {a p e : ℕ} (ha : 0 < a) (hp : p.Prime) (he : e ≠ 0) :
    (p - 1) * total (a * p ^ e).divisors ≤ p * (p ^ e * total a.divisors) := by
  have hpos : 0 < p ^ e := Nat.pow_pos hp.pos
  have hpow := Nat.one_lt_pow he hp.one_lt
  have hmin : (p ^ e).minFac = p := by
    have hmem : (p ^ e).minFac ∈ (p ^ e).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hpow.ne', Nat.minFac_dvd _, hpos.ne'⟩
    rw [Nat.primeFactors_prime_pow he hp, Finset.mem_singleton] at hmem
    exact hmem
  have hc := outside_mass ha hpos
  rw [hmin, Nat.primeFactors_prime_pow he hp, Finset.card_singleton, one_mul] at hc
  have ht :
      total ((a * p ^ e).divisors \ a.divisors.image (p ^ e * ·)) +
        total (a.divisors.image (p ^ e * ·)) = total (a * p ^ e).divisors :=
    Finset.sum_sdiff (scaled_divisors_subset ha hpos)
  rw [total_scale hpos] at ht
  have hm := congrArg (p * ·) ht
  dsimp only at hm
  rw [mul_add] at hm
  rw [Nat.sub_mul, one_mul]
  omega

private theorem sigma_square_step {a p e k : ℕ} (ha : 0 < a) (hp : p.Prime)
    (he : e ≠ 0) (hk : k + 2 ≤ p) :
    k * (total (a * p ^ e).divisors) ^ 2 ≤
      (k + 2) * (p ^ e * total a.divisors) ^ 2 := by
  have hconst : k * p ^ 2 ≤ (k + 2) * (p - 1) ^ 2 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    rw [hd, show k + 2 + d - 1 = k + 1 + d by omega]
    nlinarith [Nat.zero_le (2 * k * d), Nat.zero_le (d ^ 2)]
  have hs := Nat.pow_le_pow_left (sigma_power_step ha hp he) 2
  rw [Nat.mul_pow, Nat.mul_pow p] at hs
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0 < p - 1 by omega) (n := 2))
  calc
    _ = k * ((p - 1) ^ 2 * (total (a * p ^ e).divisors) ^ 2) := by ring
    _ ≤ k * (p ^ 2 * (p ^ e * total a.divisors) ^ 2) := Nat.mul_le_mul_left _ hs
    _ = (k * p ^ 2) * (p ^ e * total a.divisors) ^ 2 := by ring
    _ ≤ (k + 2) * (p - 1) ^ 2 * (p ^ e * total a.divisors) ^ 2 :=
      Nat.mul_le_mul_right _ hconst
    _ = _ := by ring

/-- If each prime factor of b is at least k+2, the squared increase of the
abundancy index on multiplication by b admits a telescoping bound.
No coprimality of a and b is required. -/
theorem sigma_square_bound {a b k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hmin : ∀ q : ℕ, q.Prime → q ∣ b → k + 2 ≤ q) :
    k * (total (a * b).divisors) ^ 2 ≤
      (k + 2 * b.primeFactors.card) * (b * total a.divisors) ^ 2 := by
  induction b using Nat.strong_induction_on generalizing k with
  | h b ih =>
    by_cases hk : k = 0
    · simp [hk]
    by_cases h1 : b = 1
    · simp [h1]
    let p := b.minFac
    have hp : p.Prime := Nat.minFac_prime h1
    have hpb : p ∣ b := Nat.minFac_dvd _
    have hlow := hmin p hp hpb
    obtain ⟨e, c, hnc, hfac⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb.ne' p hp.ne_one
    have he : e ≠ 0 := by
      intro hz
      apply hnc
      simpa [hfac, hz] using hpb
    have hc : 0 < c := by
      by_contra! h
      have hc0 : c = 0 := by omega
      rw [hc0, mul_zero] at hfac
      omega
    have hlt : c < b := by
      calc
        c = 1 * c := (one_mul c).symm
        _ < p ^ e * c := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow he hp.one_lt) hc
        _ = b := hfac.symm
    have hnext : ∀ q : ℕ, q.Prime → q ∣ c → (k + 2) + 2 ≤ q := by
      intro q hq hqc
      have hqb : q ∣ b := dvd_trans hqc ⟨p ^ e, hfac.trans (mul_comm _ _)⟩
      have hpq : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqb
      have hne : p ≠ q := by
        intro h
        exact hnc (h ▸ hqc)
      have hpodd := hp.eq_two_or_odd
      have hqodd := hq.eq_two_or_odd
      omega
    have hcard : b.primeFactors.card = c.primeFactors.card + 1 := by
      have hnot : p ∉ c.primeFactors := fun h => hnc (Nat.dvd_of_mem_primeFactors h)
      have hp0 : 0 < p ^ e := Nat.pow_pos hp.pos
      rw [hfac, Nat.primeFactors_mul hp0.ne' hc.ne', Nat.primeFactors_prime_pow he hp]
      simp [hnot, add_comm]
    have hi := ih c hlt hc hnext
    have hstep := sigma_square_step (Nat.mul_pos ha hc) hp he hlow
    have ha' : a * b = a * c * p ^ e := by rw [hfac]; ring
    calc
      _ = k * (total (a * c * p ^ e).divisors) ^ 2 := by rw [ha']
      _ ≤ (k + 2) * (p ^ e * total (a * c).divisors) ^ 2 := hstep
      _ = (p ^ e) ^ 2 * ((k + 2) * (total (a * c).divisors) ^ 2) := by ring
      _ ≤ (p ^ e) ^ 2 * ((k + 2 + 2 * c.primeFactors.card) * (c * total a.divisors) ^ 2) :=
        Nat.mul_le_mul_left _ hi
      _ = _ := by rw [hcard, hfac]; ring

/-- Every counterexample satisfies this sharper restriction for every
positive even quasi-practical divisor a and remaining factor b. -/
theorem practical_prime_limit {a b : ℕ} (ha : 0 < a) (he : Even a)
    (hb : 0 < b) (hq : QuasiPractical a) (hz : Zum (a * b)) (hf : ¬ Half (a * b)) :
    5 * (b.minFac - 2) < 8 * b.primeFactors.card := by
  have hbasic := practical_prime_count ha he hb hq hz hf
  have hp := Nat.minFac_pos b
  by_cases hsmall : b.minFac ≤ 2
  · omega
  let k := b.minFac - 2
  have hk : 0 < k := by unfold k; omega
  have hmin : ∀ q : ℕ, q.Prime → q ∣ b → k + 2 ≤ q := by
    intro q hq' hd
    have h := Nat.minFac_le_of_dvd hq'.two_le hd
    unfold k
    omega
  have hu := sigma_square_bound ha hb hmin
  have hl := practical_divisor_bound ha he hb hq hz hf
  have hratio : 3 * (b * total a.divisors) < 2 * total (a * b).divisors := by
    have hs := hq.sigma_lower ha he
    have hc : 3 * total a.divisors < 2 * (2 * total a.divisors - a + 2) := by omega
    calc
      _ = b * (3 * total a.divisors) := by ring
      _ < b * (2 * (2 * total a.divisors - a + 2)) := Nat.mul_lt_mul_of_pos_left hc hb
      _ = 2 * (b * (2 * total a.divisors - a + 2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hl
  have hlt : 9 * k < 4 * (k + 2 * b.primeFactors.card) := by
    apply Nat.lt_of_mul_lt_mul_right (a := (b * total a.divisors) ^ 2)
    calc
      _ = k * (3 * (b * total a.divisors)) ^ 2 := by ring
      _ < k * (2 * total (a * b).divisors) ^ 2 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hratio (by decide)) hk
      _ = 4 * (k * (total (a * b).divisors) ^ 2) := by ring
      _ ≤ 4 * ((k + 2 * b.primeFactors.card) * (b * total a.divisors) ^ 2) :=
        Nat.mul_le_mul_left _ hu
      _ = _ := by ring
  change 5 * k < _
  omega

end ZTower
