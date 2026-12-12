import ZTower.Prefix

namespace ZTower

open Finset

/-- A proper-divisor subset with sum just below a/2 cannot use a/2 itself. -/
theorem QuasiPractical.sigma_lower {a : ℕ} (hq : QuasiPractical a)
    (ha : 0 < a) (he : Even a) : 2 * a ≤ total a.divisors + 1 := by
  have he' := Nat.mul_div_cancel' (even_iff_two_dvd.mp he)
  have hmem : a / 2 ∈ a.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨⟨2, by omega⟩, by omega⟩
  have hle : a / 2 ≤ total a.properDivisors :=
    Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hmem
  obtain ⟨t, ht, hval⟩ := hq (a / 2 - 1) (by omega)
  have hnot : a / 2 ∉ t := by
    intro hm
    have h : a / 2 ≤ total t :=
      Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hm
    omega
  have hsum : total (insert (a / 2) t) = a / 2 + total t :=
    Finset.sum_insert (f := fun x : ℕ => x) hnot
  have hbound := total_mono_sub (Finset.insert_subset hmem ht)
  have hs := total_proper_add ha
  omega

theorem scaled_divisors_subset {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a.divisors.image (b * ·) ⊆ (a * b).divisors := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  rw [mul_comm a b]
  exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left b (Nat.mem_divisors.mp hx).1,
    (Nat.mul_pos hb ha).ne'⟩

private theorem outside_prime {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : d ∈ (a * b).divisors \ a.divisors.image (b * ·)) :
    ∃ q ∈ b.primeFactors, q * d ∣ a * b := by
  obtain ⟨hm, hnot⟩ := Finset.mem_sdiff.mp hd
  obtain ⟨e, he⟩ := (Nat.mem_divisors.mp hm).1
  have hne : e.gcd b ≠ 1 := by
    intro hg
    have hcop : e.Coprime b := Nat.coprime_iff_gcd_eq_one.mpr hg
    have hdv : e ∣ a * b := ⟨d, he.trans (mul_comm _ _)⟩
    obtain ⟨x, hx⟩ := hcop.dvd_of_dvd_mul_right hdv
    have hepos : 0 < e := Nat.pos_of_dvd_of_pos hdv (Nat.mul_pos ha hb)
    have hxd : x ∣ a := ⟨e, hx.trans (mul_comm _ _)⟩
    apply hnot
    refine Finset.mem_image.mpr ⟨x, Nat.mem_divisors.mpr ⟨hxd, ha.ne'⟩, ?_⟩
    apply Nat.eq_of_mul_eq_mul_right hepos
    calc
      b * x * e = e * x * b := by ring
      _ = a * b := by rw [hx]
      _ = d * e := he
  obtain ⟨q, hq, hdiv⟩ := Nat.exists_prime_and_dvd hne
  have hq' := dvd_trans hdiv (Nat.gcd_dvd_left e b)
  refine ⟨q, Nat.mem_primeFactors.mpr
    ⟨hq, dvd_trans hdiv (Nat.gcd_dvd_right e b), hb.ne'⟩, ?_⟩
  rw [he, mul_comm d e]
  exact Nat.mul_dvd_mul_right hq' d

/-- A weighted covering inequality for an arbitrary factorisation. Every divisor
outside b·D(a) can be multiplied by some prime q | b and remain a divisor.
For a fixed q the images are distinct, so their total mass is at most σ(ab). -/
theorem outside_mass {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    b.minFac * total ((a * b).divisors \ a.divisors.image (b * ·)) ≤
      b.primeFactors.card * total (a * b).divisors := by
  let s := (a * b).divisors \ a.divisors.image (b * ·)
  let w := fun q d : ℕ => if q * d ∣ a * b then q * d else 0
  have hrow : ∀ q ∈ b.primeFactors, (∑ d ∈ s, w q d) ≤ total (a * b).divisors := by
    intro q hq
    have hqpos := (Nat.mem_primeFactors.mp hq).1.pos
    let t := s.filter (fun d => q * d ∣ a * b)
    have hsub : t.image (q * ·) ⊆ (a * b).divisors := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, (Nat.mul_pos ha hb).ne'⟩
    have h : (∑ d ∈ s, w q d) = total (t.image (q * ·)) := by
      rw [total_scale hqpos]
      unfold total t w
      rw [Finset.mul_sum, Finset.sum_filter]
    exact h.le.trans (total_mono_sub hsub)
  have hcol : ∀ d ∈ s, b.minFac * d ≤ ∑ q ∈ b.primeFactors, w q d := by
    intro d hd
    obtain ⟨q, hq, hqd⟩ := outside_prime ha hb hd
    obtain ⟨hp, hv, _⟩ := Nat.mem_primeFactors.mp hq
    calc
      _ ≤ q * d := Nat.mul_le_mul_right d (Nat.minFac_le_of_dvd hp.two_le hv)
      _ = w q d := (if_pos hqd).symm
      _ ≤ _ := Finset.single_le_sum (f := fun r => w r d) (fun _ _ => Nat.zero_le _) hq
  calc
    _ = ∑ d ∈ s, b.minFac * d := Finset.mul_sum ..
    _ ≤ ∑ d ∈ s, ∑ q ∈ b.primeFactors, w q d := Finset.sum_le_sum hcol
    _ = ∑ q ∈ b.primeFactors, ∑ d ∈ s, w q d := Finset.sum_comm
    _ ≤ ∑ _q ∈ b.primeFactors, total (a * b).divisors := Finset.sum_le_sum hrow
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- An abundance-sensitive lower bound on the number of distinct primes in
the remaining factor. No coprimality or ordering assumption is needed. -/
theorem practical_prime_bound {a b : ℕ} (ha : 0 < a) (he : Even a)
    (hb : 0 < b) (hq : QuasiPractical a) (hz : Zum (a * b)) (hf : ¬ Half (a * b)) :
    b.minFac * (total a.divisors - a + 2) ≤
      b.primeFactors.card * (2 * total a.divisors - a + 2) := by
  have hcov := outside_mass ha hb
  have htotal :
      total ((a * b).divisors \ a.divisors.image (b * ·)) +
        total (a.divisors.image (b * ·)) = total (a * b).divisors :=
    Finset.sum_sdiff (scaled_divisors_subset ha hb)
  rw [total_scale hb] at htotal
  have hlow := practical_divisor_bound ha he hb hq hz hf
  have hsum := total_proper_add ha
  let d := total a.divisors - a + 2
  let k := 2 * total a.divisors - a + 2
  have hk : k = total a.divisors + d := by unfold k d; omega
  let u := total ((a * b).divisors \ a.divisors.image (b * ·))
  let v := total (a * b).divisors
  have hv : 0 < v := by
    unfold v
    have hp := Nat.mul_pos ha hb
    rw [← total_proper_add hp]
    exact Nat.add_pos_right _ hp
  have hscale : d * v ≤ k * u := by
    have hlow' : b * k ≤ v := hlow
    have hv' : u + b * total a.divisors = v := htotal
    calc
      d * v = (k * v) - (total a.divisors * v) := by
        rw [hk, add_mul (total a.divisors) d v, Nat.add_sub_cancel_left]
      _ ≤ k * v - total a.divisors * (b * k) :=
        Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hlow') _
      _ = k * u := by
        rw [← hv', mul_add, show total a.divisors * (b * k) = k * (b * total a.divisors)
          by ring, Nat.add_sub_cancel]
  apply Nat.le_of_mul_le_mul_right _ hv
  calc
    b.minFac * d * v = b.minFac * (d * v) := by ring
    _ ≤ b.minFac * (k * u) := Nat.mul_le_mul_left _ hscale
    _ = k * (b.minFac * u) := by ring
    _ ≤ k * (b.primeFactors.card * v) := Nat.mul_le_mul_left _ hcov
    _ = b.primeFactors.card * k * v := by ring

/-- If ab is a counterexample and a is an even quasi-practical divisor,
then the least prime factor of b is smaller than three times ω(b).
The convention `Nat.minFac 1 = 1` also rules out b = 1. -/
theorem practical_prime_count {a b : ℕ} (ha : 0 < a) (he : Even a)
    (hb : 0 < b) (hq : QuasiPractical a) (hz : Zum (a * b)) (hf : ¬ Half (a * b)) :
    b.minFac < 3 * b.primeFactors.card := by
  have hl := hq.sigma_lower ha he
  have hs := total_proper_add ha
  have hk := practical_prime_bound ha he hb hq hz hf
  have hstrict : 2 * total a.divisors - a + 2 <
      3 * (total a.divisors - a + 2) := by omega
  have hpos := Nat.minFac_pos b
  apply Nat.lt_of_mul_lt_mul_right (a := 2 * total a.divisors - a + 2)
  calc
    _ < b.minFac * (3 * (total a.divisors - a + 2)) :=
      Nat.mul_lt_mul_of_pos_left hstrict hpos
    _ = 3 * (b.minFac * (total a.divisors - a + 2)) := by ring
    _ ≤ 3 * (b.primeFactors.card * (2 * total a.divisors - a + 2)) :=
      Nat.mul_le_mul_left _ hk
    _ = _ := by ring

end ZTower
