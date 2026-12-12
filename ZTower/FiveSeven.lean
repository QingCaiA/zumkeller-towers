import ZTower.Center

/-!
For 2 times positive powers of 5 and 7 the subset sums omit just two
values, symmetric about the midpoint. We track the omissions through
arbitrary increases of either exponent.
-/

namespace ZTower.FiveSeven
open Finset

/-- The two excluded values are 4 and the total minus 4. -/
def TwoHoles (s : Finset ℕ) : Prop :=
  ∀ y : ℕ, (∃ t ⊆ s, total t = y) ↔ y ≤ total s ∧ y ≠ 4 ∧ y + 4 ≠ total s

private theorem add_coin {s : Finset ℕ} {d : ℕ} (h : TwoHoles s)
    (hd : d ∉ s) (lo : 5 ≤ d) (hi : d + 4 ≤ total s) (gap : d + 8 ≠ total s) :
    TwoHoles (insert d s) := by
  have hs : total (insert d s) = d + total s := sum_insert hd
  intro y
  rw [hs]
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases hd' : d ∈ t
    · have hsub : t.erase d ⊆ s := by
        intro i hi'
        obtain ⟨hne, hin⟩ := mem_erase.mp hi'
        exact (mem_insert.mp (ht hin)).resolve_left hne
      have hval := (h _).mp ⟨_, hsub, rfl⟩
      have ht' : total (t.erase d) + d = total t := sum_erase_add _ (fun x => x) hd'
      omega
    · have hsub : t ⊆ s := by
        intro i hi'
        exact (mem_insert.mp (ht hi')).resolve_left (by rintro rfl; contradiction)
      have hval := (h _).mp ⟨_, hsub, rfl⟩
      omega
  · rintro ⟨hy, hn, hn'⟩
    by_cases htake : y ≤ total s ∧ y + 4 ≠ total s
    · obtain ⟨t, ht, hval⟩ := (h y).mpr ⟨htake.1, hn, htake.2⟩
      exact ⟨_, ht.trans (subset_insert _ _), hval⟩
    · obtain ⟨t, ht, hval⟩ := (h (y - d)).mpr (by omega)
      have hdt : d ∉ t := fun hd' => hd (ht hd')
      have ht' : total (insert d t) = d + total t := sum_insert hdt
      exact ⟨_, insert_subset_insert d ht, by rw [ht']; omega⟩

private theorem extend_coins {s u : Finset ℕ} (h : TwoHoles s) (hsub : s ⊆ u)
    (hr : ∀ d ∈ u, d ∉ s → 5 ≤ d ∧ d + 9 ≤ total s) : TwoHoles u := by
  suffices ∀ t ⊆ u \ s, TwoHoles (t ∪ s) by
    simpa only [sdiff_union_of_subset hsub] using this (u \ s) (Subset.refl _)
  intro t
  induction t using Finset.induction_on with
  | empty => intro _; simpa
  | insert d t hn ih =>
    intro hd
    obtain ⟨hdu, hds⟩ := mem_sdiff.mp (hd (mem_insert_self d t))
    obtain ⟨lo, hi⟩ := hr d hdu hds
    have ht := total_mono_sub (show s ⊆ t ∪ s from subset_union_right)
    rw [insert_union]
    exact add_coin (ih ((subset_insert d t).trans hd)) (by simp [hn,hds])
      lo (by omega) (by omega)

private theorem small : TwoHoles {1, 2, 5, 7} := by
  let s : Finset ℕ := {1, 2, 5, 7}
  have hcheck : ∀ i : Fin 16, (∃ t ∈ s.powerset, total t = i.val) ↔
      i.val ≤ total s ∧ i.val ≠ 4 ∧ i.val + 4 ≠ total s := by
    unfold s
    decide
  change TwoHoles s
  intro y
  by_cases hy : y < 16
  · simpa only [mem_powerset] using hcheck ⟨y, hy⟩
  · have hs : total s = 15 := by unfold s; decide
    constructor
    · rintro ⟨t, ht, rfl⟩
      have := total_mono_sub ht
      omega
    · omega

private theorem seventy :
    TwoHoles (70 : ℕ).properDivisors ∧ TwoHoles (70 : ℕ).divisors ∧
    total (70 : ℕ).divisors = 144 := by
  have h₁ := add_coin (d := 10) small (by decide) (by decide) (by decide) (by decide)
  have h₂ := add_coin (d := 14) h₁ (by decide) (by decide) (by decide) (by decide)
  have h₃ := add_coin (d := 35) h₂ (by decide) (by decide) (by decide) (by decide)
  have h₄ := add_coin (d := 70) h₃ (by decide) (by decide) (by decide) (by decide)
  rw [show (70 : ℕ).properDivisors = {35,14,10,1,2,5,7} by decide,
      show (70 : ℕ).divisors = {70,35,14,10,1,2,5,7} by decide]
  exact ⟨h₃, h₄, by decide⟩

private structure Good (m : ℕ) : Prop where
  size : 70 ≤ m
  ev : 2 ∣ m
  no3 : ¬ 3 ∣ m
  no4 : ¬ 4 ∣ m
  abundant : 2 * m + 4 ≤ total m.divisors
  proper : TwoHoles m.properDivisors
  full : TwoHoles m.divisors

private theorem Good.step {m p : ℕ} (h : Good m) (hp : p = 5 ∨ p = 7) :
    Good (m * p) := by
  have hm := h.size
  have hA := h.abundant
  have pp : p.Prime := by rcases hp with rfl | rfl <;> decide
  have hp5 : 5 ≤ p := by omega
  have hp0 := pp.pos
  have hm0 : 0 < m := by omega
  have hmp := Nat.mul_pos hm0 hp0
  have hscale : 5 * m ≤ m * p ∧ m * p ≤ 7 * m := by
    rcases hp with rfl | rfl <;> omega
  have h2 : 2 ∣ m * p := dvd_mul_of_dvd_left h.ev _
  have h3 : ¬ 3 ∣ m * p := by
    have hcop : Nat.Coprime 3 p := by rcases hp with rfl | rfl <;> decide
    exact fun hd => h.no3 (hcop.dvd_of_dvd_mul_right hd)
  have h4 : ¬ 4 ∣ m * p := by
    have hcop : Nat.Coprime 4 p := by rcases hp with rfl | rfl <;> decide
    exact fun hd => h.no4 (hcop.dvd_of_dvd_mul_right hd)
  have hbig : 2 * (m * p) + 20 ≤ total (m * p).divisors := by
    have hs : m.divisors.image (p * ·) ⊆ (m * p).divisors := by
      intro d hd
      obtain ⟨e, he, rfl⟩ := mem_image.mp hd
      rw [mul_comm m p]
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left p (Nat.dvd_of_mem_divisors he),
        (Nat.mul_pos hp0 hm0).ne'⟩
    have ht := total_mono_sub hs
    rw [total_scale hp0] at ht
    rcases hp with rfl | rfl <;> omega
  let u := (m * p).properDivisors.erase (m * p / 2)
  have hhalf := Nat.mul_div_cancel' h2
  have hmem : m * p / 2 ∈ (m * p).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨⟨2, (Nat.div_mul_cancel h2).symm⟩, by omega⟩
  have hsub : m.divisors ⊆ u := by
    intro d hd
    have hd' := Nat.dvd_of_mem_divisors hd
    have hle := Nat.le_of_dvd hm0 hd'
    exact mem_erase.mpr ⟨by omega, Nat.mem_properDivisors.mpr
      ⟨hd'.trans (Nat.dvd_mul_right m p), by omega⟩⟩
  have hu : TwoHoles u := by
    refine extend_coins h.full hsub ?_
    intro d hd hnot
    obtain ⟨hne, hd'⟩ := mem_erase.mp hd
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd'
    have hpd : p ∣ d := by
      by_contra hnd
      have hcop := (pp.coprime_iff_not_dvd.mpr hnd).symm
      exact hnot (Nat.mem_divisors.mpr ⟨hcop.dvd_of_dvd_mul_right hdvd, hm0.ne'⟩)
    have hd0 := Nat.pos_of_dvd_of_pos hdvd hmp
    refine ⟨hp5.trans (Nat.le_of_dvd hd0 hpd), ?_⟩
    obtain ⟨r, hr⟩ := hdvd
    have hr5 : 5 ≤ r := by
      have hrn : r ∣ m * p := ⟨d, by rw [hr, mul_comm]⟩
      have hne3 : r ≠ 3 := by rintro rfl; contradiction
      have hne4 : r ≠ 4 := by rintro rfl; contradiction
      have hne0 : r ≠ 0 := by rintro rfl; simp at hr; omega
      have hne1 : r ≠ 1 := by rintro rfl; simp at hr; omega
      have hne2 : r ≠ 2 := by rintro rfl; omega
      omega
    have hbound := Nat.mul_le_mul_left d hr5
    omega
  have ht := total_proper_add hmp
  have ht' : total u + m * p / 2 = total (m * p).properDivisors :=
    sum_erase_add _ (fun i => i) hmem
  have hproper : TwoHoles (m * p).properDivisors := by
    have hstep := add_coin hu (d := m * p / 2) (by simp [u]) (by omega)
      (by omega) (by omega)
    simpa only [u, insert_erase hmem] using hstep
  refine ⟨by omega, h2, h3, h4, by omega, hproper, ?_⟩
  rw [← Nat.insert_self_properDivisors hmp.ne']
  exact add_coin hproper Nat.properDivisors.not_self_mem (by omega) (by omega) (by omega)

/-- Shifted exponents ensure both odd primes occur. -/
noncomputable def base (a b : ℕ) := 2 * 5^(a+1) * 7^(b+1)

private theorem good (a b : ℕ) : Good (base a b) := by
  have h₀ : Good 70 := ⟨by decide, by decide, by decide, by decide,
    by rw [seventy.2.2], seventy.1, seventy.2.1⟩
  induction b with
  | zero =>
    induction a with
    | zero => exact h₀
    | succ a ih =>
      rw [show base (a+1) 0 = base a 0 * 5 by unfold base; ring]
      exact ih.step (Or.inl rfl)
  | succ b ih =>
    rw [show base a (b+1) = base a b * 7 by unfold base; ring]
    exact ih.step (Or.inr rfl)

theorem spectrum (a b : ℕ) :
    TwoHoles (base a b).properDivisors ∧ TwoHoles (base a b).divisors :=
  ⟨(good a b).proper, (good a b).full⟩

/-- The divisor sum is odd exactly when both actual odd-prime exponents are even. -/
theorem odd_sum (a b : ℕ) :
    Odd (total (base a b).divisors) ↔ Odd a ∧ Odd b := by
  have hcop : ¬ 7 ∣ 2 * 5^(a+1) :=
    Nat.prime_seven.coprime_iff_not_dvd.mp
      ((show Nat.Coprime 7 2 by decide).mul_right
        ((show Nat.Coprime 7 5 by decide).pow_right _))
  unfold base
  rw [Nat.odd_iff, tower_parity (Nat.mul_pos (by decide) (pow_pos (by decide) _))
    Nat.prime_seven (by decide) hcop, tower_parity (by decide) Nat.prime_five
    (by decide) (by decide), show total (2 : ℕ).divisors = 3 by decide,
    Nat.odd_iff, Nat.odd_iff]
  rcases (show (a+1+1) % 2 = 0 ∨ (a+1+1) % 2 = 1 by omega) with he | he <;>
    rw [he] <;> simp <;> omega

private theorem near_center {s : Finset ℕ} (h : TwoHoles s) (hs : 20 ≤ total s)
    {x : ℕ} (he : total s % 2 = x) : Diff s x := by
  obtain ⟨t, ht, hv⟩ := (h (total s / 2)).mpr (by omega)
  exact ⟨t, ht, by omega⟩

private theorem odd_diff {s : Finset ℕ} {p : ℕ} (h : TwoHoles s)
    (hs : Odd (total s)) (hbig : 20 ≤ total s) (ho : Odd p) :
    Diff s p ↔ p ≤ total s ∧ p + 8 ≠ total s := by
  rw [Nat.odd_iff] at hs ho
  constructor
  · rintro ⟨t, ht, hz⟩
    have := (h _).mp ⟨t, ht, rfl⟩
    omega
  · intro hp
    obtain ⟨t, ht, hev⟩ := (h ((total s - p) / 2)).mpr (by omega)
    exact ⟨t, ht, by omega⟩

/-- Exact criterion for both kinds of partitions, with any new prime
and any nonnegative tower height. -/
theorem tower (a b k : ℕ) {p : ℕ} (hp : p.Prime) (hc : ¬ p ∣ base a b) :
    let m := base a b
    let ok := Even (total m.divisors) ∨
      (Odd k ∧ p ≤ total m.divisors ∧ p + 8 ≠ total m.divisors)
    (Zum (m * p^k) ↔ ok) ∧ (Half (m * p^k) ↔ ok) := by
  let m := base a b
  have h : Good m := good a b
  have hm := h.size
  have hab := h.abundant
  have hm0 : 0 < m := by omega
  have he := even_iff_two_dvd.mpr h.ev
  have ho := hp.odd_of_ne_two (fun e => hc (e.symm ▸ h.ev))
  have hs := total_proper_add hm0
  have hme := Nat.even_iff.mp he
  have hn : Diff m.properDivisors ((total m.divisors % 2 : ℕ) : ℤ) :=
    near_center h.proper (by omega) (by omega)
  have small (odd : Odd (total m.divisors)) (hw : 3*p - 3 < total m.divisors) :
      Diff m.divisors p :=
    (odd_diff h.full odd (by omega) ho).mpr (by omega)
  have result := central_criterion hm0 he hn hp hc small k
  by_cases e : Even (total m.divisors)
  · exact ⟨⟨fun _ => Or.inl e, fun _ => result.1.mpr (Or.inl e)⟩,
      ⟨fun _ => Or.inl e, fun _ => result.2.mpr (Or.inl e)⟩⟩
  have d := odd_diff h.full (Nat.not_even_iff_odd.mp e) (by omega) ho
  have eqv := or_congr (Iff.rfl (a := Even (total m.divisors)))
    (and_congr (Iff.rfl (a := Odd k)) d)
  exact ⟨result.1.trans eqv, result.2.trans eqv⟩

/-- Optimal range for the local exchange, including the first failing input. -/
theorem raises_iff (a b l : ℕ) :
    let m := base a b
    Raises m l ↔ l ≤ total m.properDivisors - m / 2 - 4 := by
  let m := base a b
  have h : Good m := good a b
  have hm := h.size
  have hab := h.abundant
  have hsum := total_proper_add (show 0 < m by omega)
  let r := total m.properDivisors - m / 2 - 4
  change Raises m l ↔ l ≤ r
  constructor
  · intro hr
    by_contra hlt
    obtain ⟨t, ht, hval⟩ := (h.proper r).mpr (by unfold r; omega)
    obtain ⟨u, hu, hval'⟩ := hr t ht (by omega)
    have hgap := (h.proper _).mp ⟨_, hu, hval'⟩
    unfold r at hval
    omega
  · intro hl t _ ht
    exact (h.proper _).mpr (by unfold r at hl; omega)

/-- A counterexample divisible by the base has this abundance lower bound,
even when the remaining factor is not coprime to the base. -/
theorem counter_bound (a b : ℕ) {c : ℕ} (hc : 0 < c)
    (hz : Zum (base a b * c)) (hf : ¬ Half (base a b * c)) :
    c * (2 * total (base a b).divisors - base a b - 8) ≤
      total (base a b * c).divisors := by
  let m := base a b
  have h : Good m := good a b
  have hm := h.size
  have hab := h.abundant
  have hm0 : 0 < m := by omega
  have hsum := total_proper_add hm0
  have he := Nat.mul_div_cancel' h.ev
  let r := total m.properDivisors - m / 2 - 4
  have hr : Raises m r := (raises_iff a b r).mpr le_rfl
  have hb := counter_bound_of_raises hm0 (even_iff_two_dvd.mpr h.ev) hc hr hz hf
  have hmul : 2 * total m.divisors - m - 8 = 2 * (m + r) := by unfold r; omega
  change c * (2 * total m.divisors - m - 8) ≤ _
  rw [hmul, ← mul_assoc, mul_comm c 2]
  exact hb

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The missing value of the signed excess can itself be a prime below
the divisor sum. Trial division only has to reach the square root. -/
theorem missing_prime (k : ℕ) :
    (133543 : ℕ).Prime ∧ ¬ (133543 : ℕ) ∣ 61250 ∧
    total (61250 : ℕ).divisors = 133551 ∧
    ¬ Zum (61250 * 133543^k) ∧ ¬ Half (61250 * 133543^k) := by
  rw [show (61250 : ℕ) = base 3 1 by unfold base; decide]
  have hp : (133543 : ℕ).Prime := by
    refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
    have hd : ∀ i : Fin 366, 2 ≤ i.val → ¬ i.val ∣ 133543 := by decide
    intro d hd2 hm
    have ht : Nat.sqrt 133543 < 366 := Nat.sqrt_lt.mpr (by decide)
    exact hd ⟨d, by omega⟩ hd2
  have hs : total (base 3 1).divisors = 133551 := by
    have h₇ := total_factor (m := 2 * 5^(3+1)) (by decide) Nat.prime_seven (by decide)
    have h₅ := total_factor (m := 2) (by decide) Nat.prime_five (by decide)
    unfold base
    refine (h₇ 1).trans ?_
    have h₂ : total (2 * 5^(3+1)).divisors = 2343 := by
      refine (h₅ 3).trans ?_
      rw [h₅ 2, h₅ 1, h₅ 0, pow_zero, mul_one]
      decide
    rw [h₂, h₇ 0, pow_zero, mul_one, h₂]
  have hc : ¬ (133543 : ℕ) ∣ base 3 1 := by unfold base; decide
  obtain ⟨hz, hh⟩ := tower 3 1 k hp hc
  rw [hs, Nat.even_iff] at hz hh
  refine ⟨hp, hc, hs, fun h => ?_, fun h => ?_⟩
  · have := hz.mp h
    omega
  · have := hh.mp h
    omega

end ZTower.FiveSeven
