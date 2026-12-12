import ZTower.Window
import ZTower.Prefix

/-! Exact criteria that use only subset sums at the base. -/
namespace ZTower

variable {m p t : ℕ}

def Realized (m y : ℕ) : Prop := ∃ s ⊆ m.divisors, total s = y

/-- Only the primes below the three-state window need an extra hypothesis.
The first condition is a single balance or near-balance on the proper divisors. -/
theorem central_criterion (hm : 0 < m) (he : Even m)
    (near : Diff m.properDivisors ((total m.divisors % 2 : ℕ) : ℤ))
    (hp : p.Prime) (hc : ¬ p ∣ m)
    (small : Odd (total m.divisors) → 3*p - 3 < total m.divisors → Diff m.divisors p)
    (k : ℕ) :
    let ok := Even (total m.divisors) ∨ Odd k ∧ Diff m.divisors p
    (Zum (m * p^k) ↔ ok) ∧ (Half (m * p^k) ↔ ok) := by
  have ho := hp.odd_of_ne_two (fun eq => hc (eq.symm ▸ even_iff_two_dvd.mp he))
  have liftH : Half (m * p^k) → Zum (m * p^k) :=
    half_zum (Nat.mul_pos hm (pow_pos hp.pos _)) (he.mul_right _)
  by_cases e : Even (total m.divisors)
  · rw [Nat.even_iff.mp e, Nat.cast_zero] at near
    have all (i : ℕ) : Diff (layer true (m * p^i)) 0 := by
      induction i with
      | zero => rw [pow_zero, mul_one]; exact near
      | succ i ih =>
        exact (diff_step hm hp hc true i 0).mpr ⟨0,0,half_zum hm he near, ih, by ring⟩
    exact ⟨⟨fun _ => Or.inl e, fun _ => liftH (all k)⟩,
      ⟨fun _ => Or.inl e, fun _ => all k⟩⟩
  have hs := Nat.not_even_iff_odd.mp e
  rw [Nat.odd_iff.mp hs, Nat.cast_one] at near
  have nec (hz : Zum (m * p^k)) : Odd k ∧ Diff m.divisors p := by
    rcases le_or_gt (total m.divisors) (3*p - 3) with hw | hw
    · obtain ⟨a,b,_⟩ := (zum_window hm he hp ho hc hs hw).mp hz
      exact ⟨a,b⟩
    · have par := tower_parity hm hp ho hc k
      rw [Nat.odd_iff.mp hs, one_mul] at par
      obtain ⟨_, _, h⟩ := hz
      exact ⟨Nat.odd_iff.mpr (by omega), small hs hw⟩
  have suff (h : Even (total m.divisors) ∨ Odd k ∧ Diff m.divisors p) :
      Half (m * p^k) := by
    obtain ⟨hk, hd⟩ := h.resolve_left e
    exact repeat_pair hm he hp hc true k hk hd near
  exact ⟨⟨fun z => Or.inr (nec z), liftH ∘ suff⟩, ⟨fun h => Or.inr (nec (liftH h)), suff⟩⟩

/-- A central interval of full-divisor sums supplies both hypotheses.
The upper bound on the divisor sum makes the needed central proper sum
strictly smaller than m, so no representation of it can use m. -/
theorem interval_criterion (hm : 0 < m) (he : Even m)
    (low : 2*t + m ≤ total m.divisors)
    (high : total m.divisors < 3*m)
    (cover : ∀ y, t ≤ y → 2*y ≤ total m.divisors → Realized m y)
    (hp : p.Prime) (hc : ¬ p ∣ m) (k : ℕ) :
    let ok := Even (total m.divisors) ∨ Odd k ∧ Diff m.divisors p
    (Zum (m * p^k) ↔ ok) ∧ (Half (m * p^k) ↔ ok) := by
  apply central_criterion hm he _ hp hc _ k
  · have eq := total_proper_add hm
    obtain ⟨s, sub, val⟩ := cover (total m.properDivisors / 2) (by omega) (by omega)
    have lt : total s < m := by omega
    have hm2 := Nat.even_iff.mp he
    refine ⟨s, ?_, by omega⟩
    intro x hx
    have hl : x ≤ total s :=
      Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hx
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors (sub hx), hl.trans_lt lt⟩
  · intro hs hsmall
    have po := Nat.odd_iff.mp (hp.odd_of_ne_two
      (fun eq => hc (eq.symm ▸ even_iff_two_dvd.mp he)))
    have so := Nat.odd_iff.mp hs
    have pp := hp.one_lt
    obtain ⟨s, sub, val⟩ := cover ((total m.divisors - p)/2) (by omega) (by omega)
    exact ⟨s, sub, by omega⟩

/-- A single lower-half hole h translates to exactly one exclusion p+2h=S. -/
theorem single_hole {h : ℕ} (hm : 0 < m) (he : Even m)
    (low : 2*(h+1) + m ≤ total m.divisors)
    (high : total m.divisors < 3*m)
    (hole : ∀ y, 2*y ≤ total m.divisors → (Realized m y ↔ y ≠ h))
    (hp : p.Prime) (hc : ¬ p ∣ m) (k : ℕ) :
    let ok := Even (total m.divisors) ∨
      Odd k ∧ p ≤ total m.divisors ∧ p + 2*h ≠ total m.divisors
    (Zum (m * p^k) ↔ ok) ∧ (Half (m * p^k) ↔ ok) := by
  have result := interval_criterion hm he low high
    (fun y hy hy' => (hole y hy').mpr (by omega)) hp hc k
  have iff' : (Even (total m.divisors) ∨ Odd k ∧ Diff m.divisors p) ↔
      (Even (total m.divisors) ∨ Odd k ∧ p ≤ total m.divisors ∧ p + 2*h ≠ total m.divisors) := by
    by_cases e : Even (total m.divisors)
    · exact ⟨fun _ => Or.inl e, fun _ => Or.inl e⟩
    apply or_congr Iff.rfl
    apply and_congr Iff.rfl
    have po := Nat.odd_iff.mp (hp.odd_of_ne_two
      (fun eq => hc (eq.symm ▸ even_iff_two_dvd.mp he)))
    have so := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp e)
    constructor
    · rintro ⟨s, sub, val⟩
      have := (hole (total s) (by omega)).mp ⟨s,sub,rfl⟩
      omega
    · rintro ⟨hle, hne⟩
      obtain ⟨s, sub, val⟩ := (hole ((total m.divisors - p)/2) (by omega)).mpr (by omega)
      exact ⟨s,sub,by omega⟩
  exact ⟨result.1.trans iff', result.2.trans iff'⟩

end ZTower
