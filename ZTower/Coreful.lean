import ZTower.Prefix
import ZTower.Transfer
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite

/-!
OEIS A339979, conjecture of Ivan N. Ianakiev dated 1 June 2026.
The full-divisor reduction was already recorded there by Amiram Eldar
on 1 December 2025. We apply the same scaling to proper coreful divisors.
-/

namespace ZTower.Coreful

open Finset

/-- A coreful divisor has exactly the prime support of the original number. -/
noncomputable def core (n : ℕ) : Finset ℕ := n.divisors.filter (fun d => d.primeFactors = n.primeFactors)

noncomputable def proper (n : ℕ) : Finset ℕ :=
  n.properDivisors.filter (fun d => d.primeFactors = n.primeFactors)

/-- Positive common sum requires both parts to be nonempty. -/
def splitEqual (s : Finset ℕ) : Prop :=
  ∃ t ⊆ s, 0 < total t ∧ total t = total (s \ t)

def Z (n : ℕ) : Prop := splitEqual (core n)

def H (n : ℕ) : Prop := splitEqual (proper n)

noncomputable def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

noncomputable def quotient (n : ℕ) : ℕ := n / rad n

variable {n m p : ℕ}

private theorem rad_pos (hn : 0 < n) : 0 < rad n :=
  Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd n) hn

private theorem decomposition (n : ℕ) : rad n * quotient n = n :=
  Nat.mul_div_cancel' (Nat.prod_primeFactors_dvd n)

private theorem quotient_pos (hn : 0 < n) : 0 < quotient n :=
  Nat.pos_of_dvd_of_pos ⟨rad n, by rw [mul_comm, decomposition]⟩ hn

private theorem support {d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    d.primeFactors = n.primeFactors ↔ rad n ∣ d := by
  constructor
  · intro h
    unfold rad
    rw [← h]
    exact Nat.prod_primeFactors_dvd d
  · intro h
    refine Finset.Subset.antisymm (Nat.primeFactors_mono hd hn.ne') ?_
    intro p hp
    have hpr : p ∣ rad n := Finset.dvd_prod_of_mem (fun i => i) hp
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, hpr.trans h,
      (Nat.pos_of_dvd_of_pos hd hn).ne'⟩

private theorem scaled (hn : 0 < n) (b : Bool) :
    (layer b n).filter (fun d => d.primeFactors = n.primeFactors) =
      (layer b (quotient n)).image (rad n * ·) := by
  have hr := rad_pos hn
  have mem {a d : ℕ} (ha : 0 < a) :
      d ∈ layer b a ↔ d ∣ a ∧ (b = true → d < a) := by
    cases b <;> simp [layer, Nat.mem_properDivisors, Nat.mem_divisors, ha.ne']
  ext d
  rw [Finset.mem_filter, mem hn, Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, hl⟩, he⟩
    obtain ⟨u, rfl⟩ := (support hn hd).mp he
    refine ⟨u, (mem (quotient_pos hn)).mpr ⟨?_, fun h => ?_⟩, rfl⟩
    · apply (Nat.mul_dvd_mul_iff_left hr).mp
      rwa [decomposition]
    · apply (Nat.mul_lt_mul_left hr).mp
      rw [decomposition]
      exact hl h
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨hd, hl⟩ := (mem (quotient_pos hn)).mp hu
    have hs := Nat.mul_dvd_mul_left (rad n) hd
    rw [decomposition] at hs
    refine ⟨⟨hs, fun h => ?_⟩, (support hn hs).mpr (Nat.dvd_mul_right _ _)⟩
    have hlt := Nat.mul_lt_mul_of_pos_left (hl h) hr
    rwa [decomposition] at hlt

private theorem split_scaled {s : Finset ℕ} (hp : 0 < p) :
    splitEqual (s.image (p * ·)) ↔ 0 < total s ∧ Diff s 0 := by
  constructor
  · rintro ⟨u, hu, hpos, eq⟩
    have hsum : total (s.image (p * ·) \ u) + total u = total (s.image (p * ·)) :=
      Finset.sum_sdiff hu
    obtain ⟨t, ht, rfl⟩ := Finset.subset_image_iff.mp hu
    rw [← eq, total_scale hp, total_scale hp, ← mul_add] at hsum
    rw [total_scale hp] at hpos
    have hsum' := Nat.mul_left_cancel hp hsum
    have ht' : 0 < total t := Nat.pos_of_mul_pos_left hpos
    exact ⟨by omega, t, ht, by omega⟩
  · rintro ⟨hs, t, ht, he⟩
    have hu := Finset.image_subset_image (f := (p * ·)) ht
    have hsum : total (s.image (p * ·) \ t.image (p * ·)) +
        total (t.image (p * ·)) = total (s.image (p * ·)) := Finset.sum_sdiff hu
    have ht' : total s = total t + total t := by omega
    rw [total_scale hp, total_scale hp, ht', mul_add] at hsum
    refine ⟨_, hu, ?_, ?_⟩
    · rw [total_scale hp]
      exact Nat.mul_pos hp (by omega)
    · rw [total_scale hp]
      omega

theorem full_iff (hn : 0 < n) : Z n ↔ Zum (quotient n) := by
  have h := scaled hn false
  change core n = (quotient n).divisors.image (rad n * ·) at h
  rw [Z, h, split_scaled (rad_pos hn)]
  have hq := quotient_pos hn
  have ht := total_proper_add hq
  exact and_iff_right (by omega)

theorem proper_iff (hn : 0 < n) : H n ↔ 1 < quotient n ∧ Half (quotient n) := by
  have h := scaled hn true
  change proper n = (quotient n).properDivisors.image (rad n * ·) at h
  rw [H, h, split_scaled (rad_pos hn)]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro ht
    have hq := quotient_pos hn
    by_contra hle
    rw [show quotient n = 1 by omega, Nat.properDivisors_one] at ht
    simp [total] at ht
  · intro hq
    exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_properDivisors_iff_one_lt.mpr hq)

/-- An odd quotient makes the parity conditions incompatible. -/
theorem odd_exclusion (hn : 0 < n) (ho : Odd (quotient n)) : ¬ (Z n ∧ H n) := by
  rw [full_iff hn, proper_iff hn]
  rintro ⟨⟨_, _, hx⟩, _, ⟨_, _, hy⟩⟩
  have ht := total_proper_add (quotient_pos hn)
  rw [Nat.odd_iff] at ho
  omega

private theorem fresh_quotient (hn : 0 < n) (hp : p.Prime) (hc : ¬ p ∣ n) :
    quotient (n * p) = quotient n := by
  have he : rad (n * p) = p * rad n := by
    have hnot : p ∉ n.primeFactors := fun h => hc (Nat.dvd_of_mem_primeFactors h)
    unfold rad
    rw [Nat.primeFactors_mul hn.ne' hp.ne_zero, hp.primeFactors, union_comm,
      show ({p} : Finset ℕ) ∪ n.primeFactors = insert p n.primeFactors by ext; simp,
      Finset.prod_insert hnot]
  unfold quotient
  rw [he, mul_comm n p, Nat.mul_div_mul_left _ _ hp.pos]

/-- Adjoining any new prime once preserves both properties. -/
theorem fresh_prime (hn : 0 < n) (hp : p.Prime) (hc : ¬ p ∣ n) :
    (Z (n * p) ↔ Z n) ∧ (H (n * p) ↔ H n) := by
  have h := Nat.mul_pos hn hp.pos
  rw [full_iff h, full_iff hn, proper_iff h, proper_iff hn, fresh_quotient hn hp hc]
  exact ⟨Iff.rfl, Iff.rfl⟩

private theorem quotient_99225 : quotient 99225 = 945 := by
  have h : rad 99225 = 105 := by
    unfold rad
    rw [show (99225 : ℕ) = 3^4 * 5^2 * 7^2 by decide,
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide) Nat.prime_three,
      Nat.primeFactors_prime_pow (by decide) Nat.prime_five,
      Nat.primeFactors_prime_pow (by decide) Nat.prime_seven]
    decide
  rw [quotient, h]

private theorem quotient_3375 : quotient 3375 = 225 := by
  have h : rad 3375 = 15 := by
    unfold rad
    rw [show (3375 : ℕ) = 3^3 * 5^3 by decide,
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide) Nat.prime_three,
      Nat.primeFactors_prime_pow (by decide) Nat.prime_five]
    decide
  rw [quotient, h]

theorem full_only : Z 99225 ∧ ¬ H 99225 := by
  have hz : Z 99225 := by
    rw [full_iff (by decide), quotient_99225]
    refine ⟨{945, 15}, ?_, ?_⟩
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Nat.mem_divisors]
      decide
    · decide +kernel
  exact ⟨hz, fun hh => odd_exclusion (by decide) (by rw [quotient_99225]; decide) ⟨hz, hh⟩⟩

theorem proper_only : H 3375 ∧ ¬ Z 3375 := by
  have hh : H 3375 := by
    rw [proper_iff (by decide), quotient_3375]
    refine ⟨by decide, {75, 9, 5}, ?_, ?_⟩
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Nat.mem_properDivisors]
      decide
    · decide +kernel
  exact ⟨hh, fun hz => odd_exclusion (by decide) (by rw [quotient_3375]; decide) ⟨hz, hh⟩⟩

theorem even_examples : (Z 198450 ∧ ¬ H 198450) ∧ (H 6750 ∧ ¬ Z 6750) := by
  have h := fresh_prime (n := 99225) (by decide) Nat.prime_two (by decide)
  have k := fresh_prime (n := 3375) (by decide) Nat.prime_two (by decide)
  exact ⟨⟨h.1.mpr full_only.1, fun e => full_only.2 (h.2.mp e)⟩,
    ⟨k.2.mpr proper_only.1, fun e => proper_only.2 (k.1.mp e)⟩⟩

theorem even_unbounded (B : ℕ) :
    (∃ n > B, Even n ∧ Z n ∧ ¬ H n) ∧ (∃ n > B, Even n ∧ H n ∧ ¬ Z n) := by
  obtain ⟨p, hb, hp⟩ := Nat.exists_infinite_primes (B + 198451)
  have h := fresh_prime (n := 198450) (by decide) hp
    (fun hd => by have := Nat.le_of_dvd (by decide : 0 < 198450) hd; omega)
  have k := fresh_prime (n := 6750) (by decide) hp
    (fun hd => by have := Nat.le_of_dvd (by decide : 0 < 6750) hd; omega)
  exact ⟨⟨198450 * p, by omega, (show Even (198450 : ℕ) by decide).mul_right _,
      h.1.mpr even_examples.1.1, fun e => even_examples.1.2 (h.2.mp e)⟩,
    ⟨6750 * p, by omega, (show Even (6750 : ℕ) by decide).mul_right _,
      k.2.mpr even_examples.2.1, fun e => even_examples.2.2 (k.1.mp e)⟩⟩

theorem refutation : ¬ (∀ n : ℕ, 0 < n → (Z n ↔ H n)) :=
  fun h => full_only.2 ((h 99225 (by decide)).mp full_only.1)

private theorem no_two (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime ∧ p ≠ 2) :
    ¬ 2 ∣ ∏ p ∈ s, p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    obtain ⟨prime, ne⟩ := h p (Finset.mem_insert_self p _)
    rw [Finset.prod_insert hp, Nat.prime_two.dvd_mul]
    rintro (hd | hd)
    · exact ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp hd).symm
    · exact ih (fun q hq => h q (Finset.mem_insert_of_mem hq)) hd

theorem quotient_even (hn : 0 < n) : Even (quotient n) ↔ 4 ∣ n := by
  rw [even_iff_two_dvd]
  have two {n : ℕ} (hn : 0 < n) (ht : 2 ∣ n) : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ht, hn.ne'⟩
  constructor
  · intro h
    have hq : quotient n ∣ n := ⟨rad n, by rw [mul_comm, decomposition]⟩
    have hr : 2 ∣ rad n := Finset.dvd_prod_of_mem (fun i => i) (two hn (h.trans hq))
    have hd := mul_dvd_mul hr h
    rw [decomposition] at hd
    exact hd
  · intro h
    let s := n.primeFactors.erase 2
    have hs : ¬ 2 ∣ ∏ p ∈ s, p := by
      apply no_two
      intro p hp
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hp
      exact ⟨(Nat.mem_primeFactors.mp mem).1, ne⟩
    have hr : 2 * (∏ p ∈ s, p) = rad n :=
      Finset.mul_prod_erase n.primeFactors (fun i => i)
        (two hn ((by decide : 2 ∣ 4).trans h))
    have hd : 2 * 2 ∣ 2 * ((∏ p ∈ s, p) * quotient n) := by
      rw [← mul_assoc, hr, decomposition]
      exact h
    exact (Nat.prime_two.dvd_mul.mp ((Nat.mul_dvd_mul_iff_left (by decide)).mp hd)).resolve_left hs

private theorem right_inverse (hm : 0 < m) : quotient (rad m * m) = m := by
  have hr := rad_pos hm
  have hrad : rad (rad m * m) = rad m := by
    have hsub : (rad m).primeFactors ⊆ m.primeFactors :=
      Nat.primeFactors_mono (Nat.prod_primeFactors_dvd m) hm.ne'
    have hsup : (rad m * m).primeFactors = m.primeFactors := by
      rw [Nat.primeFactors_mul hr.ne' hm.ne', Finset.union_eq_right.mpr hsub]
    unfold rad at *
    rw [hsup]
  rw [quotient, hrad, Nat.mul_div_cancel_left _ hr]

/-- Restricting the coreful conjecture to multiples of four is exactly
Clark et al.'s original conjecture on ordinary divisors of even numbers. -/
theorem clark_iff :
    (∀ n : ℕ, 0 < n → 4 ∣ n → (Z n ↔ H n)) ↔
      (∀ m : ℕ, 0 < m → Even m → Zum m → Half m) := by
  constructor
  · intro h m hm he hz
    have hn := Nat.mul_pos (rad_pos hm) hm
    have hd : 4 ∣ rad m * m := (quotient_even hn).mp (by rwa [right_inverse hm])
    have hh := h _ hn hd
    rw [full_iff hn, proper_iff hn, right_inverse hm] at hh
    exact (hh.mp hz).2
  · intro h n hn hd
    have he := (quotient_even hn).mpr hd
    have hq := quotient_pos hn
    have hq' : 1 < quotient n := Nat.le_of_dvd hq (even_iff_two_dvd.mp he)
    rw [full_iff hn, proper_iff hn, and_iff_right hq']
    exact ⟨h _ hq he, half_zum hq he⟩

end ZTower.Coreful
