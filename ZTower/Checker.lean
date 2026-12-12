import ZTower.Reduction

/-! A reference decision procedure. Enumerate subsets only at the base.
The remaining operations use the finite carry graph. -/
namespace ZTower

noncomputable def excesses (s : Finset ℕ) : Finset ℤ :=
  s.powerset.image (fun t => (total s : ℤ) - 2 * total t)

theorem mem_excesses {s : Finset ℕ} {z : ℤ} : z ∈ excesses s ↔ Diff s z := by
  simp only [excesses, Finset.mem_image, Finset.mem_powerset, Diff]

noncomputable def back {m p : ℕ} (D : Finset ℤ) (s : Finset (State m p)) : Finset (State m p) :=
  Finset.univ.filter fun a => ∃ c ∈ s,
    value a - p * value c ∈ D ∨ value a + p * value c ∈ D

noncomputable def accepting (b : Bool) (m p : ℕ) : ℕ → Finset (State m p) :=
  Nat.rec (motive := fun _ => Finset (State m p))
    (Finset.univ.filter fun a => value a ∈ excesses (layer b m))
    (fun _ => back (excesses m.divisors))

theorem accepting_spec {m p : ℕ} (hm : 0 < m) (he : Even m) (hp : p.Prime)
    (hc : ¬ p ∣ m) (b : Bool) (k : ℕ) (a : State m p) :
    a ∈ accepting b m p k ↔ Diff (layer b (m * p^k)) (value a) := by
  induction k generalizing a with
  | zero =>
    change a ∈ Finset.univ.filter (fun x : State m p => value x ∈ excesses (layer b m)) ↔ _
    simp [mem_excesses]
  | succ k ih =>
    rw [folded_step hm hp (odd_tower he hp hc) hc]
    change a ∈ back (excesses m.divisors) (accepting b m p k) ↔ _
    simp only [back, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_excesses, ih, Edge, and_comm]

noncomputable def checkPrime (m p : ℕ) : Bool :=
  (List.range (states m p ^ 2)).all fun k => decide (
    start m p ∈ accepting false m p k → start m p ∈ accepting true m p k)

theorem checkPrime_correct {m p : ℕ} (hm : 0 < m) (he : Even m) (hp : p.Prime)
    (hc : ¬ p ∣ m) :
    checkPrime m p = true ↔ ∀ k, Zum (m * p^k) → Half (m * p^k) := by
  rw [tower_test hm he hp hc]
  simp only [checkPrime, decide_eq_true_eq, List.all_eq_true, List.mem_range, accepting_spec hm he hp hc,
    value_start]
  rfl

noncomputable def checkBase (m : ℕ) : Bool :=
  decide ((0 : ℤ) ∈ excesses m.divisors → (0 : ℤ) ∈ excesses m.properDivisors) &&
  (List.range (weight m + 1)).all fun p => decide (p.Prime → ¬ p ∣ m → checkPrime m p = true)

theorem checkBase_correct {m : ℕ} (hm : 0 < m) (he : Even m) :
    checkBase m = true ↔
      ∀ p : ℕ, p.Prime → ¬ p ∣ m → ∀ k : ℕ, Zum (m * p^k) → Half (m * p^k) := by
  rw [base_test hm he]
  simp only [checkBase, Bool.and_eq_true, decide_eq_true_eq, mem_excesses,
    List.all_eq_true, List.mem_range, Nat.lt_succ_iff]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h p hle hp hc
    exact (tower_test hm he hp hc).mp ((checkPrime_correct hm he hp hc).mp (h p hle hp hc))
  · intro h p hle hp hc
    exact (checkPrime_correct hm he hp hc).mpr ((tower_test hm he hp hc).mpr (h p hle hp hc))

end ZTower
