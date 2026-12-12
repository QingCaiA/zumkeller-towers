import ZTower.Blocks
import ZTower.Signs
import ZTower.Walk

/-!
The signed excess in each full block is divisible by the scale. Fold a carry
and its negative into the same state, then divide out the scale. The strict
bound on carries excludes the upper endpoint even in the integral case.
-/
namespace ZTower

noncomputable def scale (m : ℕ) : ℕ := if Even (total m.divisors) then 2 else 1
noncomputable def weight (m : ℕ) : ℕ := total m.divisors / scale m
noncomputable def states (m p : ℕ) : ℕ := (weight m - 1) / (p - 1) + 1
abbrev State (m p : ℕ) := Fin (states m p)

variable {m p : ℕ}

theorem scale_pos (m : ℕ) : 0 < scale m := by
  unfold scale
  split <;> decide

theorem scale_weight (m : ℕ) : scale m * weight m = total m.divisors := by
  apply Nat.mul_div_cancel'
  unfold scale
  split
  · exact even_iff_two_dvd.mp ‹_›
  · exact one_dvd _

theorem weight_pos (hm : 0 < m) : 0 < weight m := by
  have h : m ≤ total m.divisors :=
    Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self m hm.ne')
  by_contra! e
  rw [← scale_weight m, Nat.eq_zero_of_le_zero e, mul_zero] at h
  omega

theorem state_bound (hm : 0 < m) (p : ℕ) : states m p ≤ weight m := by
  have := weight_pos hm
  have := Nat.div_le_self (weight m - 1) (p - 1)
  unfold states
  omega

theorem one_state (h : weight m < p) : states m p = 1 := by
  unfold states
  by_cases e : weight m = 0
  · simp [e]
  · rw [Nat.div_eq_of_lt (by omega)]

noncomputable def start (m p : ℕ) : State m p := ⟨0, Nat.succ_pos _⟩
noncomputable def value (a : State m p) : ℤ := ↑(scale m * a.val)

def Edge {m p : ℕ} (a b : State m p) : Prop :=
  Diff m.divisors (value a - p * value b) ∨
  Diff m.divisors (value a + p * value b)

theorem value_start (m p : ℕ) : value (start m p) = 0 := by
  simp [value, start]

private theorem scale_diff {x : ℤ} (h : Diff m.divisors x) : (scale m : ℤ) ∣ x := by
  obtain ⟨t, _, rfl⟩ := h
  apply dvd_sub
  · rw [Int.natCast_dvd_natCast]
    exact ⟨_, (scale_weight m).symm⟩
  · unfold scale
    split <;> simp

private theorem carry_dvd (ho : Odd p) {x y : ℤ} {a : State m p}
    (h : Diff m.divisors x) (e : value a = x + p * y) : scale m ∣ y.natAbs := by
  have hc : Nat.Coprime (scale m) p := by
    unfold scale
    split
    · exact Nat.coprime_two_left.mpr ho
    · exact Nat.coprime_one_left _
  apply hc.dvd_of_dvd_mul_left
  rw [← Int.natAbs_ofNat p, ← Int.natAbs_mul, ← Int.natCast_dvd]
  have h₁ : (scale m : ℤ) ∣ value a := by simp [value]
  rw [show (p : ℤ) * y = value a - x by omega]
  exact dvd_sub h₁ (scale_diff h)

private theorem carry_bound (hm : 0 < m) (hp : p.Prime) {a : State m p} {v : ℕ}
    (h : p * v ≤ a.val + weight m) : v < states m p := by
  have hp' := hp.one_lt
  have hw := weight_pos hm
  have ha : a.val * (p - 1) ≤ weight m - 1 :=
    (Nat.le_div_iff_mul_le (by omega)).mp (Nat.le_of_lt_succ a.isLt)
  change v < (weight m - 1) / (p - 1) + 1
  apply Nat.lt_succ_of_le
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  by_cases e : v ≤ a.val
  · exact (Nat.mul_le_mul_right _ e).trans ha
  · rw [Nat.mul_sub, mul_one, mul_comm v p]
    omega

private theorem next_carry (hm : 0 < m) (hp : p.Prime) (ho : Odd p)
    {x y : ℤ} {a : State m p} (h : Diff m.divisors x) (e : value a = x + p * y) :
    ∃ c : State m p, value c = y.natAbs := by
  obtain ⟨v, hv⟩ := carry_dvd ho h e
  have hu : p * y.natAbs ≤ scale m * a.val + total m.divisors := by
    have hb := diff_bounds h
    have eq : (p : ℤ) * y = value a - x := by omega
    have hle := Int.natAbs_sub_le (value a) x
    rw [← eq, Int.natAbs_mul, Int.natAbs_ofNat, value, Int.natAbs_ofNat] at hle
    omega
  rw [hv, ← scale_weight m, ← Nat.left_distrib, mul_left_comm p] at hu
  refine ⟨⟨v, carry_bound (a := a) hm hp (Nat.le_of_mul_le_mul_left hu (scale_pos m))⟩, ?_⟩
  simp only [value, hv]

theorem folded_step (hm : 0 < m) (hp : p.Prime) (ho : Odd p) (hc : ¬ p ∣ m)
    (b : Bool) (k : ℕ) (a : State m p) :
    Diff (layer b (m * p^(k+1))) (value a) ↔
      ∃ c : State m p, Edge a c ∧ Diff (layer b (m * p^k)) (value c) := by
  rw [diff_step hm hp hc]
  constructor
  · rintro ⟨x, y, hx, hy, e⟩
    obtain ⟨c, hcy⟩ := next_carry hm hp ho hx e
    refine ⟨c, ?_, by rw [hcy, diff_abs]; exact hy⟩
    unfold Edge
    rw [hcy, Int.natCast_natAbs]
    rcases le_total 0 y with h | h
    · left
      rwa [abs_of_nonneg h, e, add_sub_cancel_right]
    · right
      rwa [abs_of_nonpos h, mul_neg, e, add_neg_cancel_right]
  · rintro ⟨c, h | h, ht⟩
    · exact ⟨_, _, h, ht, by ring⟩
    · exact ⟨_, _, h, diff_neg ht, by ring⟩

theorem carry_walk (hm : 0 < m) (hp : p.Prime) (ho : Odd p) (hc : ¬ p ∣ m)
    (b : Bool) (k : ℕ) (a : State m p) :
    Diff (layer b (m * p^k)) (value a) ↔
      ∃ c : State m p, Walk Edge a c k ∧ Diff (layer b m) (value c) := by
  induction k generalizing a with
  | zero => simp [walk_zero_iff]
  | succ k ih =>
    rw [folded_step hm hp ho hc]
    constructor
    · rintro ⟨v, hv, hv'⟩
      obtain ⟨c, w, ht⟩ := (ih v).mp hv'
      exact ⟨c, walk_succ_iff.mpr ⟨v, hv, w⟩, ht⟩
    · rintro ⟨c, w, ht⟩
      obtain ⟨v, hv, w'⟩ := walk_succ_iff.mp w
      exact ⟨v, hv, (ih v).mpr ⟨c, w', ht⟩⟩

theorem balance_walk (hm : 0 < m) (hp : p.Prime) (ho : Odd p) (hc : ¬ p ∣ m)
    (b : Bool) (k : ℕ) :
    Diff (layer b (m * p^k)) 0 ↔
      ∃ c : State m p, Walk Edge (start m p) c k ∧ Diff (layer b m) (value c) := by
  simpa only [value_start] using carry_walk hm hp ho hc b k (start m p)

end ZTower
