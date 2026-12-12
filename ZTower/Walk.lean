import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Find

/-! Directed walks with a prescribed number of edges. -/

namespace ZTower

variable {α : Type} {R : α → α → Prop} {a b c : α} {m n d : ℕ}

/-- A walk from `a` to `b` with exactly `n` directed edges. -/
noncomputable def Walk (R : α → α → Prop) (a b : α) (n : ℕ) : Prop :=
  Nat.rec (motive := fun _ => α → Prop) (fun v => v = b)
    (fun _ prev v => ∃ x, R v x ∧ prev x) n a

theorem walk_zero (a : α) : Walk R a a 0 := by
  rfl

theorem walk_zero_iff : Walk R a b 0 ↔ a = b := by
  rfl

theorem walk_succ_iff : Walk R a b (n + 1) ↔ ∃ x, R a x ∧ Walk R x b n := by
  rfl

/-- Join two walks at a common vertex. -/
theorem walk_append (h : Walk R a b m) (k : Walk R b c n) : Walk R a c (m + n) := by
  induction m generalizing a with
  | zero => rw [walk_zero_iff.mp h, Nat.zero_add]; exact k
  | succ m ih =>
    obtain ⟨x, ax, xb⟩ := walk_succ_iff.mp h
    rw [Nat.succ_add, walk_succ_iff]
    exact ⟨x, ax, ih xb⟩

private theorem split_walk (w : Walk R a b n) (hm : m ≤ n) :
    ∃ x, Walk R a x m ∧ Walk R x b (n - m) := by
  induction m generalizing a n with
  | zero => exact ⟨a, walk_zero _, w⟩
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨x, ax, xb⟩ := walk_succ_iff.mp w
      obtain ⟨y, xy, yb⟩ := ih xb (Nat.le_of_succ_le_succ hm)
      exact ⟨y, walk_succ_iff.mpr ⟨x, ax, xy⟩, by simpa only [Nat.succ_sub_succ_eq_sub]⟩

/-- A shortest walk of a prescribed length residue never visits the same vertex
twice in the same residue class. Its number of vertices is at most the number
of possible vertex-residue pairs. -/
theorem walk_short [Fintype α] (w : Walk R a b n) (hd : 0 < d) :
    ∃ m, Walk R a b m ∧ m ≤ n ∧ m < Fintype.card α * d ∧ m % d = n % d := by
  classical
  have exists_length : ∃ l, Walk R a b l ∧ l % d = n % d := ⟨n, w, rfl⟩
  let l := Nat.find exists_length
  have hl : Walk R a b l ∧ l % d = n % d := Nat.find_spec exists_length
  refine ⟨l, hl.1, Nat.find_min' exists_length ⟨w, rfl⟩, ?_, hl.2⟩
  have cuts (i : Fin (l + 1)) := split_walk hl.1 (Nat.le_of_lt_succ i.isLt)
  let v (i : Fin (l + 1)) : α × Fin d :=
    ⟨Classical.choose (cuts i), ⟨i.val % d, Nat.mod_lt _ hd⟩⟩
  have bound (i j : Fin (l + 1)) (he : v i = v j) : j.val ≤ i.val := by
    have hv : Classical.choose (cuts i) = Classical.choose (cuts j) := congrArg Prod.fst he
    have hr : i.val % d = j.val % d := congrArg (fun z => z.2.val) he
    have left := (Classical.choose_spec (cuts i)).1
    rw [hv] at left
    have joined := walk_append left (Classical.choose_spec (cuts j)).2
    have congr : (i.val + (l - j.val)) % d = n % d := by
      rw [Nat.add_mod, hr, ← Nat.add_mod, Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)]
      exact hl.2
    have hmin : l ≤ i.val + (l - j.val) := Nat.find_min' exists_length ⟨joined, congr⟩
    omega
  have inj : Function.Injective v := fun i j h =>
    Fin.ext (Nat.le_antisymm (bound j i h.symm) (bound i j h))
  have card := Fintype.card_le_of_injective v inj
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at card
  exact card

end ZTower
