import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ZTower

noncomputable def total (s : Finset ℕ) : ℕ := ∑ x ∈ s, x

/-- The signed excess of the complement of a selected part over that part. -/
def Diff (s : Finset ℕ) (z : ℤ) : Prop :=
  ∃ t ⊆ s, (total s : ℤ) - 2 * total t = z

noncomputable def layer (b : Bool) (m : ℕ) : Finset ℕ :=
  if b then m.properDivisors else m.divisors

def Zum (m : ℕ) : Prop := Diff m.divisors 0

def Half (m : ℕ) : Prop := Diff m.properDivisors 0

-- Realize both equation lemmas here, once, before parallel imports.
theorem total_def (s : Finset ℕ) : total s = ∑ x ∈ s, x := by
  simp only [total]

theorem layer_def (b : Bool) (m : ℕ) :
    layer b m = if b then m.properDivisors else m.divisors := by
  simp only [layer]

end ZTower
