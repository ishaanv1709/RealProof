import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace RealProof

/-- Pull a square out before proving positivity on the remaining factor. -/
theorem restore {p s q : ℝ} (identity : p = s ^ 2 * q) (hq : 0 ≤ q) : 0 ≤ p := by
  rw [identity]
  exact mul_nonneg (sq_nonneg _) hq

/-- Each cell is certified after clearing a strictly positive denominator. -/
theorem cell {p d r : ℝ} (hd : 0 < d) (identity : d * p = r)
    (hr : 0 ≤ r) : 0 ≤ p := by
  rw [← identity] at hr
  exact nonneg_of_mul_nonneg_right hr hd

theorem refute {p : ℝ → ℝ} (x : ℝ) (h : p x < 0) :
    ¬ ∀ y, 0 ≤ p y := fun all => (not_lt_of_ge (all x)) h

theorem equalityCase (x : ℝ) : x^4 - 4*x + 3 = 0 ↔ x = 1 := by
  have h : 0 < (x + 1)^2 + 2 := by positivity
  rw [show x^4 - 4*x + 3 = (x-1)^2 * ((x+1)^2 + 2) by ring,
      mul_eq_zero, or_iff_left h.ne', sq_eq_zero_iff, sub_eq_zero]
#print axioms cell
#print axioms restore
end RealProof

