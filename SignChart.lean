import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real

namespace RealProof

/-- A positive sample certifies the whole connected root-free cell. -/
theorem positiveOnCell {f : ℝ → ℝ} {s : Set ℝ} (hs : IsPreconnected s)
    (cont : ContinuousOn f s) (none : ∀ x ∈ s, f x ≠ 0)
    {y : ℝ} (hy : y ∈ s) (pos : 0 < f y) : ∀ x ∈ s, 0 < f x := by
  intro x hx
  by_contra h
  obtain ⟨z, hz, root⟩ := hs.intermediate_value hx hy cont
    (show (0 : ℝ) ∈ Set.Icc (f x) (f y) from ⟨le_of_not_gt h, pos.le⟩)
  exact none z hz root

/-- Reduce a global sign problem to one sample per connected region.
    Coverage is needed only off the zero set. -/
theorem sampleCriterion {ι : Type*} {f : ℝ → ℝ} (cont : Continuous f)
    (cell : ι → Set ℝ) (sample : ι → ℝ)
    (connected : ∀ i, IsPreconnected (cell i))
    (covers : ∀ x, f x ≠ 0 → ∃ i, x ∈ cell i)
    (free : ∀ i, ∀ x ∈ cell i, f x ≠ 0)
    (inside : ∀ i, sample i ∈ cell i) :
    (∀ x, 0 ≤ f x) ↔ ∀ i, 0 < f (sample i) := by
  constructor
  · exact fun h i => lt_of_le_of_ne (h _) (free i _ (inside i)).symm
  · intro h x
    by_cases zero : f x = 0
    · exact zero.ge
    obtain ⟨i, hi⟩ := covers x zero
    exact (positiveOnCell (connected i) cont.continuousOn (free i) (inside i) (h i) x hi).le

#print axioms sampleCriterion
end RealProof


