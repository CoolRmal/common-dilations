module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Order.Interval.Finset.Nat

/-!
# A common set of dilations for invariant measures

Independent specification of the two assertions of Theorem 1. The convergence
test runs over all continuous complex-valued functions on the circle.
The only holes in this specification are the two proof slots required for
comparison. The solution does not import this module.
-/

public section

open MeasureTheory Filter Topology AddCircle
open scoped Classical

namespace CommonDilations

local notation "𝕋" => AddCircle (1 : ℝ)

/-- One set of positive integers works simultaneously for all bases and all
nonatomic invariant laws. Its density exists and every positive prefix meets
the stated lower bound. -/
theorem common_dilations {ε : ℝ} (hε : 0 < ε) (_hε1 : ε < 1) :
    ∃ (S : Set ℕ) (d : ℝ), (∀ c ∈ S, 0 < c) ∧
      (∀ M : ℕ, (1 - ε) * M ≤ (((Finset.Icc 1 M).filter (· ∈ S)).card : ℝ)) ∧
      Tendsto (fun M : ℕ => (((Finset.Icc 1 M).filter (· ∈ S)).card : ℝ) / M)
        atTop (𝓝 d) ∧
      ∀ (p : ℕ), 2 ≤ p → ∀ μ : Measure 𝕋, IsProbabilityMeasure μ →
        NullSingletonClass μ → MeasurePreserving (fun x => p • x) μ μ →
        ∀ f : C(𝕋, ℂ), Tendsto (fun c : ℕ => ∫ x, f (c • x) ∂μ)
          (atTop ⊓ Filter.principal S) (𝓝 (∫ x, f x ∂haarAddCircle)) := by
  sorry

/-- No set of natural density one works for all nonatomic invariant
probabilities, even when the base is prescribed in advance. -/
theorem density_one_impossible {p : ℕ} (hp : 2 ≤ p) {S : Set ℕ}
    (hd : Tendsto (fun M : ℕ => (((Finset.Icc 1 M).filter (· ∈ S)).card : ℝ) / M)
      atTop (𝓝 1)) :
    ∃ μ : Measure 𝕋, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
      MeasurePreserving (fun x => p • x) μ μ ∧
      ¬ (∀ f : C(𝕋, ℂ), Tendsto (fun c : ℕ => ∫ x, f (c • x) ∂μ)
        (atTop ⊓ Filter.principal S) (𝓝 (∫ x, f x ∂haarAddCircle))) := by
  sorry

end CommonDilations
