module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A finite coding inequality

A nonnegative code of total weight at most one has expected log weight
bounded above by minus the entropy of the observed finite distribution.
This includes source laws with zero-probability words.
-/

@[expose] public section
noncomputable section

open Finset Real MeasureTheory
open scoped Classical
namespace CommonDilations.Information

variable {Ω α : Type*}

section Finite
variable [Fintype Ω]

/-- Expectation with respect to a finite weight vector. -/
def mean (P g : Ω → ℝ) := ∑ w, P w * g w

/-- Entropy, with the usual zero convention at a point of mass zero. -/
def entropy (P : Ω → ℝ) := mean P (fun w => -log (P w))

/-- Gibbs' inequality for a possibly incomplete finite code. -/
theorem entropy_le {P Q : Ω → ℝ}
    (hP : ∀ w, 0 ≤ P w) (hP1 : ∑ w, P w = 1)
    (hQ : ∀ w, 0 ≤ Q w) (hQ1 : ∑ w, Q w ≤ 1)
    (hsupp : ∀ w, 0 < P w → 0 < Q w) :
    entropy P ≤ mean P (fun w => -log (Q w)) := by
  have H (w : Ω) : P w * (-log (P w)) - P w * (-log (Q w)) ≤ Q w - P w := by
    rcases (hP w).eq_or_lt with h | h
    · simp [← h, hQ]
    have hq := hsupp w h
    have hh := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hq h)) h.le
    rw [Real.log_div hq.ne' h.ne', sub_mul, sub_mul, div_mul_cancel₀ _ h.ne'] at hh
    linarith
  have hs := sum_le_sum (s := univ) (fun w _ => H w)
  rw [sum_sub_distrib, sum_sub_distrib, hP1] at hs
  unfold entropy mean
  exact sub_nonpos.mp (hs.trans (sub_nonpos.mpr hQ1))

theorem entropy_nonneg {P : Ω → ℝ} (hP : ∀ w, 0 ≤ P w)
    (hP1 : ∑ w, P w ≤ 1) : 0 ≤ entropy P := by
  refine sum_nonneg fun w _ => mul_nonneg (hP w) (neg_nonneg.mpr (log_nonpos (hP w) ?_))
  exact (single_le_sum (s := univ) (f := P) (fun w _ => hP w) (mem_univ w)).trans hP1

end Finite

section Observation
variable [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype α] {μ : Measure Ω} {X : Ω → α}

/-- Point masses of the law of a finite observable. -/
def pmass (μ : Measure Ω) (X : Ω → α) (a : α) : ℝ :=
  μ.real {w | X w = a}

omit [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype α] in
theorem pmass_nonneg (μ : Measure Ω) (X : Ω → α) (a : α) :
    0 ≤ pmass μ X a := measureReal_nonneg

omit [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α] in
private theorem indicator_sum (X : Ω → α) (g : α → ℝ) :
    (fun w => g (X w)) =
      (fun w => ∑ a, {w | X w = a}.indicator (fun _ => g a) w) := by
  funext w
  simp [Set.indicator]

theorem integrable_finite [IsFiniteMeasure μ] (hX : Measurable X) (g : α → ℝ) :
    Integrable (fun w => g (X w)) μ := by
  rw [indicator_sum X g]
  exact integrable_finsetSum _ (f := fun a => {w | X w = a}.indicator (fun _ => g a))
    (fun a _ => (integrable_const _).indicator (hX (measurableSet_singleton a)))

theorem integral_eq_finite [IsFiniteMeasure μ] (hX : Measurable X) (g : α → ℝ) :
    (∫ w, g (X w) ∂μ) = mean (pmass μ X) g := by
  rw [indicator_sum X g, integral_finsetSum _
    (f := fun a => {w | X w = a}.indicator (fun _ => g a))
    (fun a _ => (integrable_const _).indicator (hX (measurableSet_singleton a)))]
  refine sum_congr rfl fun a _ => ?_
  have ha : MeasurableSet {w | X w = a} := hX (measurableSet_singleton _)
  rw [integral_indicator_const _ ha, smul_eq_mul]
  rfl

theorem pmass_sum (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Measurable X) :
    ∑ a, pmass μ X a = 1 := by
  simpa [mean] using (integral_eq_finite (μ := μ) hX (fun _ => (1 : ℝ))).symm

theorem expect_log_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hX : Measurable X) {Q : α → ℝ} (hQ : ∀ a, 0 < Q a) (hQ1 : ∑ a, Q a ≤ 1) :
    (∫ x, log (Q (X x)) ∂μ) ≤ -entropy (pmass μ X) := by
  have h := entropy_le (pmass_nonneg μ X) (pmass_sum μ hX)
    (fun a => (hQ a).le) hQ1 (fun a _ => hQ a)
  rw [← integral_eq_finite hX (fun a => -log (Q a)), integral_neg] at h
  linarith

end Observation
end CommonDilations.Information
