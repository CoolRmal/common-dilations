module

public import CommonDilations.UniversalWords
public import CommonDilations.CircleWords
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Weights and centres for the circle tests

Choose one predictor per integer base. Neither the Fourier frequency nor
the tolerance nor the invariant law enters this choice.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory

namespace CommonDilations

local notation "𝕋" => AddCircle (1 : ℝ)

/-- The data needed to test all invariant laws in one fixed base. -/
structure CircleCode (p : ℕ) where
  ρ : ∀ j : ℕ, (Fin (2*j) → Fin p) → ℝ
  z : ∀ j : ℕ, (Fin (2*j) → Fin p) → 𝕋
  X : ∀ j : ℕ, 𝕋 → (Fin (2*j) → Fin p)
  nonneg : ∀ j w, 0 ≤ ρ j w
  mass_le : ∀ j, ∑ w, ρ j w ≤ 1
  meas : ∀ j w, MeasurableSet {x | X j x = w}
  cover : ∀ j x, dist x (z j (X j x)) ≤ 1 / ((p^j : ℕ) : ℝ)^2
  dom {μ : Measure 𝕋} [IsProbabilityMeasure μ]
      (hm : MeasurePreserving (fun x : 𝕋 => p • x) μ μ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᵐ x ∂μ, ∀ᶠ j in atTop, μ.real {y | X j y = X j x} ≤
      Real.exp ((j : ℝ) * δ ^ 2 / 256) * ρ j (X j x)

theorem exists_code_for_digits (p : ℕ) [NeZero p]
    (digit : 𝕋 → Fin p) (hdigit : Measurable digit)
    (center : ∀ n : ℕ, (Fin n → Fin p) → 𝕋)
    (hcenter : ∀ (n : ℕ) (x : 𝕋),
      dist x (center n (Coding.word (fun x : 𝕋 => p • x) digit n x)) ≤ 1 / (p : ℝ)^n) :
    Nonempty (CircleCode p) := by
  obtain ⟨ρ,hρ,hρsum,hcode⟩ := Coding.universal_words (Fin p)
  let T : 𝕋 → 𝕋 := fun x => p • x
  have hm : Measurable T := (continuous_id.nsmul p).measurable
  refine ⟨⟨fun j => ρ (2*j), fun j => center (2*j),
    fun j => Coding.word T digit (2*j), fun j w => (hρ _ w).le,
    fun j => hρsum _, ?_, ?_, ?_⟩⟩
  · intro j w
    exact (Coding.measurable_word hm hdigit (2*j)) (measurableSet_singleton w)
  · intro j x
    simpa only [Nat.cast_pow, ← pow_mul, Nat.mul_comm j 2] using hcenter (2*j) x
  · intro μ _ hμ δ hd
    have ht : Tendsto (fun j : ℕ => 2*j) atTop atTop :=
      tendsto_atTop_mono (fun j => show j ≤ 2*j by omega) tendsto_id
    filter_upwards [hcode hμ hdigit (δ^2 / 512) (by positivity)] with x hx
    filter_upwards [ht.eventually hx] with j hj
    have he : (δ ^ 2 / 512) * ((2*j : ℕ) : ℝ) = (j : ℝ) * δ ^ 2 / 256 := by
      push_cast
      ring
    rw [he] at hj
    exact hj

/-- A fixed test family even when the frequency, tolerance and law vary. -/
def circleCode (p : ℕ) (hp : 2 ≤ p) : CircleCode p := by
  letI : NeZero p := ⟨by omega⟩
  exact Classical.choice (exists_code_for_digits p (Coding.digit p)
    (Coding.measurable_digit p) (Coding.center p) (Coding.dist_center p))

end CommonDilations
