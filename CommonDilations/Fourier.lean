module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Fourier.AddCircle

/-! A Fourier criterion for convergence of integer dilations to Haar measure. -/

@[expose] public section

open MeasureTheory Filter AddCircle Topology

namespace CommonDilations

local notation "𝕋" => AddCircle (1 : ℝ)

theorem fourier_nat_mul (h : ℤ) (c : ℕ) (x : 𝕋) :
    AddCircle.fourier h (c • x) = AddCircle.fourier (h * (c : ℤ)) x := by
  rw [AddCircle.fourier_apply, AddCircle.fourier_apply, mul_smul, natCast_zsmul]

theorem haar_integral_fourier_eq_zero {h : ℤ} (hh : h ≠ 0) :
    (∫ x : 𝕋, AddCircle.fourier h x ∂haarAddCircle) = 0 :=
  integral_eq_zero_of_add_right_eq_neg (μ := haarAddCircle)
    (AddCircle.fourier_add_half_inv_index hh zero_lt_one)

private theorem integral_comp_dist_le {μ : Measure 𝕋} [IsProbabilityMeasure μ]
    (f g : C(𝕋, ℂ)) {φ : 𝕋 → 𝕋} (hφ : Continuous φ) :
    dist (∫ x, f (φ x) ∂μ) (∫ x, g (φ x) ∂μ) ≤ dist f g := by
  rw [dist_eq_norm, ← integral_sub (f := fun x => f (φ x)) (g := fun x => g (φ x))
    ((f.continuous.comp hφ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((g.continuous.comp hφ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have h : ∀ᵐ x ∂μ, ‖f (φ x) - g (φ x)‖ ≤ dist f g := by
    exact Eventually.of_forall fun x => by
      rw [← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist _
  simpa using norm_integral_le_of_norm_le_const h

/-- The Weyl criterion for the images of a fixed probability under multiplication
by natural numbers. The filter need not be the full tail filter. -/
theorem weak_iff_fourier {μ : Measure 𝕋} [IsProbabilityMeasure μ] {l : Filter ℕ} :
    (∀ f : C(𝕋, ℂ), Tendsto (fun c : ℕ => ∫ x, f (c • x) ∂μ) l
      (𝓝 (∫ x, f x ∂haarAddCircle))) ↔
    (∀ h : ℤ, h ≠ 0 → Tendsto (fun c : ℕ => ∫ x, AddCircle.fourier h (c • x) ∂μ) l (𝓝 0)) := by
  constructor
  · intro hw h hh
    simpa only [haar_integral_fourier_eq_zero hh] using hw (AddCircle.fourier h)
  intro hF
  have hspan (g : C(𝕋, ℂ)) (hg : g ∈ Submodule.span ℂ (Set.range (@AddCircle.fourier (1 : ℝ)))) :
      Tendsto (fun c : ℕ => ∫ x, g (c • x) ∂μ) l (𝓝 (∫ x, g x ∂haarAddCircle)) := by
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨h, rfl⟩ := hg
      by_cases hh : h = 0
      · subst h
        simp only [AddCircle.fourier_zero, integral_const, probReal_univ, one_smul]
        exact tendsto_const_nhds
      · rw [haar_integral_fourier_eq_zero hh]
        exact hF h hh
    | zero =>
      simp only [zero_apply, integral_zero]
      exact tendsto_const_nhds
    | add f g _ _ hf hg =>
      have hi (u : C(𝕋, ℂ)) (c : ℕ) : Integrable (fun x => u (c • x)) μ :=
        (u.continuous.comp (continuous_id.nsmul c)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hh (u : C(𝕋, ℂ)) : Integrable u haarAddCircle :=
        u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp only [add_apply, integral_add (hi f _) (hi g _),
        integral_add (hh f) (hh g)]
      exact hf.add hg
    | smul a g _ hg =>
      simp only [smul_apply, smul_eq_mul, integral_const_mul]
      exact hg.const_mul a
  intro f
  have hf : f ∈ closure (↑(Submodule.span ℂ (Set.range (@AddCircle.fourier (1 : ℝ)))) : Set C(𝕋, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, AddCircle.span_fourier_closure_eq_top]
    exact Submodule.mem_top
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (hspan g hg) (ε / 3) (by positivity)] with c hc
  have h₁ := integral_comp_dist_le (μ := μ) f g (φ := fun x => c • x) (continuous_id.nsmul c)
  have h₂ : dist (∫ x, g x ∂haarAddCircle) (∫ x, f x ∂haarAddCircle) ≤ dist f g := by
    rw [dist_comm f g]
    exact integral_comp_dist_le (μ := haarAddCircle) g f continuous_id
  refine lt_of_le_of_lt (dist_triangle4 _ (∫ x, g (c • x) ∂μ) (∫ x, g x ∂haarAddCircle) _) ?_
  linarith

end CommonDilations
