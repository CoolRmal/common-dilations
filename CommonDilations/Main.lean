module

public import CommonDilations.CircleCode
public import CommonDilations.Fourier
public import CommonDilations.LacunaryWeighted
public import CommonDilations.TransferWeighted
public import CommonDilations.Threshold

/-! # A common set of dilations and the sharp density obstruction -/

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
  let I := {p : ℕ // 2 ≤ p} × {h : ℤ // h ≠ 0} × ℕ
  let _ : Nonempty I := ⟨⟨⟨2, le_rfl⟩, ⟨1, one_ne_zero⟩, 0⟩⟩
  let P (i : I) := i.1.val
  let H (i : I) := i.2.1.val
  let δ (i : I) : ℝ := 1 / ((i.2.2 : ℝ) + 1)
  let code (i : I) := circleCode (P i) i.1.property
  have pos (i : I) : 0 < δ i := by unfold δ; positivity
  have small (i : I) : δ i ≤ 1 := by
    unfold δ
    exact div_le_one_of_le₀ (by simp) (by positivity)
  obtain ⟨S, d, hS, hpre, hd, htest⟩ := common_tested_set_weighted hε P H δ
    (fun i j => Fin (2*j) → Fin (P i)) (fun i => (code i).ρ) (fun i => (code i).z)
    (fun i => i.1.property) (fun i => i.2.1.property) pos small
    (fun i => (code i).nonneg) (fun i => (code i).mass_le)
  refine ⟨S, d, hS, hpre, hd, ?_⟩
  intro p hp μ hμ hn hm
  refine weak_iff_fourier.mpr ?_
  intro h hh
  apply Metric.tendsto_nhds.mpr
  intro r hr
  obtain ⟨m, hm'⟩ := exists_nat_one_div_lt (half_pos hr)
  let i : I := (⟨p, hp⟩, ⟨h, hh⟩, m)
  have hδ : δ i < r/2 := hm'
  have ht := fourier_of_weighted_tests (h := h) (C := S) (code i).ρ (code i).z
    (code i).X hm hp (pos i) (half_pos hr) (code i).nonneg (code i).meas
    (code i).cover ((code i).dom hm (pos i)) (htest i)
  apply eventually_inf_principal.mpr
  filter_upwards [ht] with c hc hcS
  simp_rw [dist_zero_right, fourier_nat_mul]
  exact (hc hcS).trans_lt (by linarith)

/-- No set of natural density one works for all nonatomic invariant
probabilities, even when the base is prescribed in advance. -/
theorem density_one_impossible {p : ℕ} (hp : 2 ≤ p) {S : Set ℕ}
    (hd : Tendsto (fun M : ℕ => (((Finset.Icc 1 M).filter (· ∈ S)).card : ℝ) / M)
      atTop (𝓝 1)) :
    ∃ μ : Measure 𝕋, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
      MeasurePreserving (fun x => p • x) μ μ ∧
      ¬ (∀ f : C(𝕋, ℂ), Tendsto (fun c : ℕ => ∫ x, f (c • x) ∂μ)
        (atTop ⊓ Filter.principal S) (𝓝 (∫ x, f x ∂haarAddCircle))) := by
  obtain ⟨μ, hμ, hn, hm, hfail⟩ := density_one_obstruction hp hd
  refine ⟨μ, hμ, hn, hm, ?_⟩
  intro hw
  apply hfail
  simpa only [fourier_nat_mul, one_mul] using
    (weak_iff_fourier.mp hw 1 one_ne_zero)

end CommonDilations
