module

public import CommonDilations.ThresholdAverage

@[expose] public section

open MeasureTheory Topology Filter Set AddCircle
open scoped Classical ENNReal
set_option autoImplicit false
namespace CommonDilations.Threshold
noncomputable section
local notation "T" => AddCircle (1 : ℝ)
local notation "P" => ProbabilityMeasure T

lemma norm_shift_sum_le {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    ∑ i ∈ Finset.range (n+2), ‖shift p n i‖ ≤ 1 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hd : 0 < (p : ℝ)^(n+2) - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by linarith) (by omega))
  have hu : ‖u p n‖ ≤ 1 / ((p : ℝ)^(n+2) - 1) := by
    unfold u
    rw [Nat.cast_pred (show 0 < p^(n+2) by have := den_pos hp n; omega), Nat.cast_pow]
    refine le_trans (QuotientAddGroup.norm_mk_le_norm) ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    ∑ i ∈ Finset.range (n+2), ‖shift p n i‖
      ≤ ∑ i ∈ Finset.range (n+2), ((p : ℝ)^i * (1 / ((p : ℝ)^(n+2) - 1))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [shift]
        refine norm_nsmul_le.trans ?_
        rw [Nat.cast_pow]
        exact mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ 1 := by
      rw [← Finset.sum_mul, ← mul_div_assoc, mul_one, div_le_iff₀ hd, one_mul]
      have h := geom_sum_mul (p : ℝ) (n+2)
      rw [← h]
      exact le_mul_of_one_le_right (by positivity) (by linarith)

lemma integral_translate_le (μ : P) (f : T → ℝ) {L : NNReal} (hf : LipschitzWith L f) (z : T) :
    ‖(∫ x, f x ∂translate μ z) - ∫ x, f x ∂(μ : Measure T)‖ ≤ L * ‖z‖ := by
  have hc : Continuous fun x => f (z+x) := hf.continuous.comp (continuous_const.add continuous_id)
  rw [translate, integral_map (meas_trans z).aemeasurable hf.continuous.aestronglyMeasurable,
    ← integral_sub (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have hbound : ∀ᵐ x ∂(μ : Measure T), ‖f (z+x) - f x‖ ≤ (L : ℝ) * ‖z‖ := by
    refine Eventually.of_forall fun x => ?_
    simpa only [dist_eq_norm_sub, add_sub_cancel_right] using hf.dist_le_mul (z+x) x
  simpa using norm_integral_le_of_norm_le_const hbound

lemma integral_avg_le {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (μ : P)
    (f : T → ℝ) {L : NNReal} (hf : LipschitzWith L f) :
    ‖(∫ x, f x ∂(avg p n μ : Measure T)) - ∫ x, f x ∂(μ : Measure T)‖ ≤
      (↑(n+2 : ℕ) : ℝ)⁻¹ * L := by
  let I := ∫ x, f x ∂(μ : Measure T)
  let J (i : ℕ) := ∫ x, f x ∂translate μ (shift p n i)
  have hI (i : ℕ) (_ : i ∈ Finset.range (n+2)) : Integrable f (translate μ (shift p n i)) :=
    hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hn : (↑(n+2 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [avg, ProbabilityMeasure.coe_mk, integral_smul_measure, integral_finsetSum_measure hI,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  have hsum : (↑(n+2 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n+2), J i - I =
      (↑(n+2 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n+2), (J i - I) := by
    rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      inv_mul_cancel_left₀ hn]
  rw [hsum, norm_mul, Real.norm_of_nonneg (by positivity : (↑(n+2 : ℕ) : ℝ)⁻¹ ≥ 0)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum
    (fun i _ => integral_translate_le μ f hf (shift p n i))).trans (by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (by positivity) (norm_shift_sum_le hp n))

theorem avg_tendsto {p : ℕ} (hp : 2 ≤ p) (μ : P) :
    Tendsto (fun n => avg p n μ) atTop (𝓝 μ) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f _ ⟨L, hf⟩
  have h0 : Tendsto (fun n : ℕ => (↑(n+2 : ℕ) : ℝ)⁻¹ * L) atTop (𝓝 0) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
    simpa only [Function.comp_def, Pi.inv_apply, zero_mul] using (h.inv_tendsto_atTop.mul_const (L : ℝ))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ => norm_nonneg _) (fun n => integral_avg_le hp n μ f hf))

/-- Small singleton masses are an open condition in the weak topology.
Use the closed-set inequality on a fixed closed neighbourhood of a moving point. -/
theorem atom_open (b : ℝ≥0∞) :
    IsOpen {μ : P | ∀ x : T, (μ : Measure T) {x} < b} := by
  let F : Set (P × T) := {v | b ≤ (v.1 : Measure T) {v.2}}
  have hF : IsClosed F := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨μ,x⟩ hx
    have hlt : (μ : Measure T) {x} < b := lt_of_not_ge hx
    obtain ⟨U, hsub, hU, hUb⟩ := Set.exists_isOpen_lt_of_lt _ _ hlt
    obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (hU.mem_nhds (hsub (mem_singleton x)))
    have h1 : ∀ᶠ v : P × T in 𝓝 (μ,x), (v.1 : Measure T) (Metric.closedBall x r) < b :=
      eventually_lt_of_limsup_lt
        ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
          (continuous_fst.tendsto (μ,x)) Metric.isClosed_closedBall).trans_lt
          ((measure_mono hrU).trans_lt hUb))
    have h2 : ∀ᶠ v : P × T in 𝓝 (μ,x), v.2 ∈ Metric.closedBall x r :=
      (continuous_snd.tendsto (μ,x)) (Metric.closedBall_mem_nhds x hr)
    filter_upwards [h1, h2] with v hv hw
    exact not_le_of_gt ((measure_mono (singleton_subset_iff.mpr hw)).trans_lt hv)
  have heq : {μ : P | ∀ x : T, (μ : Measure T) {x} < b} = (Prod.fst '' F)ᶜ := by
    ext μ
    simp [F]
  rw [heq]
  exact (hF.isCompact.image continuous_fst).isClosed.isOpen_compl

end
end CommonDilations.Threshold
