module

public import CommonDilations.ThresholdLimit
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

@[expose] public section

open MeasureTheory Topology Filter Set AddCircle
open scoped Classical ENNReal
set_option autoImplicit false
namespace CommonDilations.Threshold
noncomputable section
local notation "T" => AddCircle (1 : ℝ)
local notation "P" => ProbabilityMeasure T

/-- A density-one set meets every progression of the form qℕ+1 arbitrarily far out. -/
theorem progression {C : Set ℕ}
    (hd : Tendsto (fun M : ℕ => (((Finset.Icc 1 M).filter (· ∈ C)).card : ℝ) / M)
      atTop (𝓝 1)) (q : ℕ) (hq : 0 < q) (N : ℕ) :
    ∃ k : ℕ, N ≤ k * q + 1 ∧ k * q + 1 ∈ C := by
  by_contra! he
  have hε : (1 : ℝ) - 1 / (2 * q) < 1 := sub_lt_self _ (by positivity)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hd.eventually (lt_mem_nhds hε))
  let l := M + N + 1
  let R := (2 * l) * q
  have hl : 0 < l := by unfold l; omega
  have hR : 2 * l ≤ R := Nat.le_mul_of_pos_right _ hq
  have hMl : M ≤ l := by unfold l; omega
  have hNl : N ≤ l := by unfold l; omega
  let A := (Finset.Icc 1 R).filter (· ∈ C)
  have hcard : l + A.card ≤ R := by
    have hmiss : l ≤ ((Finset.Icc 1 R) \ A).card := by
      rw [← Finset.card_range l]
      apply Finset.card_le_card_of_injOn (fun i => (l+i)*q+1)
      · intro i hi
        have hi' : i < l := Finset.mem_range.mp hi
        have hle : N ≤ (l+i)*q + 1 :=
          le_trans (hNl.trans <| (Nat.le_add_right _ i).trans
            (Nat.le_mul_of_pos_right _ hq)) (Nat.le_succ _)
        have hlt : (l+i)*q < R := Nat.mul_lt_mul_of_pos_right (by omega) hq
        simp only [A, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_filter]
        exact ⟨⟨by omega, hlt⟩, fun hh => he (l+i) hle hh.2⟩
      · intro i _ j _ hij
        exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right hq (Nat.succ.inj hij))
    have hs : A ⊆ Finset.Icc 1 R := Finset.filter_subset _ _
    have hsum := Finset.card_sdiff_add_card_eq_card hs
    rw [Nat.card_Icc] at hsum
    omega
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hh : (1 : ℝ) - 1 / (2 * q) < A.card / (R : ℝ) := hM R (by omega)
  rw [lt_div_iff₀ hRpos, sub_mul, one_mul, show 1 / (2 * q : ℝ) * (R : ℝ) = l by
    dsimp [R]; push_cast; field_simp] at hh
  have hw : (l : ℝ) + A.card ≤ R := by exact_mod_cast hcard
  linarith

def coeff (c : ℕ) (μ : P) : ℂ := ∫ x, AddCircle.fourier (c : ℤ) x ∂(μ : Measure T)

theorem continuous_coeff (c : ℕ) : Continuous (coeff c) := by
  refine continuous_iff_continuousAt.2 fun μ => ?_
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (tendsto_id (x := 𝓝 μ)) (BoundedContinuousFunction.mkOfCompact
      (AddCircle.fourier (c : ℤ) : C(AddCircle (1 : ℝ), ℂ)))

theorem coeff_return (μ : P) (c : ℕ)
    (h : (μ : Measure T).map (fun x => c • x) = μ) : coeff c μ = coeff 1 μ := by
  unfold coeff
  conv_rhs => rw [← h, integral_map (meas_mul _).aemeasurable
    (AddCircle.fourier _).continuous.aestronglyMeasurable]
  simp only [AddCircle.fourier_apply, Nat.cast_one, one_zsmul, natCast_zsmul]

def good (C : Set ℕ) (n : ℕ) : Set P := {μ |
    (‖coeff 1 μ‖ < 3/4 ∨ ∃ c ∈ C, n ≤ c ∧ 1/2 < ‖coeff c μ‖) ∧
    ∀ x : T, (μ : Measure T) {x} < (↑(n+1 : ℕ) : ℝ≥0∞)⁻¹}

lemma good_open (C : Set ℕ) (n : ℕ) : IsOpen (good C n) := by
  rw [isOpen_iff_mem_nhds]
  rintro μ ⟨hμ, hb⟩
  have hm := (atom_open (↑(n+1 : ℕ) : ℝ≥0∞)⁻¹).mem_nhds (x := μ) hb
  rcases hμ with h | ⟨c,hc,hn,h⟩
  · filter_upwards [hm, (isOpen_lt (continuous_coeff 1).norm
      (continuous_const (y := (3:ℝ)/4))).mem_nhds h] with ν ha hν
    exact ⟨Or.inl hν, ha⟩
  · filter_upwards [hm, (isOpen_lt (continuous_const (y := (1:ℝ)/2))
      (continuous_coeff c).norm).mem_nhds h] with ν ha hν
    exact ⟨Or.inr ⟨c,hc,hn,hν⟩, ha⟩

lemma good_dense {p : ℕ} (hp : 2 ≤ p) {C : Set ℕ}
    (hd : Tendsto (fun M : ℕ => (((Finset.Icc 1 M).filter (· ∈ C)).card : ℝ) / M)
      atTop (𝓝 1)) (n : ℕ) :
    Dense ((Subtype.val : (closure (seeds p)) → P) ⁻¹' good C n) := by
  intro μ
  apply closure_subtype.mpr
  refine closure_minimal ?_ isClosed_closure μ.property
  intro ν hν
  refine mem_closure_of_tendsto (avg_tendsto hp ν) ?_
  have hv : ∀ᶠ j : ℕ in atTop, (↑(j+2 : ℕ) : ℝ≥0∞)⁻¹ < (↑(n+1 : ℕ) : ℝ≥0∞)⁻¹ := by
    have hlim := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 2)
    exact hlim.eventually (gt_mem_nhds (ENNReal.inv_pos.mpr (by finiteness)))
  filter_upwards [hv] with j hj
  have hm := avg_mem hp j hν
  refine ⟨⟨avg p j ν, subset_closure hm⟩, ?_, rfl⟩
  change avg p j ν ∈ good C n
  refine ⟨?_, fun x => (avg_atom_le hp j ν x).trans_lt hj⟩
  apply or_iff_not_imp_left.mpr
  intro hb
  obtain ⟨q,hq,hq'⟩ := hm.2
  obtain ⟨k, hk, hk'⟩ := progression hd q hq n
  refine ⟨_, hk', hk, ?_⟩
  rw [coeff_return _ _ (hq' k)]
  exact lt_of_lt_of_le (by norm_num) (le_of_not_gt hb)

def zeroLaw : P := (Measure.dirac (0 : T)).toProbabilityMeasure

theorem zeroLaw_mem (p : ℕ) : zeroLaw ∈ seeds p := by
  refine ⟨?_, 1, by decide, fun k => ?_⟩ <;>
    simp only [zeroLaw, Measure.coe_toProbabilityMeasure, Measure.map_dirac, smul_zero]

theorem zeroLaw_coeff : ‖coeff 1 zeroLaw‖ = 1 := by
  rw [coeff, zeroLaw, Measure.coe_toProbabilityMeasure, integral_dirac,
    AddCircle.fourier_eval_zero, norm_one]

theorem preserves {p : ℕ} {μ : P} (hμ : μ ∈ closure (seeds p)) :
    MeasurePreserving (fun x => p • x) (μ : Measure T) (μ : Measure T) := by
  have hclosed : IsClosed {ν : P | ν.map (fun x => p • x) = ν} :=
    isClosed_eq (ProbabilityMeasure.continuous_map (continuous_const_smul _)) continuous_id
  have hsub : seeds p ⊆ {ν : P | ν.map (fun x => p • x) = ν} :=
    fun ν hν => ProbabilityMeasure.toMeasure_injective hν.1
  have heq : μ.map (fun x => p • x) = μ := closure_minimal hsub hclosed hμ
  exact ⟨meas_mul _, congrArg ProbabilityMeasure.toMeasure heq⟩

theorem noAtoms_of_null {μ : Measure T} [IsFiniteMeasure μ] (h : NullSingletonClass μ) :
    NoAtoms μ := by
  refine ⟨fun s hs => ?_⟩
  have hsx (x : T) : μ {x} < μ s := (h.measure_singleton x).trans_lt hs.pos
  choose U hU ho hu using fun x => Set.exists_isOpen_lt_of_lt _ _ (hsx x)
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x, hU x (mem_singleton x)⟩)
  have hzero (x : T) : μ (s ∩ U x) = 0 :=
    (hs.measure_eq_zero_or_eq inter_subset_left).resolve_right
      ((measure_mono inter_subset_right).trans_lt (hu x)).ne
  have hsub : s ⊆ ⋃ i ∈ I, s ∩ U i := by
    intro x hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hI (mem_univ x))
    exact mem_iUnion₂.mpr ⟨i,hi,hx,hxi⟩
  apply hs.measure_ne_zero
  apply measure_mono_null hsub
  exact nonpos_iff_eq_zero.mp ((measure_biUnion_finset_le _ _).trans (by simp [hzero]))

end
end CommonDilations.Threshold

namespace CommonDilations
open Threshold

theorem density_one_obstruction {p : ℕ} (hp : 2 ≤ p) {C : Set ℕ}
    (hd : Tendsto (fun M : ℕ => (((Finset.Icc 1 M).filter (· ∈ C)).card : ℝ) / M)
      atTop (𝓝 1)) :
    ∃ μ : Measure (AddCircle (1 : ℝ)), IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
      MeasurePreserving (fun x => p • x) μ μ ∧
      ¬ Tendsto (fun c : ℕ => ∫ x, AddCircle.fourier (c : ℤ) x ∂μ)
        (atTop ⊓ Filter.principal C) (𝓝 0) := by
  let Y := closure (seeds p)
  have : CompactSpace Y := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let U : Set Y := {ν | (3:ℝ)/4 < ‖coeff 1 ν.val‖}
  have hopen : IsOpen U := isOpen_lt continuous_const
    ((continuous_coeff 1).comp continuous_subtypeVal).norm
  have hU : U.Nonempty := by
    refine ⟨⟨zeroLaw,subset_closure (zeroLaw_mem p)⟩, ?_⟩
    change (3:ℝ)/4 < ‖coeff 1 zeroLaw‖
    rw [zeroLaw_coeff]
    norm_num
  have hD := dense_iInter_of_isOpen
    (fun n => (good_open C n).preimage (continuous_subtypeVal (p := (· ∈ Y))))
    (good_dense hp hd)
  obtain ⟨ν, hν, hgood⟩ := dense_iff_inter_open.mp hD U hopen hU
  change (3:ℝ)/4 < ‖coeff 1 ν.val‖ at hν
  have hall (n : ℕ) : ν.val ∈ good C n := mem_iInter.mp hgood n
  refine ⟨ν.val, inferInstance, ?_, preserves ν.property, ?_⟩
  · constructor
    intro x
    by_contra h
    have hx := pos_of_ne_zero h
    have hlim := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds hx)).exists
    exact lt_asymm ((hall n).2 x) hn
  · intro ht
    have hev : ∀ᶠ c in atTop ⊓ Filter.principal C, ‖coeff c ν.val‖ < 1/2 :=
      ht.norm.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨n,hn⟩ := eventually_atTop.mp (eventually_inf_principal.mp hev)
    obtain ⟨c,hc,hcn,hlarge⟩ := (hall n).1.resolve_left (not_lt.mpr hν.le)
    exact lt_asymm hlarge (hn c hcn hc)

theorem density_one_obstruction_noAtoms {p : ℕ} (hp : 2 ≤ p) {C : Set ℕ}
    (hd : Tendsto (fun M : ℕ => (((Finset.Icc 1 M).filter (· ∈ C)).card : ℝ) / M)
      atTop (𝓝 1)) :
    ∃ μ : Measure (AddCircle (1 : ℝ)), IsProbabilityMeasure μ ∧ NoAtoms μ ∧
      MeasurePreserving (fun x => p • x) μ μ ∧
      ¬ Tendsto (fun c : ℕ => ∫ x, AddCircle.fourier (c : ℤ) x ∂μ)
        (atTop ⊓ Filter.principal C) (𝓝 0) := by
  obtain ⟨μ, hμ, hn, hi, hf⟩ := density_one_obstruction hp hd
  exact ⟨μ, hμ, noAtoms_of_null hn, hi, hf⟩

end CommonDilations
