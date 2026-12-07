module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith

/-!
# Transfer of short orbit tests to Fourier coefficients

The length of a successful block can depend on the point. First bound the
length by D and decompose any orbit greedily, paying for one term at a bad
point. Invariance cancels the orbit length after integration. We then remove
the cutoff by dominated convergence.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace CommonDilations

section Blocking
variable {X : Type*} {T : X → X} {f : X → ℂ} {g : X → ℝ}

/-- A good block can be different at every starting point. Only the terminal
fragment, of length at most D, is left without its own bound. -/
theorem greedy_blocks (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, 0 ≤ g x) {D : ℕ}
    (hblock : ∀ x, ∃ l : ℕ, 0 < l ∧ l ≤ D ∧
      ‖birkhoffSum T f l x‖ ≤ birkhoffSum T g l x) (n : ℕ) (x : X) :
    ‖birkhoffSum T f n x‖ ≤ birkhoffSum T g n x + (D : ℝ) := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    obtain ⟨l, hl, hlD, hgood⟩ := hblock x
    by_cases hn : l ≤ n
    · have htail := ih (n-l) (by omega) (T^[l] x)
      have heq : n = l + (n-l) := by omega
      rw [heq, birkhoffSum_add_right_apply, birkhoffSum_add_right_apply, add_assoc]
      exact (norm_add_le _ _).trans (add_le_add hgood htail)
    · have hnonneg : 0 ≤ birkhoffSum T g n x :=
        Finset.sum_nonneg fun i _ => hg _
      calc
        ‖birkhoffSum T f n x‖ ≤ ∑ i ∈ Finset.range n, ‖f (T^[i] x)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun _ _ => hf _
        _ = (n : ℝ) := by simp
        _ ≤ (D : ℝ) := by exact_mod_cast (show n ≤ D by omega)
        _ ≤ _ := le_add_of_nonneg_left hnonneg

variable [MeasurableSpace X] {μ : Measure X}

private theorem integrable_orbit {E : Type*} [NormedAddCommGroup E] {v : X → E}
    (hT : MeasurePreserving T μ μ) (hv : Integrable v μ) (n : ℕ) :
    Integrable (birkhoffSum T v n) μ :=
  integrable_finsetSum (Finset.range n) (f := fun i => v ∘ T^[i])
    fun i _ => (hT.iterate i).integrable_comp_of_integrable hv

private theorem integral_orbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : X → E} (hT : MeasurePreserving T μ μ) (hv : Integrable v μ) (n : ℕ) :
    (∫ x, birkhoffSum T v n x ∂μ) = n • ∫ x, v x ∂μ := by
  have hcomp (i : ℕ) : (∫ x, v (T^[i] x) ∂μ) = ∫ x, v x ∂μ := by
    have hm := hT.iterate i
    have hv' : AEStronglyMeasurable v (μ.map T^[i]) := hm.map_eq.symm ▸ hv.aestronglyMeasurable
    exact (integral_map hm.measurable.aemeasurable hv').symm.trans (by rw [hm.map_eq])
  unfold birkhoffSum
  rw [integral_finsetSum _ (f := fun i x => v (T^[i] x))
    (fun i _ => (hT.iterate i).integrable_comp_of_integrable hv)]
  simp_rw [hcomp, Finset.sum_const, Finset.card_range]

/-- Integrate the greedy estimate and let the length of the full orbit grow. -/
theorem integral_le_of_blocks [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hfi : Integrable f μ) (hgi : Integrable g μ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, 0 ≤ g x) {D : ℕ}
    (hblock : ∀ x, ∃ l : ℕ, 0 < l ∧ l ≤ D ∧
      ‖birkhoffSum T f l x‖ ≤ birkhoffSum T g l x) :
    ‖∫ x, f x ∂μ‖ ≤ ∫ x, g x ∂μ := by
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt ((D : ℝ) / (‖∫ x, f x ∂μ‖ - ∫ x, g x ∂μ))
  have hc := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  have hbound := (norm_integral_le_integral_norm (μ := μ) (birkhoffSum T f n)).trans
    (integral_mono (integrable_orbit hT hfi n).norm
      ((integrable_orbit hT hgi n).add (integrable_const (D : ℝ)))
      (greedy_blocks hf hg hblock n))
  simp only [Pi.add_apply] at hbound
  rw [integral_orbit hT hfi, integral_add (integrable_orbit hT hgi n) (integrable_const _),
      integral_orbit hT hgi, integral_const] at hbound
  simp [nsmul_eq_mul] at hbound
  linarith only [hc, hbound]

private theorem test_measurable (hT : MeasurePreserving T μ μ) (hf : Measurable f)
    (u : ℝ) (l : ℕ) :
    MeasurableSet {x | ‖birkhoffSum T f l x‖ ≤ (l : ℝ) * u} :=
  measurableSet_le (Finset.measurable_fun_sum (Finset.range l)
    (f := fun i => f ∘ T^[i]) (fun i _ => hf.comp (hT.measurable.iterate i))).norm
      measurable_const

omit [MeasurableSpace X] in
private theorem ind_one_bound (s : Set X) (x : X) :
    ‖s.indicator (fun _ => (1 : ℝ)) x‖ ≤ 1 := by
  by_cases hx : x ∈ s <;> simp [hx]

variable [IsProbabilityMeasure μ]

/-- No measurable choice of lengths or uniform bound on lengths is needed.
The error is the mass of the points where every test fails. -/
theorem integral_le_bad_mass (hT : MeasurePreserving T μ μ) (hfm : Measurable f)
    (hf : ∀ x, ‖f x‖ ≤ 1) {u : ℝ} (hu : 0 ≤ u) :
    ‖∫ x, f x ∂μ‖ ≤ u + ∫ x, {x | ¬ ∃ l : ℕ, 0 < l ∧
      ‖birkhoffSum T f l x‖ ≤ (l : ℝ) * u}.indicator (fun _ => (1 : ℝ)) x ∂μ := by
  let B (D : ℕ) := {x | ¬ ∃ l : ℕ, 0 < l ∧ l ≤ D ∧
    ‖birkhoffSum T f l x‖ ≤ (l : ℝ) * u}
  let A := {x | ¬ ∃ l : ℕ, 0 < l ∧ ‖birkhoffSum T f l x‖ ≤ (l : ℝ) * u}
  let b (D : ℕ) := (B D).indicator (fun _ => (1 : ℝ))
  have hB (D : ℕ) : MeasurableSet (B D) := by
    change MeasurableSet {x | ∃ l : ℕ, 0 < l ∧ l ≤ D ∧
      ‖birkhoffSum T f l x‖ ≤ (l : ℝ) * u}ᶜ
    apply MeasurableSet.compl
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun l => (MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter (test_measurable hT hfm u l))
  have hbi (D : ℕ) : Integrable (b D) μ := (integrable_const _).indicator (hB D)
  have hb_lim : Tendsto (fun D => ∫ x, b D x ∂μ) atTop
      (𝓝 (∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun D => (hbi D).aestronglyMeasurable) (integrable_const _)
      (fun D => .of_forall (ind_one_bound (B D))) (.of_forall fun x => ?_)
    apply tendsto_nhds_of_eventually_eq
    by_cases hx : ∃ l : ℕ, 0 < l ∧ ‖birkhoffSum T f l x‖ ≤ (l : ℝ) * u
    · have ha : x ∉ A := fun h => h hx
      obtain ⟨l, hl, hl'⟩ := hx
      filter_upwards [eventually_ge_atTop l] with D hD
      have hh : x ∉ B D := fun h => h ⟨l, hl, hD, hl'⟩
      exact (Set.indicator_of_notMem hh _).trans (Set.indicator_of_notMem ha _).symm
    · apply Eventually.of_forall
      intro D
      have hh : x ∈ B D := fun ⟨l, hl, _, hl'⟩ => hx ⟨l, hl, hl'⟩
      exact (Set.indicator_of_mem hh _).trans (Set.indicator_of_mem (show x ∈ A from hx) (fun _ => (1 : ℝ))).symm
  apply ge_of_tendsto (hb_lim.const_add u)
  filter_upwards [eventually_ge_atTop 1] with D hD
  let g := fun x => u + b D x
  have hb (x : X) : 0 ≤ b D x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hgi : Integrable g μ := (integrable_const u).add (hbi D)
  have hge : (∫ x, g x ∂μ) = u + ∫ x, b D x ∂μ := by
    unfold g
    rw [integral_add (integrable_const _) (hbi D)]
    simp
  rw [← hge]
  have hfi := Integrable.of_bound hfm.aestronglyMeasurable 1 (μ := μ) (.of_forall hf)
  apply integral_le_of_blocks hT hfi hgi hf (fun x => add_nonneg hu (hb x)) (D := D)
  intro x
  by_cases hx : ∃ l : ℕ, 0 < l ∧ l ≤ D ∧ ‖birkhoffSum T f l x‖ ≤ (l : ℝ) * u
  · obtain ⟨l, hl, hlD, hsum⟩ := hx
    refine ⟨l, hl, hlD, hsum.trans ?_⟩
    calc
      (l : ℝ) * u = ∑ _i ∈ Finset.range l, u := by simp
      _ ≤ birkhoffSum T g l x :=
        Finset.sum_le_sum fun i _ => le_add_of_nonneg_right (hb _)
  · refine ⟨1, by decide, hD, ?_⟩
    rw [birkhoffSum_one_apply, birkhoffSum_one_apply]
    have hbx : b D x = 1 := Set.indicator_of_mem (show x ∈ B D from hx) _
    exact (hf x).trans (by simp [g, hbx, hu])

end Blocking

end CommonDilations
