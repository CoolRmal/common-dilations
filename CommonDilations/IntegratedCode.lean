module

public import CommonDilations.Information
public import CommonDilations.FourierCode
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A probability bound for unusually short descriptions

A finite-word comparison by greedy parsing is integrated first. Invariance
evaluates the two orbit sums without any pointwise ergodic theorem. Taking
the union of the finite tests controls the probability of infinitely many
exceptional prefixes.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Finset
open scoped Topology
namespace CommonDilations.Coding

open Information

variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → Ω} {X : Ω → A}

/-- Distribution of the first n observations of the system. -/
def mass (μ : Measure Ω) (T : Ω → Ω) (X : Ω → A) (n : ℕ) (w : Fin n → A) :=
  pmass μ (word T X n) w

theorem mass_nonneg (μ : Measure Ω) (T : Ω → Ω) (X : Ω → A)
    (n : ℕ) (w : Fin n → A) : 0 ≤ mass μ T X n w :=
  pmass_nonneg μ _ _

private theorem integrable_orbit {f : Ω → ℝ} (hT : MeasurePreserving T μ μ)
    (hf : Integrable f μ) (n : ℕ) : Integrable (birkhoffSum T f n) μ :=
  integrable_finsetSum (Finset.range n) (f := fun i => f ∘ T^[i])
    fun i _ => (hT.iterate i).integrable_comp_of_integrable hf

private theorem integral_orbit {f : Ω → ℝ} (hT : MeasurePreserving T μ μ)
    (hf : Integrable f μ) (n : ℕ) :
    (∫ x, birkhoffSum T f n x ∂μ) = (n : ℝ) * ∫ x, f x ∂μ := by
  have hcomp (i : ℕ) : (∫ x, f (T^[i] x) ∂μ) = ∫ x, f x ∂μ := by
    have hm := hT.iterate i
    have hf' : AEStronglyMeasurable f (μ.map T^[i]) := hm.map_eq.symm ▸ hf.aestronglyMeasurable
    exact (integral_map hm.measurable.aemeasurable hf').symm.trans (by rw [hm.map_eq])
  unfold birkhoffSum
  rw [integral_finsetSum _ (f := fun i x => f (T^[i] x))
    (fun i _ => (hT.iterate i).integrable_comp_of_integrable hf)]
  simp_rw [hcomp, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

variable [MeasurableSpace A]

theorem measurable_word (hT : Measurable T) (hX : Measurable X) (n : ℕ) :
    Measurable (word T X n) :=
  Measurable.of_eval fun i => hX.comp (hT.iterate i.val)

variable [IsProbabilityMeasure μ] [Fintype A] [MeasurableSingletonClass A]
    {q : A → ℝ} {h δ τ : ℝ}

theorem mass_sum (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hT : Measurable T) (hX : Measurable X) (n : ℕ) :
    ∑ w, mass μ T X n w = 1 :=
  pmass_sum μ (measurable_word hT hX n)

theorem entropy_mass_nonneg (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hT : Measurable T) (hX : Measurable X) (n : ℕ) :
    0 ≤ entropy (mass μ T X n) :=
  entropy_nonneg (mass_nonneg _ _ _ n) (mass_sum μ hT hX n).le

theorem measurable_gain (μ : Measure Ω) (hT : Measurable T) (hX : Measurable X)
    (q : A → ℝ) (τ : ℝ) (k : ℕ) :
    MeasurableSet {x | exp (birkhoffSum T (fun y => log (q (X y))) k x + 2 * τ * k)
      ≤ mass μ T X k (word T X k x)} := by
  have hm := (measurable_of_finite (fun a => log (q a))).comp hX
  have hb : Measurable (birkhoffSum T (fun y => log (q (X y))) k) :=
    Finset.measurable_fun_sum (range k) (f := fun i x => log (q (X (T^[i] x))))
      (fun i _ => hm.comp (hT.iterate i))
  exact measurableSet_le (hb.add measurable_const).exp
    ((measurable_of_finite _).comp (measurable_word hT hX k))

theorem integrated_code (hT : MeasurePreserving T μ μ) (hX : Measurable X)
    (hq : ∀ a, 0 < q a) (hq' : ∑ a, q a ≤ 1)
    (hh : ∀ n : ℕ, h * n ≤ entropy (mass μ T X n))
    (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ M : ℕ, τ * μ.real {x | ∃ k : ℕ, N ≤ k ∧ k ≤ M ∧
      exp (birkhoffSum T (fun y => log (q (X y))) k x + 2 * τ * k) ≤
        mass μ T X k (word T X k x)} ≤ -(∫ x, log (q (X x)) ∂μ) - h + δ := by
  obtain ⟨N,Q,hQ,hQ1,hparse⟩ := parse_code T X hq hq' (mass_nonneg μ T X)
    (fun n => (mass_sum μ hT.measurable hX n).le) hδ hτ
  refine ⟨N,fun M => ?_⟩
  let E := {x | ∃ k : ℕ, N ≤ k ∧ k ≤ M ∧
      exp (birkhoffSum T (fun y => log (q (X y))) k x + 2 * τ * k) ≤
        mass μ T X k (word T X k x)}
  have he : MeasurableSet E := by
    unfold E
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun k => (MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter (measurable_gain μ hT.measurable hX q τ k))
  let g := E.indicator (fun _ => (1 : ℝ))
  have hg : ∀ x, g x ≤ 1 := by
    intro x
    by_cases hx : x ∈ E <;> simp [g, hx]
  have hp := hparse M g hg (fun x hx => by
    by_contra hmem
    have hne : x ∉ E := hmem
    simp [g, hne] at hx)
  have hgi : Integrable g μ := (integrable_const _).indicator he
  have hgm : (∫ x, g x ∂μ) = μ.real E := integral_indicator_one he
  have hfi := integrable_finite (μ := μ) hX (fun a => log (q a))
  have hc (n : ℕ) :
      (n : ℝ) * ((∫ x, log (q (X x)) ∂μ) + τ * μ.real E - δ + h) ≤ τ * M := by
    have hword := measurable_word hT.measurable hX n
    have hf' := integrable_orbit hT hfi n
    have hg' := (integrable_orbit hT hgi n).const_mul τ
    have ho := integral_mono (((hf'.add hg').sub (integrable_const (δ * n))).sub
      (integrable_const (τ * M))) (integrable_finite (μ := μ) hword (fun w => log (Q n w))) (hp n)
    simp only [Pi.sub_apply, Pi.add_apply] at ho
    have hfg : Integrable (fun x => birkhoffSum T (fun w => log (q (X w))) n x +
        τ * birkhoffSum T g n x) μ := hf'.add hg'
    have hfg' : Integrable (fun x => birkhoffSum T (fun w => log (q (X w))) n x +
        τ * birkhoffSum T g n x - δ * n) μ := hfg.sub (integrable_const _)
    rw [integral_sub hfg' (integrable_const _),
      integral_sub hfg (integrable_const _), integral_add hf' hg',
      integral_const_mul, integral_orbit hT hfi, integral_orbit hT hgi, hgm] at ho
    simp only [integral_const, probReal_univ, one_smul] at ho
    have hi := ho.trans (expect_log_le μ hword (hQ n) (hQ1 n))
    change _ ≤ -entropy (mass μ T X n) at hi
    linarith only [hi,hh n]
  change τ * μ.real E ≤ _
  by_contra! hbad
  have hu : 0 < (∫ x, log (q (X x)) ∂μ) + τ * μ.real E - δ + h := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((τ * M) /
    ((∫ x, log (q (X x)) ∂μ) + τ * μ.real E - δ + h))
  exact (not_lt_of_ge (hc n)) ((div_lt_iff₀ hu).mp hn)

/-- The same estimate remains valid if no upper cut-off on the length is imposed. -/
theorem integrated_code_tail (hT : MeasurePreserving T μ μ) (hX : Measurable X)
    (hq : ∀ a, 0 < q a) (hq' : ∑ a, q a ≤ 1)
    (hh : ∀ n : ℕ, h * n ≤ entropy (mass μ T X n))
    (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ N : ℕ, τ * μ.real {x | ∃ k : ℕ, N ≤ k ∧
      exp (birkhoffSum T (fun y => log (q (X y))) k x + 2 * τ * k) ≤
        mass μ T X k (word T X k x)} ≤ -(∫ x, log (q (X x)) ∂μ) - h + δ := by
  obtain ⟨N,hN⟩ := integrated_code hT hX hq hq' hh hδ hτ
  let B (M : ℕ) := {x | ∃ k : ℕ, N ≤ k ∧ k ≤ M ∧
      exp (birkhoffSum T (fun y => log (q (X y))) k x + 2 * τ * k) ≤
        mass μ T X k (word T X k x)}
  have hB : Monotone B := by
    intro M L hML x hx
    obtain ⟨k,hk,hle,hs⟩ := hx
    exact ⟨k,hk,hle.trans hML,hs⟩
  have hsubset : {x | ∃ k : ℕ, N ≤ k ∧
      exp (birkhoffSum T (fun y => log (q (X y))) k x + 2 * τ * k) ≤
        mass μ T X k (word T X k x)} ⊆ ⋃ M, B M := by
    rintro x ⟨k,hk,hs⟩
    exact Set.mem_iUnion.mpr ⟨k,k,hk,le_rfl,hs⟩
  have hb : Tendsto (fun M => μ.real (B M)) atTop (𝓝 (μ.real (⋃ M, B M))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iUnion_atTop (μ := μ) hB)
  exact ⟨N,(mul_le_mul_of_nonneg_left (measureReal_mono hsubset) hτ.le).trans
    (le_of_tendsto (hb.const_mul τ) (.of_forall hN))⟩

/-- Bound the measure of trajectories with infinitely many unusually cheap
prefixes, in terms of the one-letter code cost and the entropy lower bound. -/
theorem integrated_code_frequently (hT : MeasurePreserving T μ μ) (hX : Measurable X)
    (hq : ∀ a, 0 < q a) (hq' : ∑ a, q a ≤ 1)
    (hh : ∀ n : ℕ, h * n ≤ entropy (mass μ T X n))
    (hδ : 0 < δ) (hτ : 0 < τ) :
    τ * μ.real {x | ∃ᶠ k in atTop,
      exp (birkhoffSum T (fun y => log (q (X y))) k x + 2 * τ * k) ≤
        mass μ T X k (word T X k x)} ≤ -(∫ x, log (q (X x)) ∂μ) - h + δ := by
  obtain ⟨N,hN⟩ := integrated_code_tail hT hX hq hq' hh hδ hτ
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hτ.le) hN
  intro x hx
  exact frequently_atTop.mp hx N

end CommonDilations.Coding
