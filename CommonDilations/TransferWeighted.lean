module

public import CommonDilations.TransferRational
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Transfer with a summable family of exceptional words

At a fixed dilation an exceptional word can depend on the scale. We first
discard a summable tail of exceptional sets. Outside that tail every fixed
nontorsion point eventually passes one orbit test, with the threshold of
"eventually" depending freely on that point.
-/

public section
open Filter MeasureTheory Finset
open scoped Topology Classical

namespace CommonDilations
local notation "𝕋" => AddCircle (1 : ℝ)

section Estimate
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem union_tail_bound {B : ℕ → Set X} {b : ℕ → ℝ} (hb : Summable b)
    (hB : ∀ j, μ.real (B j) ≤ b j) :
    μ.real (⋃ j, B j) ≤ ∑' j, b j := by
  have hpos : ∀ j, 0 ≤ b j := fun j => measureReal_nonneg.trans (hB j)
  have h : μ (⋃ j, B j) ≤ ENNReal.ofReal (∑' j, b j) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hpos hb]
    apply (measure_iUnion_le B).trans
    apply tsum_le_tsum
    intro j
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.ofReal_le_ofReal (hB j)
  simpa only [Measure.real, ENNReal.toReal_ofReal (tsum_nonneg hpos)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

private theorem tends_to_zero_real {D : ℕ → Set X} (hD : ∀ c, MeasurableSet (D c))
    (h : ∀ᵐ x ∂μ, ∀ᶠ c in atTop, x ∉ D c) :
    Tendsto (fun c => μ.real (D c)) atTop (𝓝 0) := by
  have ht : Tendsto (fun c => ∫ x, (D c).indicator (fun _ => (1 : ℝ)) x ∂μ)
      atTop (𝓝 (∫ _x, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun c => (measurable_const.indicator (hD c)).aestronglyMeasurable)
      (integrable_const _) (fun c => .of_forall fun x => ?_) ?_
    · by_cases hx : x ∈ D c <;> simp [hx]
    filter_upwards [h] with x hx
    exact tendsto_nhds_of_eventually_eq (hx.mono fun c hc => Set.indicator_of_notMem hc _)
  simpa only [integral_indicator_const _ (hD _), smul_eq_mul, mul_one, integral_zero] using ht

/-- A countable family of exceptional sets can depend on c. After deleting
any sufficiently late tail of these sets the hypothesis is pointwise. -/
theorem transfer_with_exceptions {T : X → X} {F : ℕ → X → ℂ} {C : Set ℕ}
    {u ε : ℝ} {B : ℕ → ℕ → Set X} {b : ℕ → ℝ}
    (hT : MeasurePreserving T μ μ) (hfm : ∀ c, Measurable (F c))
    (hf : ∀ c x, ‖F c x‖ ≤ 1) (hu : 0 ≤ u) (he : 0 < ε)
    (hB : ∀ j c, MeasurableSet (B j c)) (hb : Summable b)
    (hbound : ∀ᶠ j in atTop, ∀ c ∈ C, μ.real (B j c) ≤ b j)
    (hg : ∀ J : ℕ, ∀ᵐ x ∂μ, ∀ᶠ c in atTop, c ∈ C → (∀ j ≥ J, x ∉ B j c) →
      ∃ l : ℕ, 0 < l ∧ ‖birkhoffSum T (F c) l x‖ ≤ (l : ℝ) * u) :
    ∀ᶠ c in atTop, c ∈ C → ‖∫ x, F c x ∂μ‖ ≤ u + ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  obtain ⟨J, hJ, ht⟩ := ((eventually_ge_atTop N).and
    ((tendsto_sum_nat_add b).eventually_lt_const (half_pos he))).exists
  let U (c : ℕ) := ⋃ j : ℕ, B (j+J) c
  have hU (c : ℕ) (hc : c ∈ C) : μ.real (U c) < ε / 2 := by
    refine lt_of_le_of_lt (union_tail_bound ((summable_nat_add_iff J).mpr hb) ?_) ht
    exact fun j => hN _ (by omega) c hc
  let A (c : ℕ) := {x | ¬ ∃ l : ℕ, 0 < l ∧ ‖birkhoffSum T (F c) l x‖ ≤ (l : ℝ) * u}
  have hA (c : ℕ) : MeasurableSet (A c) := by
    change MeasurableSet {x | ∃ l : ℕ, 0 < l ∧
      ‖birkhoffSum T (F c) l x‖ ≤ (l : ℝ) * u}ᶜ
    apply MeasurableSet.compl
    rw [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun l => ?_
    change MeasurableSet ({_x : X | 0 < l} ∩ {x | ‖birkhoffSum T (F c) l x‖ ≤ (l : ℝ) * u})
    apply (MeasurableSet.const _).inter
    exact measurableSet_le (Finset.measurable_fun_sum (Finset.range l)
      (f := fun i => F c ∘ T^[i]) (fun i _ => (hfm c).comp (hT.measurable.iterate i))).norm
        measurable_const
  let D (c : ℕ) := {x : X | c ∈ C} ∩ A c ∩ (U c)ᶜ
  have hD : ∀ c, MeasurableSet (D c) := fun c =>
    ((MeasurableSet.const _).inter (hA c)).inter (MeasurableSet.iUnion
      (fun j => hB (j+J) c)).compl
  have hd : ∀ᵐ x ∂μ, ∀ᶠ c in atTop, x ∉ D c := by
    filter_upwards [hg J] with x hx
    filter_upwards [hx] with c hc
    rintro ⟨⟨hcC, hfail⟩, hnot⟩
    apply hfail
    apply hc hcC
    intro j hj hbad
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact hnot (Set.mem_iUnion.mpr ⟨k, hbad⟩)
  filter_upwards [(tends_to_zero_real hD hd).eventually_lt_const (half_pos he)] with c hc
  intro hcC
  have hsub : A c ⊆ D c ∪ U c := by
    intro x hx
    by_cases hu' : x ∈ U c
    · exact Or.inr hu'
    exact Or.inl ⟨⟨hcC, hx⟩, hu'⟩
  have hsmall := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  have hmain := integral_le_bad_mass hT (hfm c) (hf c) hu
  change ‖∫ x, F c x ∂μ‖ ≤ u + ∫ x, (A c).indicator (fun _ => (1 : ℝ)) x ∂μ at hmain
  rw [integral_indicator_const _ (hA c), smul_eq_mul, mul_one] at hmain
  linarith only [hsmall, hc, hU c hcC, hmain]
end Estimate

section Prefixes
variable {Ω : Type*} [Fintype Ω] {μ : Measure 𝕋} [IsProbabilityMeasure μ]

private def badPrefix (μ : Measure 𝕋) (X : 𝕋 → Ω) (ρ : Ω → ℝ)
    (a : ℝ) (P : Ω → Prop) : Set 𝕋 :=
  {x | P (X x) ∧ μ.real {y | X y = X x} ≤ a * ρ (X x)}

omit [Fintype Ω] in
private theorem badPrefix_eq (μ : Measure 𝕋) (X : 𝕋 → Ω) (ρ : Ω → ℝ)
    (a : ℝ) (P : Ω → Prop) :
    badPrefix μ X ρ a P = ⋃ w : Ω, {x | X x = w} ∩
      {_x | P w ∧ μ.real {y | X y = w} ≤ a * ρ w} := by
  ext x
  simp [badPrefix]

private theorem badPrefix_measurable (μ : Measure 𝕋) (X : 𝕋 → Ω) (ρ : Ω → ℝ)
    (a : ℝ) (P : Ω → Prop) (hX : ∀ w, MeasurableSet {x | X x = w}) :
    MeasurableSet (badPrefix μ X ρ a P) := by
  rw [badPrefix_eq]
  exact MeasurableSet.iUnion fun w => (hX w).inter (MeasurableSet.const _)

private theorem badPrefix_measure (μ : Measure 𝕋) [IsProbabilityMeasure μ]
    (X : 𝕋 → Ω) (ρ : Ω → ℝ) (a : ℝ) (P : Ω → Prop)
    (ha : 0 ≤ a) (hρ : ∀ w, 0 ≤ ρ w) :
    μ.real (badPrefix μ X ρ a P) ≤ a * ∑ w, if P w then ρ w else 0 := by
  rw [badPrefix_eq, Finset.mul_sum]
  apply (measureReal_iUnion_fintype_le _).trans
  refine sum_le_sum fun w _ => ?_
  by_cases h : P w
  · rw [ite_eq_left h]
    by_cases h' : μ.real {y | X y = w} ≤ a * ρ w
    · exact (measureReal_mono Set.inter_subset_left).trans h'
    · simpa [h'] using mul_nonneg ha (hρ w)
  · simp [h]

end Prefixes

/-- The finite word test uses weights that need not be the actual prefix
law of μ. It only requires eventual domination along μ-almost every path. -/
theorem fourier_of_weighted_tests {μ : Measure 𝕋} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {p : ℕ} {h : ℤ} {C : Set ℕ} {Ω : ℕ → Type*} [∀ j, Fintype (Ω j)] {δ ε : ℝ}
    (ρ : ∀ j, Ω j → ℝ) (z : ∀ j, Ω j → 𝕋) (X : ∀ j, 𝕋 → Ω j)
    (hm : MeasurePreserving (fun x : 𝕋 => p • x) μ μ)
    (hp : 2 ≤ p) (hd : 0 < δ) (he : 0 < ε)
    (hρ : ∀ j w, 0 ≤ ρ j w) (hX : ∀ j w, MeasurableSet {x | X j x = w})
    (hcover : ∀ j x, dist x (z j (X j x)) ≤ 1 / ((p^j : ℕ) : ℝ)^2)
    (hcode : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, μ.real {y | X j y = X j x} ≤
      Real.exp ((j : ℝ) * δ ^ 2 / 256) * ρ j (X j x))
    (havoid : ∀ᶠ j : ℕ in atTop, ∀ c ∈ C,
      (∑ w, if c ∈ badScale p (p^j) (j/2) h δ {z j w} then ρ j w else 0)
        ≤ Real.exp (-(j : ℝ) * δ ^ 2 / 128)) :
    ∀ᶠ c in atTop, c ∈ C → ‖∫ x, AddCircle.fourier (h * (c : ℤ)) x ∂μ‖ ≤ δ + ε := by
  let a (j : ℕ) := Real.exp ((j : ℝ) * δ ^ 2 / 256)
  let b (j : ℕ) := Real.exp (-(δ ^ 2 / 256)) ^ j
  let P (j c : ℕ) (w : Ω j) := c ∈ badScale p (p^j) (j/2) h δ {z j w}
  -- Charge a word only when its true mass satisfies the code bound.
  let B (j c : ℕ) := badPrefix μ (X j) (ρ j) (a j) (P j c)
  have hB (j c : ℕ) : MeasurableSet (B j c) :=
    badPrefix_measurable _ _ _ _ _ (hX j)
  have hb : Summable b :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  have hbound : ∀ᶠ j in atTop, ∀ c ∈ C, μ.real (B j c) ≤ b j := by
    filter_upwards [havoid] with j hj
    intro c hc
    have ha : 0 ≤ a j := (Real.exp_pos _).le
    apply (badPrefix_measure μ (X j) (ρ j) (a j) (P j c) ha (hρ j)).trans
    apply (mul_le_mul_of_nonneg_left (hj c hc) ha).trans_eq
    unfold a b
    rw [← Real.exp_add, ← Real.exp_natCast_mul]
    congr 1
    ring
  have he' := half_pos he
  rw [show δ + ε = δ + ε / 2 + ε / 2 by linarith]
  refine transfer_with_exceptions (F := fun c x => AddCircle.fourier (h * (c : ℤ)) x)
    hm (fun c => (AddCircle.fourier _).continuous.measurable)
    (fun c x => by rw [AddCircle.fourier_apply, Circle.norm_coe])
    (add_nonneg hd.le he'.le) he' hB hb hbound ?_
  intro J
  filter_upwards [ae_nontorsion μ, hcode] with x hx hdom
  -- For each x, the test only needs the one center chosen by the prefix of x.
  let Cx := {c | c ∈ C ∧ ∀ j ≥ J, x ∉ B j c}
  let E (j : ℕ) : Finset 𝕋 := {z j (X j x)}
  have hgood : ∀ᶠ j : ℕ in atTop, ∀ c ∈ Cx, c ∉ badScale p (p^j) (j/2) h δ (E j) := by
    filter_upwards [eventually_ge_atTop J, hdom] with j hj hj'
    intro c hc hbad
    exact hc.2 j hj ⟨hbad, hj'⟩
  have hL : ∀ᶠ j : ℕ in atTop, 0 < j/2 ∧ 2 * (j/2) ≤ j := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with j hj
    omega
  have hcov : ∀ᶠ j in atTop, ∃ y ∈ E j, dist x y ≤ 1 / ((p^j : ℕ) : ℝ)^2 :=
    .of_forall fun j => ⟨z j (X j x), mem_singleton_self _, hcover j x⟩
  filter_upwards [pointwise_of_common_tests (L := fun j => j / 2) hp he' hL hgood hx hcov]
    with c hc
  intro hcC hnone
  simpa only [birkhoffSum, smul_iterate] using hc ⟨hcC, hnone⟩

end CommonDilations
