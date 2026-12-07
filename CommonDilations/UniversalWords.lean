module

public import CommonDilations.IntegratedCode
public import CommonDilations.Universal
public import CommonDilations.Prediction
public import CommonDilations.Grouping
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A single prefix code for all stationary processes

For a prescribed error in rate, the exceptional probability is bounded
by the loss in the expected code length of an independent block model.
This loss per letter approaches zero as the block length grows. No
ergodic decomposition or choice of a typical ergodic component is needed.
-/

@[expose] public section

open Filter Finset Real MeasureTheory
open scoped Topology

namespace CommonDilations.Coding

/-- The near-minimal block length only depends on the distribution. -/
private theorem near_infimum (H : ℕ → ℝ) (hH : ∀ n, 0 ≤ H n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : ℝ) (b : ℕ), 0 < b ∧ (∀ n : ℕ, h * n ≤ H n) ∧ H b ≤ h * b + ε * b := by
  let rate (i : ℕ) := H (i+1) / ((i+1 : ℕ) : ℝ)
  have hb : BddBelow (Set.range rate) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact div_nonneg (hH _) (Nat.cast_nonneg _)
  obtain ⟨i,hi⟩ := exists_lt_of_ciInf_lt
    (show (⨅ i, rate i) < (⨅ i, rate i) + ε from lt_add_of_pos_right _ hε)
  refine ⟨⨅ i, rate i, i+1, Nat.succ_pos i, ?_, ?_⟩
  · rintro (_|n)
    · simpa using hH 0
    · exact (le_div_iff₀ (by positivity : (0:ℝ) < ((n+1 : ℕ) : ℝ))).mp (ciInf_le hb n)
  · rw [← add_mul]
    exact (div_le_iff₀ (by positivity : (0:ℝ) < ((i+1 : ℕ) : ℝ))).mp hi.le

/-- A fixed positive constant at a block boundary costs a negligible
fraction of a sufficiently long word. -/
private theorem boundary {b : ℕ} {D η : ℝ} (hD : 0 < D) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ∀ t : ℝ, exp (t + 2 * (η * b / 4) * (n/b : ℕ)) ≤ exp (η * n) * (D * exp t) := by
  have he : ∀ᶠ n : ℕ in atTop, -log D / (η/2) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [he] with n hn t
  have hm : (b : ℝ) * ((n/b : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.mul_div_le n b
  have h := (div_le_iff₀ (by positivity : (0:ℝ) < η/2)).mp hn
  have hd : D * exp t = exp (log D + t) := by rw [exp_add, exp_log hD]
  rw [hd, ← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hm hη.le]

variable {A Ω : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
  [MeasurableSingletonClass A] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} {X : Ω → A}

private theorem select_predictor {B : Type} [Fintype B] [Nonempty B] [MeasurableSpace B]
    [MeasurableSingletonClass B] {Y : Ω → B} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hY : Measurable Y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : B → ℚ, (∀ a, 0 < q a) ∧ (∑ a, q a ≤ 1) ∧
      -(∫ x, log (q (Y x) : ℝ) ∂μ) ≤ Information.entropy (Information.pmass μ Y) + δ := by
  obtain ⟨q,hq,hq',hq''⟩ := exists_prediction (Information.pmass μ Y)
    (Information.pmass_nonneg _ _) (Information.pmass_sum μ hY) hδ
  refine ⟨q,hq,hq',?_⟩
  rw [← integral_neg, Information.integral_eq_finite hY (fun a => -log (q a : ℝ))]
  exact hq''

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] [IsProbabilityMeasure μ] in
private theorem exceptional_subset
    {ρ : ∀ n : ℕ, (Fin n → A) → ℝ} {η D : ℝ}
    (hη : 0 < η) (hD : 0 < D) {b : ℕ} (hb : 0 < b) {q : (Fin b → A) → ℚ}
    (hdom : ∀ n : ℕ, ∀ x : Ω,
      D * exp (birkhoffSum (T^[b]) (fun y => log (q (word T X b y) : ℝ)) (n/b) x) ≤
        ρ n (word T X n x))
    (hprefix : ∀ n : ℕ, ∀ x : Ω, mass μ T X n (word T X n x) ≤
      mass μ (T^[b]) (word T X b) (n/b) (word (T^[b]) (word T X b) (n/b) x)) :
    {x | ¬ ∀ᶠ n in atTop, mass μ T X n (word T X n x) ≤ exp (η*n) * ρ n (word T X n x)}
      ⊆ {x | ∃ᶠ k in atTop, exp (birkhoffSum (T^[b]) (fun y => log (q (word T X b y) : ℝ)) k x +
        2 * (η*b/4) * k) ≤ mass μ (T^[b]) (word T X b) k (word (T^[b]) (word T X b) k x)} := by
  intro x hx
  have hbad : ∃ᶠ n in atTop, ¬ mass μ T X n (word T X n x) ≤ exp (η*n) * ρ n (word T X n x) :=
    not_eventually.mp hx
  refine (Nat.tendsto_div_const_atTop hb.ne').frequently ?_
  refine (hbad.and_eventually (boundary (b := b) hD hη)).mono ?_
  intro n hn
  exact (hn.2 _).trans ((mul_le_mul_of_nonneg_left (hdom n x) (exp_pos _).le).trans
    ((not_le.mp hn.1).le.trans (hprefix n x)))

/-- A single family of weights works for all invariant laws and all finite-valued
measurable observations. Outside a null set its loss relative to the true cylinder
probability is eventually bounded by any prescribed positive rate. -/
theorem universal_words (A : Type) [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] :
    ∃ ρ : ∀ n : ℕ, (Fin n → A) → ℝ, (∀ n w, 0 < ρ n w) ∧
      (∀ n, ∑ w, ρ n w ≤ 1) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {T : Ω → Ω} {X : Ω → A}, MeasurePreserving T μ μ → Measurable X →
        ∀ η : ℝ, 0 < η → ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
          μ.real {y | word T X n y = word T X n x} ≤ exp (η*n) * ρ n (word T X n x) := by
  obtain ⟨ρ,hρ,hρsum,hdom⟩ := exists_universal A
  refine ⟨ρ,hρ,hρsum,?_⟩
  intro Ω _ μ _ T X hT hX η hη
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm (le_of_forall_pos_le_add ?_) measureReal_nonneg
  intro ε hε
  rw [zero_add]
  -- Choose one near-optimal block length for the given error in probability.
  let e := η * ε / 16
  have he : 0 < e := by unfold e; positivity
  obtain ⟨h,b,hb,hlo,hhi⟩ := near_infimum
    (fun n => Information.entropy (mass μ T X n)) (entropy_mass_nonneg μ hT.measurable hX) he
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hδ : 0 < e * b := mul_pos he hb'
  have hτ : 0 < η * b / 4 := by positivity
  have hY := measurable_word hT.measurable hX b
  obtain ⟨q,hq,hqsum,hqcost⟩ := select_predictor μ hY hδ
  change -(∫ x, log (q (word T X b x) : ℝ) ∂μ) ≤ Information.entropy (mass μ T X b) + e * b at hqcost
  obtain ⟨D,hD,hmodel⟩ := hdom b hb q hq hqsum
  have hlower (k : ℕ) : (h * b) * k ≤ Information.entropy (mass μ (T^[b]) (word T X b) k) := by
    rw [group_entropy μ hT.measurable hX]
    have hk := hlo (k*b)
    rw [Nat.cast_mul] at hk
    exact le_trans (le_of_eq (by ring)) hk
  have hcast : (∑ a, (q a : ℝ)) ≤ 1 := by exact_mod_cast hqsum
  have hf := integrated_code_frequently (hT.iterate b) hY
    (fun a => Rat.cast_pos.mpr (hq a)) hcast hlower hδ hτ
  have hcomp (n : ℕ) (x : Ω) :
      D * exp (birkhoffSum (T^[b]) (fun y => log (q (word T X b y) : ℝ)) (n/b) x) ≤
        ρ n (word T X n x) := by
    rw [← group_prod T X q hq n x]
    exact hmodel n _
  have hsub := exceptional_subset hη hD hb hcomp (group_mass_le μ hT.measurable hX b)
  refine (measureReal_mono hsub).trans ?_
  apply le_of_mul_le_mul_left _ hτ
  refine hf.trans ?_
  have he' : 3 * (e * (b : ℝ)) ≤ (η * b / 4) * ε := by
    unfold e
    linarith [mul_pos (mul_pos hη hε) hb']
  linarith only [hhi,hqcost,he']

end CommonDilations.Coding
