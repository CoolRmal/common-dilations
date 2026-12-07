module

public import CommonDilations.LacunaryPeriod

/-!
# Simultaneously controlling weighted tests

For a fixed label and scale, retain a dilation if the total weight of its
failed single-center tests is sufficiently small. Averaging over a prefix
and applying the elementary finite Markov bound costs only the reciprocal
of that threshold. No cardinality constraint on the labels is needed
within an individual finite list.
-/

@[expose] public section

open Filter Finset
open scoped Topology Classical
noncomputable section

namespace CommonDilations
local notation "𝕋" => AddCircle (1 : ℝ)

private def geometricBudget (p : ℕ) (δ : ℝ) (j : ℕ) : ℝ :=
  (4 * ((4:ℝ) * p ^ 2 + 1)) * Real.exp (-(δ ^ 2 / 128)) ^ j

private theorem geometricBudget_summable (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Summable (geometricBudget p δ) := by
  have hs := summable_geometric_of_lt_one (Real.exp_pos (-(δ ^ 2 / 128))).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  exact hs.mul_left _

private theorem frequency_fits {p : ℕ} (hp : 2 ≤ p) (h : ℤ) :
    ∀ᶠ j : ℕ in atTop, h.natAbs * p^(j/2) < p^j := by
  filter_upwards [eventually_ge_atTop (2 * h.natAbs)] with j hj
  have hph : h.natAbs < p^(j - j/2) := by
    exact lt_of_le_of_lt (show h.natAbs ≤ j - j/2 by omega) (Nat.lt_pow_self hp)
  have hpos : 0 < p := by omega
  calc
    _ < p^(j - j/2) * p^(j/2) := Nat.mul_lt_mul_of_pos_right hph (pow_pos hpos _)
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]

private theorem geometricBudget_bound {p j : ℕ} {δ a : ℝ} (hj : 2 ≤ j)
    (hc : a ≤ Real.exp (j * δ ^ 2 / 128)) :
    a * (4 * (p : ℝ)^2 + 1) * (4 * Real.exp (-(↑(j/2 : ℕ) : ℝ) * δ^2 / 16)) ≤
      geometricBudget p δ j := by
  have hfrac : (j : ℝ) ≤ 4 * (↑(j/2 : ℕ) : ℝ) := by
    exact_mod_cast (show j ≤ 4 * (j/2) by omega)
  have he : Real.exp (j * δ ^ 2 / 128) * Real.exp (-(↑(j/2 : ℕ) : ℝ) * δ^2 / 16)
      ≤ Real.exp (-(δ ^ 2 / 128)) ^ j := by
    rw [← Real.exp_add, ← Real.exp_natCast_mul, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hfrac (sq_nonneg δ)]
  unfold geometricBudget
  calc
    _ = 4 * (4 * (p : ℝ)^2 + 1) *
        (a * Real.exp (-(↑(j/2 : ℕ) : ℝ) * δ^2 / 16)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans he) (by positivity)

section Weighted
variable {Ω : Type*} [Fintype Ω]

private def heavy (A : Ω → Set ℕ) (ρ : Ω → ℝ) (t : ℝ) : Set ℕ :=
  {n | t < ∑ w, if n ∈ A w then ρ w else 0}

private theorem heavy_periodic {A : Ω → Set ℕ} (hp : ∀ w, EventuallyPeriodic (A w))
    (ρ : Ω → ℝ) (t : ℝ) : EventuallyPeriodic (heavy A ρ t) := by
  unfold EventuallyPeriodic at hp
  choose q hq hper using hp
  let Q := ∏ w, q w
  have he (w : Ω) : ∀ᶠ n in atTop, (n + Q ∈ A w ↔ n ∈ A w) := by
    obtain ⟨k, hk⟩ : q w ∣ Q := dvd_prod_of_mem q (mem_univ w)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hper w)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [hk]
    clear hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (hN _ (by omega)).trans ih
  refine ⟨Q, prod_pos (fun w _ => hq w), ?_⟩
  filter_upwards [eventually_all.mpr he] with n hn
  simp only [heavy, Set.mem_ofPred_eq, hn]

private theorem heavy_bound (A : Ω → Set ℕ) (ρ : Ω → ℝ) {t b : ℝ} (ht : 0 < t)
    (hb : 0 ≤ b) (hρ : ∀ w, 0 ≤ ρ w) (hρ1 : ∑ w, ρ w ≤ 1) (M : ℕ)
    (h : ∀ w, pref (A w) M ≤ b * M) :
    pref (heavy A ρ t) M ≤ t⁻¹ * b * M := by
  rw [mul_assoc, le_inv_mul_iff₀ ht]
  have hsum (w : Ω) :
      (∑ n ∈ Icc 1 M, if n ∈ A w then ρ w else 0) ≤ b * M * ρ w := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h w) (hρ w)
  calc
    t * pref (heavy A ρ t) M =
        ∑ n ∈ Icc 1 M, if n ∈ heavy A ρ t then t else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]; rfl
    _ ≤ ∑ n ∈ Icc 1 M, ∑ w, if n ∈ A w then ρ w else 0 := by
      refine sum_le_sum fun n _ => ?_
      split
      · rename_i hn
        exact le_of_lt hn
      · exact sum_nonneg fun w _ => by split <;> simp [hρ]
    _ ≤ _ := by
      rw [sum_comm]
      refine (sum_le_sum fun w _ => hsum w).trans ?_
      rw [← mul_sum]
      exact mul_le_of_le_one_right (mul_nonneg hb (Nat.cast_nonneg _)) hρ1

private theorem weighted_budget {p j : ℕ} {h : ℤ} {δ : ℝ} (ρ : Ω → ℝ) (z : Ω → 𝕋)
    (hp : 2 ≤ p) (hh : h ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hρ : ∀ w, 0 ≤ ρ w) (hρ1 : ∑ w, ρ w ≤ 1)
    (hj : 2 ≤ j) (hf : h.natAbs * p^(j/2) < p^j) :
    let A := heavy (fun w => badScale p (p ^ j) (j/2) h δ {z w}) ρ
      (Real.exp (-(j : ℝ) * δ ^ 2 / 128))
    EventuallyPeriodic A ∧ ∀ M : ℕ, pref A M ≤ geometricBudget p δ j * M := by
  let B (w : Ω) := badScale p (p ^ j) (j/2) h δ {z w}
  have hb (w : Ω) := badScale_periodic_bound {z w} hp hh hf hδ hδ1
  refine ⟨heavy_periodic (fun w => (hb w).1) _ _, ?_⟩
  intro M
  let b : ℝ := (4 * (p : ℝ)^2 + 1) * (4 * Real.exp (-(↑(j/2 : ℕ) : ℝ) * δ^2 / 16))
  have hB (w : Ω) : pref (B w) M ≤ b * M := by simpa [B, b] using (hb w).2 M
  refine (heavy_bound B ρ (Real.exp_pos (-(j : ℝ) * δ ^ 2 / 128))
    (by unfold b; positivity) hρ hρ1 M hB).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg M)
  unfold b
  rw [← mul_assoc, ← Real.exp_neg, neg_mul, neg_div, neg_neg]
  exact geometricBudget_bound hj le_rfl

end Weighted
/-- A weighted version of the common-set bound. The lists may be arbitrarily
large, with the total mass at any one scale bounded by one. -/
theorem common_tested_set_weighted {ι : Type*} [Countable ι] [Nonempty ι]
    {ε : ℝ} (hε : 0 < ε) (p : ι → ℕ) (h : ι → ℤ) (δ : ι → ℝ)
    (Ω : ι → ℕ → Type*) [∀ i j, Fintype (Ω i j)]
    (ρ : ∀ i j, Ω i j → ℝ) (z : ∀ i j, Ω i j → 𝕋)
    (hp : ∀ i, 2 ≤ p i) (hh : ∀ i, h i ≠ 0)
    (hδ : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i ≤ 1)
    (hρ : ∀ i j w, 0 ≤ ρ i j w) (hρ1 : ∀ i j, ∑ w, ρ i j w ≤ 1) :
    ∃ (C : Set ℕ) (d : ℝ), (∀ c ∈ C, 0 < c) ∧
      (∀ M : ℕ, (1-ε) * M ≤ pref C M) ∧
      Tendsto (fun M : ℕ => pref C M / M) atTop (𝓝 d) ∧
      ∀ i, ∀ᶠ j : ℕ in atTop, ∀ c ∈ C,
        (∑ w, if c ∈ badScale (p i) (p i ^ j) (j/2) (h i) (δ i) {z i j w}
          then ρ i j w else 0) ≤ Real.exp (-(j:ℝ) * δ i ^ 2 / 128) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let A (s j : ℕ) :=
    heavy (fun w => badScale (p (e s)) (p (e s) ^ j) (j / 2)
      (h (e s)) (δ (e s)) {z (e s) j w}) (ρ (e s) j)
      (Real.exp (-(j:ℝ) * δ (e s) ^ 2 / 128))
  let b (s : ℕ) := geometricBudget (p (e s)) (δ (e s))
  have hs (s : ℕ) : Summable (b s) := geometricBudget_summable _ (hδ _)
  have hb (s : ℕ) : ∀ᶠ j : ℕ in atTop, EventuallyPeriodic (A s j) ∧
      ∀ M : ℕ, pref (A s j) M ≤ b s j * M := by
    filter_upwards [eventually_ge_atTop 2, frequency_fits (hp (e s)) (h (e s))] with j hj hf
    exact weighted_budget (ρ (e s) j) (z (e s) j) (hp _) (hh _) (hδ _) (hδ1 _)
      (hρ _ _) (hρ1 _ _) hj hf
  obtain ⟨J, C, d, hm, hprefix, hd⟩ := common_survivors hε A b hs hb
  refine ⟨C, d, fun c hC => ((hm c).mp hC).1, hprefix, hd, ?_⟩
  intro i
  obtain ⟨s, rfl⟩ := he i
  filter_upwards [eventually_ge_atTop (J s)] with j hj
  exact fun c hC => le_of_not_gt (((hm c).mp hC).2 s j hj)

end CommonDilations
