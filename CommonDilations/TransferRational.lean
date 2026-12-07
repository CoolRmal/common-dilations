module

public import CommonDilations.Transfer
public import CommonDilations.LacunaryPeriod
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Dirichlet approximation for the rational orbit tests

We use the actual order of the rational point as its denominator. This orders
the finite tests by scale, and makes approximation uniform after dilation.
-/

public section

open MeasureTheory Filter Finset

namespace CommonDilations

local notation "𝕋" => AddCircle (1 : ℝ)

/-- A circle point of order at most c approximates x with the Dirichlet error. -/
theorem dirichlet_circle (x : 𝕋) {c : ℕ} (hc : 0 < c) :
    ∃ y : 𝕋, 0 < addOrderOf y ∧ addOrderOf y ≤ c ∧
      dist x y ≤ 1 / ((c : ℝ) * addOrderOf y) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨q, hdist, hq⟩ := Real.exists_rat_abs_sub_le_and_den_le a hc
  have ho : addOrderOf ((q : ℝ) : 𝕋) = q.den := by
    simpa only [mul_one] using AddCircle.addOrderOf_coe_rat (p := (1 : ℝ)) (q := q)
  refine ⟨((q : ℝ) : 𝕋), by rw [ho]; exact q.pos, by rwa [ho], ?_⟩
  have hdp : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.pos
  rw [ho, dist_eq_norm, ← AddCircle.coe_sub]
  apply (QuotientAddGroup.norm_mk_le_norm (m := a - (q : ℝ))).trans
  rw [Real.norm_eq_abs]
  exact hdist.trans (one_div_le_one_div_of_le (mul_pos (Nat.cast_pos.mpr hc) hdp)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hdp.le))

/-- For a nontorsion x, every bounded collection of denominators is
eventually excluded. -/
theorem dirichlet_large_order {x : 𝕋} (hx : addOrderOf x = 0) (N : ℕ) :
    ∀ᶠ c : ℕ in atTop, ∃ y : 𝕋, N ≤ addOrderOf y ∧ 0 < addOrderOf y ∧ addOrderOf y ≤ c ∧
      dist x y ≤ 1 / ((c : ℝ) * addOrderOf y) := by
  have hsep : ∀ᶠ c : ℕ in atTop, ∀ q ∈ Ico 1 N,
      ∀ y : 𝕋, addOrderOf y = q → 1 < (c : ℝ) * dist x y := by
    apply (eventually_all_finset _).mpr
    intro q hq
    have hq' : 0 < q := (mem_Ico.mp hq).1
    apply (eventually_all_finite
      (AddCircle.finite_setOfPred_addOrderOf_eq (1 : ℝ) hq')).mpr
    intro y hy
    have hne : x ≠ y := by
      intro h
      have hh : addOrderOf y = q := hy
      rw [← h, hx] at hh
      omega
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (1 / dist x y)) |>.mono fun c hc =>
        (div_lt_iff₀ (dist_pos.mpr hne)).mp hc
  filter_upwards [hsep, eventually_gt_atTop 0] with c hsep' hc
  obtain ⟨y, hy, hyc, hdist⟩ := dirichlet_circle x hc
  refine ⟨y, ?_, hy, hyc, hdist⟩
  by_contra! h
  have h₁ := hsep' (addOrderOf y) (mem_Ico.mpr ⟨hy, h⟩) y rfl
  have h₂ : (1 : ℝ) ≤ addOrderOf y := by exact_mod_cast hy
  have hc' := Nat.cast_pos (α := ℝ) |>.mpr hc
  have h₃ := hdist.trans (one_div_le_one_div_of_le hc' (le_mul_of_one_le_right hc'.le h₂))
  exact (not_lt.mpr ((le_div_iff₀ hc').mp h₃)) (by rwa [mul_comm])

theorem ae_nontorsion (μ : Measure 𝕋) [NullSingletonClass μ] :
    ∀ᵐ x ∂μ, addOrderOf x = 0 := by
  have h : ∀ᵐ x ∂μ, ∀ n : ℕ, addOrderOf x ≠ n+1 := by
    refine ae_all_iff.mpr fun n => ?_
    rw [ae_iff]
    simpa only [not_not, ne_eq] using
      (AddCircle.finite_setOfPred_addOrderOf_eq (1 : ℝ) (Nat.succ_pos n)).measure_zero μ
  filter_upwards [h] with x hx
  cases h' : addOrderOf x with
  | zero => rfl
  | succ n => exact False.elim (hx n h')

private theorem dist_nsmul_circle (x y : 𝕋) (k : ℕ) :
    dist (k • x) (k • y) ≤ (k : ℝ) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
  exact norm_nsmul_le

private theorem approx_dilate {x y : 𝕋} {q c : ℕ}
    (hc : 0 < c) (hd : dist x y ≤ 1 / ((c : ℝ) * q)) :
    dist (c • x) (c • y) ≤ 1 / (q : ℝ) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  refine (dist_nsmul_circle x y c).trans ((mul_le_mul_of_nonneg_left hd hc'.le).trans_eq ?_)
  rw [mul_comm (c : ℝ) (q : ℝ), ← div_div, mul_div_cancel₀ _ hc'.ne']

private theorem approx_grid {x y z : 𝕋} {Q q c : ℕ}
    (hQ : 0 < Q) (hq : Q ≤ q) (hc : q ≤ c)
    (hd : dist x y ≤ 1 / ((c : ℝ) * q)) (hz : dist x z ≤ 1 / (Q : ℝ)^2) :
    dist y z ≤ 2 / (Q : ℝ)^2 := by
  have hden : (Q : ℝ)^2 ≤ (c : ℝ) * q := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul (hq.trans hc) hq
  have hxy := hd.trans (one_div_le_one_div_of_le (by positivity) hden)
  rw [dist_comm x y] at hxy
  exact (dist_triangle y x z).trans ((add_le_add hxy hz).trans_eq (by
      rw [← add_div, one_add_one_eq_two]))

/-- Uniform continuity is enough, without a Lipschitz constant for the character.
After dilation, each of the first half-logarithm many iterates is close. -/
private theorem eventual_fourier_approx {p : ℕ} (hp : 2 ≤ p) (h : ℤ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ x y : 𝕋, dist x y ≤ 1 / ((p ^ j : ℕ) : ℝ) →
      ∀ i : ℕ, 2 * i ≤ j →
      ‖AddCircle.fourier h ((p ^ i) • y) - AddCircle.fourier h ((p ^ i) • x)‖ ≤ ε := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p from hp)
  obtain ⟨r, hr, hr'⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (AddCircle.fourier (T := (1 : ℝ)) h).continuous)
    ε he
  obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hp').eventually
    (eventually_gt_atTop (1/r))).exists
  have hpK : 0 < (p : ℝ)^K := pow_pos (by linarith) _
  have hsmall : 1 / (p : ℝ)^K < r := by
    rw [div_lt_iff₀ hpK, mul_comm]
    exact (div_lt_iff₀ hr).mp hK
  filter_upwards [eventually_ge_atTop (2*K)] with j hj
  intro x y hxy i hi
  rw [← dist_eq_norm]
  apply le_of_lt
  apply hr'
  rw [dist_comm]
  apply lt_of_le_of_lt _ hsmall
  have hji : (p : ℝ)^i * (p : ℝ)^K ≤ (p : ℝ)^j := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hp'.le (by omega)
  calc
    _ ≤ ((p ^ i : ℕ) : ℝ) * dist x y := dist_nsmul_circle _ _ _
    _ ≤ ((p ^ i : ℕ) : ℝ) * (1 / ((p ^ j : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [Nat.cast_pow, Nat.cast_pow, ← mul_div_assoc, mul_one]
      exact (div_le_div_iff₀ (pow_pos (by linarith : 0 < (p : ℝ)) j) hpK).mpr
        (by rwa [one_mul])

private theorem transfer_block {p c L : ℕ} {h : ℤ} {x y : 𝕋} {δ ε : ℝ}
    (hy : ‖∑ i ∈ range L, AddCircle.fourier h ((p^i) • (c • y))‖ ≤ (L : ℝ) * δ)
    (hd : ∀ i ∈ range L, ‖AddCircle.fourier h ((p ^ i) • (c • y)) -
      AddCircle.fourier h ((p ^ i) • (c • x))‖ ≤ ε) :
    ‖∑ i ∈ range L, AddCircle.fourier (h * (c : ℤ)) ((p ^ i) • x)‖ ≤
      (L : ℝ) * (δ + ε) := by
  have hfreq (i : ℕ) : AddCircle.fourier (h * (c : ℤ)) ((p ^ i) • x) =
      AddCircle.fourier h ((p ^ i) • (c • x)) := by
    rw [AddCircle.fourier_apply, AddCircle.fourier_apply, mul_smul, natCast_zsmul,
      smul_comm c (p ^ i)]
  simp_rw [hfreq]
  rw [mul_add]
  apply (norm_le_norm_add_norm_sub _ _).trans
  apply add_le_add hy
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  exact (sum_le_card_nsmul _ _ ε hd).trans_eq (by rw [card_range, nsmul_eq_mul])

/-- Every irrational x close to the prescribed lists eventually passes a
short orbit test along the surviving set C. -/
theorem pointwise_of_common_tests {p : ℕ} {h : ℤ} {C : Set ℕ}
    {E : ℕ → Finset 𝕋} {L : ℕ → ℕ} {δ ε : ℝ} {x : 𝕋}
    (hp : 2 ≤ p) (he : 0 < ε)
    (hL : ∀ᶠ j in atTop, 0 < L j ∧ 2 * L j ≤ j)
    (havoid : ∀ᶠ j in atTop, ∀ c ∈ C, c ∉ badScale p (p^j) (L j) h δ (E j))
    (hx : addOrderOf x = 0)
    (hcover : ∀ᶠ j in atTop, ∃ z ∈ E j, dist x z ≤ 1 / ((p^j : ℕ) : ℝ)^2) :
    ∀ᶠ c in atTop, c ∈ C → ∃ l : ℕ, 0 < l ∧
      ‖∑ i ∈ range l, AddCircle.fourier (h * (c : ℤ)) ((p ^ i : ℕ) • x)‖ ≤
        (l : ℝ) * (δ + ε) := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    (hL.and (havoid.and (hcover.and (eventual_fourier_approx hp h he))))
  filter_upwards [dirichlet_large_order hx (p^J)] with c hc
  intro hcC
  obtain ⟨y, hyJ, hy, hyc, hdist⟩ := hc
  let j := Nat.log p (addOrderOf y)
  have hj : J ≤ j := Nat.le_log_of_pow_le hp hyJ
  have hQ : p^j ≤ addOrderOf y := Nat.pow_log_le_self p hy.ne'
  have hQ' : addOrderOf y < p * p^j := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self hp _
  have hpos : 0 < p^j := Nat.pow_pos (by omega)
  obtain ⟨⟨hl, hl'⟩, hgood, ⟨z, hz, hz'⟩, hclose⟩ := hJ j hj
  refine ⟨L j, hl, transfer_block (y := y) ?_ ?_⟩
  · apply le_of_not_gt
    intro hbad
    exact hgood c hcC ⟨y, hQ, hQ', ⟨z, hz, approx_grid hpos hQ hyc hdist hz'⟩, hyc, hbad⟩
  · intro i hi
    have hxy := (approx_dilate (hy.trans_le hyc) hdist).trans
      (one_div_le_one_div_of_le (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hQ))
    exact hclose _ _ hxy i ((Nat.mul_le_mul_left 2 (mem_range.mp hi).le).trans hl')

end CommonDilations
