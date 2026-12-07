module

public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Lacunary Fourier averages on a finite orbit

A finite Riesz product has exactly the expected constant coefficient on
a cyclic orbit as soon as its frequencies fit strictly inside the period.
This gives a uniform exponential estimate with no probabilistic hypotheses.
-/

@[expose] public section

open AddCircle Finset
open scoped ComplexConjugate
noncomputable section
namespace CommonDilations
namespace Lacunary

local notation "𝕋" => AddCircle (1 : ℝ)

private def wave (h : ℤ) (x : 𝕋) (k : ℤ) (c : ℕ) : ℂ :=
  AddCircle.fourier (h * k) (c • x)

private lemma wave_add (h : ℤ) (x : 𝕋) (k l : ℤ) (c : ℕ) :
    wave h x (k + l) c = wave h x k c * wave h x l c := by
  rw [wave, mul_add, AddCircle.fourier_add]; rfl

private lemma wave_neg (h : ℤ) (x : 𝕋) (k : ℤ) (c : ℕ) :
    wave h x (-k) c = conj (wave h x k c) := by
  rw [wave, mul_neg, AddCircle.fourier_neg]; rfl

private lemma wave_orthogonal {q : ℕ} {h k : ℤ} {x : 𝕋}
    (hx : addOrderOf x = q) (hh : h ≠ 0) (hk : k ≠ 0) (hsize : h.natAbs * k.natAbs < q) :
    ∑ c ∈ range q, wave h x k c = 0 := by
  let z := ((h * k) • x).toCircle
  have hz : (z : ℂ) ≠ 1 := by
    intro he
    have he' : (h * k) • x = 0 := by
      apply injective_toCircle one_ne_zero
      rw [toCircle_zero]
      exact Circle.coe_eq_one.mp he
    have hd := Int.natAbs_dvd_natAbs.mpr (addOrderOf_dvd_iff_zsmul_eq_zero.mpr he')
    rw [hx, Int.natAbs_natCast] at hd
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero hh hk)) hd
    rw [Int.natAbs_mul] at hle
    exact hsize.not_ge hle
  have hzq : (z : ℂ) ^ q = 1 := by
    dsimp [z]
    rw [← Circle.coe_pow, ← toCircle_nsmul, smul_comm, ← hx, addOrderOf_nsmul_eq_zero,
      smul_zero, toCircle_zero, Circle.coe_one]
  have hw (c : ℕ) : wave h x k c = (z : ℂ) ^ c := by
    rw [wave, AddCircle.fourier_apply, smul_comm, toCircle_nsmul, Circle.coe_pow]
  simp_rw [hw]
  exact (mul_eq_zero.mp ((geom_sum_mul (z : ℂ) q).trans (sub_eq_zero.mpr hzq))).resolve_right
    (sub_ne_zero.mpr hz)

/-- Sum a real Riesz product against a shifted frequency. -/
private def coeff (p q : ℕ) (h : ℤ) (x : 𝕋) (b t : ℝ) (u : ℂ) (n : ℕ) (k : ℤ) : ℂ :=
  ∑ c ∈ range q, wave h x k c *
    ((∏ i ∈ range n, (b + t * (u * wave h x (↑(p ^ i) : ℤ) c).re) : ℝ) : ℂ)

private lemma coeff_step (p q : ℕ) (h : ℤ) (x : 𝕋) (b t : ℝ) (u : ℂ) (n : ℕ) (k : ℤ) :
    coeff p q h x b t u (n + 1) k =
      b * coeff p q h x b t u n k +
      (t : ℂ) * u / 2 * coeff p q h x b t u n (k + ↑(p ^ n)) +
      (t : ℂ) * conj u / 2 * coeff p q h x b t u n (k + -↑(p ^ n)) := by
  unfold coeff
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro c _
  rw [prod_range_succ, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.re_eq_add_conj, map_mul, wave_add, wave_add, wave_neg]
  ring

private lemma coeff_eval {p q L : ℕ} {h : ℤ} {x : 𝕋}
    (hp : 2 ≤ p) (hh : h ≠ 0) (hx : addOrderOf x = q) (hsize : h.natAbs * p ^ L < q)
    (b t : ℝ) (u : ℂ) (n : ℕ) (k : ℤ)
    (hlo : k = 0 ∨ p ^ n ≤ k.natAbs) (hhi : k.natAbs + p ^ n ≤ p ^ L) :
    coeff p q h x b t u n k = if k = 0 then (q : ℂ) * (b : ℂ) ^ n else 0 := by
  induction n generalizing k with
  | zero =>
    by_cases hk : k = 0
    · subst k
      simp [coeff, wave]
    · have hs := (Nat.mul_le_mul_left h.natAbs (show k.natAbs ≤ p ^ L by omega)).trans_lt hsize
      simpa [coeff, hk] using wave_orthogonal hx hh hk hs
  | succ n ih =>
    have hw : 2 * p ^ n ≤ p ^ (n + 1) := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ hp
    have hn : 0 < p ^ n := pow_pos (by omega) _
    have aux (j : ℤ) (hj : j.natAbs = p ^ n) :
        coeff p q h x b t u n (k + j) = 0 := by
      have hl : p ^ n ≤ (k + j).natAbs := by omega
      rw [ih (k+j) (Or.inr hl) (by omega), ite_eq_right (by omega)]
    rw [coeff_step, aux _ (Int.natAbs_natCast _),
      aux _ (by rw [Int.natAbs_neg, Int.natAbs_natCast]), ih k (by omega) (by omega)]
    split <;> ring

/-- A moment bound for every real projection of the complex sum. -/
private lemma exp_moment {p q L : ℕ} {h : ℤ} {x : 𝕋}
    (hp : 2 ≤ p) (hh : h ≠ 0) (hx : addOrderOf x = q) (hsize : h.natAbs * p ^ L < q)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (u : ℂ) (hu : ‖u‖ = 1) :
    ∑ c ∈ range q, Real.exp (t * (u * ∑ i ∈ range L,
      AddCircle.fourier h ((p^i) • (c • x))).re) ≤ q * Real.exp ((L : ℝ) * t ^ 2) := by
  let b := 1 + t ^ 2
  have hprod :
      ∑ c ∈ range q, (∏ i ∈ range L, (b + t * (u * wave h x (↑(p ^ i)) c).re)) =
        (q : ℝ) * b ^ L := by
    have hc := coeff_eval hp hh hx hsize b t u L 0 (Or.inl rfl) (by simp)
    apply Complex.ofReal_inj.mp
    simpa [coeff, wave] using hc
  have hfac (c i : ℕ) :
      Real.exp (t * (u * AddCircle.fourier h ((p^i) • (c • x))).re) ≤
        b + t * (u * wave h x (↑(p ^ i)) c).re := by
    have hw : AddCircle.fourier h ((p^i) • (c • x)) = wave h x (↑(p ^ i)) c := by
      rw [wave, AddCircle.fourier_apply, AddCircle.fourier_apply, mul_zsmul, natCast_zsmul]
    rw [hw]
    let y := (u * wave h x (↑(p ^ i)) c).re
    have hy : |y| ≤ 1 := by
      apply le_trans (Complex.abs_re_le_norm _)
      rw [Complex.norm_mul, hu, wave, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
    have hty : |t * y| ≤ t := by
      rw [abs_mul, abs_of_nonneg ht]
      exact mul_le_of_le_one_right ht hy
    have hsq : (t * y) ^ 2 ≤ t ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (t * y)) hty 2
    have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hty.trans ht'))).2
    change Real.exp (t * y) ≤ 1 + t ^ 2 + t * y
    linarith
  calc
    _ ≤ ∑ c ∈ range q, ∏ i ∈ range L, (b + t * (u * wave h x (↑(p ^ i)) c).re) := by
      refine sum_le_sum fun c _ => ?_
      rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum, Real.exp_sum]
      exact prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun i _ => hfac c i)
    _ = (q : ℝ) * b ^ L := hprod
    _ ≤ _ := by
      rw [Real.exp_natCast_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by dsimp [b]; positivity)
        (by simpa [b, add_comm] using Real.add_one_le_exp (t ^ 2)) _

private lemma four_projections (q : ℕ) (f : ℕ → ℂ) (a t M : ℝ) (ht : 0 ≤ t)
    (hM : ∀ u : ℂ, ‖u‖ = 1 → ∑ c ∈ range q, Real.exp (t * (u * f c).re) ≤ M) :
    (((range q).filter fun c => a < ‖f c‖).card : ℝ) * Real.exp (t * (a / 2)) ≤ 4 * M := by
  let F (u : ℂ) (c : ℕ) := Real.exp (t * (u * f c).re)
  let G (c : ℕ) := F 1 c + F (-1) c + F Complex.I c + F (-Complex.I) c
  have hF (u : ℂ) (c : ℕ) : 0 ≤ F u c := (Real.exp_pos _).le
  have hG (c : ℕ) : 0 ≤ G c :=
    add_nonneg (add_nonneg (add_nonneg (hF _ c) (hF _ c)) (hF _ c)) (hF _ c)
  have hbig (c : ℕ) (hc : a < ‖f c‖) : Real.exp (t * (a / 2)) ≤ G c := by
    have hp := lt_of_lt_of_le hc (Complex.norm_le_abs_re_add_abs_im (f c))
    have hdir : a / 2 < |(f c).re| ∨ a / 2 < |(f c).im| := by
      by_contra! h
      linarith
    have hcom (u : ℂ) (hu : a / 2 ≤ (u * f c).re) :
        Real.exp (t * (a / 2)) ≤ F u c :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu ht)
    have h1 := hF 1 c
    have h2 := hF (-1) c
    have h3 := hF Complex.I c
    have h4 := hF (-Complex.I) c
    unfold G
    rw [lt_abs, lt_abs] at hdir
    rcases hdir with (hr | hr) | (hi | hi)
    · exact (hcom 1 (by simpa using hr.le)).trans (by linarith)
    · exact (hcom (-1) (by simpa using hr.le)).trans (by linarith)
    · exact (hcom (-Complex.I) (by simpa using hi.le)).trans (by linarith)
    · exact (hcom Complex.I (by simpa using hi.le)).trans (by linarith)
  calc
    _ = ∑ _c ∈ (range q).filter (fun c => a < ‖f c‖), Real.exp (t * (a / 2)) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ c ∈ (range q).filter (fun c => a < ‖f c‖), G c :=
      sum_le_sum fun c hc => hbig c (mem_filter.mp hc).2
    _ ≤ ∑ c ∈ range q, G c :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun c _ _ => hG c)
    _ ≤ _ := by
      simp only [G, F, sum_add_distrib]
      have h1 := hM 1 (by simp)
      have h2 := hM (-1) (by simp)
      have h3 := hM Complex.I (by simp)
      have h4 := hM (-Complex.I) (by simp)
      linarith

end Lacunary

/-- Uniform finite-orbit large deviations. The integer frequency need not be
coprime to the orbit length. -/
theorem lacunary_tail {p q L : ℕ} {h : ℤ} {x : AddCircle (1 : ℝ)} {δ : ℝ}
    (hp : 2 ≤ p) (hh : h ≠ 0) (hx : addOrderOf x = q) (hsize : h.natAbs * p ^ L < q)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (((range q).filter (fun c => (L : ℝ) * δ <
      ‖∑ i ∈ range L, AddCircle.fourier h ((p ^ i) • (c • x))‖)).card : ℝ) ≤
      4 * q * Real.exp (-(L : ℝ) * δ ^ 2 / 16) := by
  let t := δ / 4
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := by unfold t; linarith
  let f (c : ℕ) := ∑ i ∈ range L, AddCircle.fourier h ((p ^ i) • (c • x))
  have hb := Lacunary.four_projections q f ((L : ℝ) * δ) t (q * Real.exp ((L : ℝ) * t ^ 2))
    ht (Lacunary.exp_moment hp hh hx hsize ht ht')
  apply le_of_mul_le_mul_right _ (Real.exp_pos (t * ((L : ℝ) * δ / 2)))
  refine hb.trans ?_
  rw [mul_assoc, ← Real.exp_add, show -(L : ℝ) * δ ^ 2 / 16 + t * ((L : ℝ) * δ / 2) =
    (L : ℝ) * t ^ 2 by unfold t; ring, mul_assoc]

end CommonDilations
