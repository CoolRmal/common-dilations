module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory Topology Filter Set AddCircle
open scoped Classical ENNReal
set_option autoImplicit false
namespace CommonDilations.Threshold
noncomputable section
local notation "T" => AddCircle (1 : ℝ)
local notation "P" => ProbabilityMeasure T

/-- The test measures have one common return progression for all characters. -/
def seeds (p : ℕ) : Set P := {μ |
    (μ : Measure T).map (fun x => p • x) = μ ∧
    ∃ q : ℕ, 0 < q ∧ ∀ k : ℕ, (μ : Measure T).map (fun x => (k * q + 1) • x) = μ}

def translate (μ : P) (z : T) : Measure T := (μ : Measure T).map (fun x => z + x)

theorem meas_mul (p : ℕ) : Measurable (fun x : T => p • x) :=
  (continuous_const_smul _).measurable

theorem meas_trans (z : T) : Measurable (fun x : T => z + x) :=
  (continuous_const.add continuous_id).measurable

instance translate_prob (μ : P) (z : T) : IsProbabilityMeasure (translate μ z) := by
  rw [isProbabilityMeasure_iff, translate, Measure.map_apply (meas_trans z) MeasurableSet.univ]
  simp

lemma map_translate {μ : P} {m : ℕ}
    (h : (μ : Measure T).map (fun x => m • x) = μ) (z : T) :
    (translate μ z).map (fun x => m • x) = translate μ (m • z) := by
  unfold translate
  rw [Measure.map_map (meas_mul m) (meas_trans z)]
  conv_rhs => rw [← h, Measure.map_map (meas_trans _) (meas_mul _)]
  simp only [Function.comp_def, smul_add]

def u (p n : ℕ) : T := ↑((1 : ℝ) / (↑(p^(n+2) - 1 : ℕ) : ℝ))

def shift (p n i : ℕ) : T := p^i • u p n

lemma den_pos {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : 0 < p^(n+2) - 1 := by
  have h : 1 < p^(n+2) := one_lt_pow₀ (show 1 < p by omega) (by omega)
  omega

lemma order_u {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    addOrderOf (u p n) = p^(n+2) - 1 :=
  AddCircle.addOrderOf_period_div (den_pos hp n)

lemma kill_u {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : (p^(n+2) - 1) • u p n = 0 := by
  rw [← order_u hp n, addOrderOf_nsmul_eq_zero]

lemma shift_inj {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    InjOn (shift p n) (↑(Finset.range (n+2)) : Set ℕ) := by
  have hlt : ∀ i ∈ Finset.range (n+2), p^i ∈ Iio (addOrderOf (u p n)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [mem_Iio, order_u hp n]
    have hp' : 1 < p := hp
    have h1 : 1 < p^(n+1) := one_lt_pow₀ hp' (by omega)
    have h2 := Nat.pow_le_pow_right (show 0 < p by omega) (show i ≤ n+1 by omega)
    have h3 := Nat.mul_le_mul_left (p^(n+1)) hp
    rw [pow_succ p (n+1)]
    omega
  intro i hi j hj h
  have he : p^i = p^j := nsmul_injOn_Iio_addOrderOf (hlt i hi) (hlt j hj) h
  exact (pow_right_strictMono₀ (show 1 < p by omega)).injective he

def avg (p n : ℕ) (μ : P) : P :=
  ⟨((↑(n+2 : ℕ) : ℝ≥0∞)⁻¹) •
    ∑ i ∈ Finset.range (n+2), translate μ (shift p n i), by
      rw [isProbabilityMeasure_iff, smul_apply, sum_apply]
      simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        smul_eq_mul]
      exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)⟩

lemma avg_map (p n m : ℕ) (μ : P) (h : (μ : Measure T).map (fun x => m • x) = μ) :
    (avg p n μ : Measure T).map (fun x => m • x) =
      ((↑(n+2 : ℕ) : ℝ≥0∞)⁻¹) •
         ∑ i ∈ Finset.range (n+2), translate μ (m • shift p n i) := by
  rw [← Measure.mapₗ_apply_of_measurable (meas_mul m)]
  simp only [avg, ProbabilityMeasure.coe_mk, map_smul, map_sum]
  simp only [Measure.mapₗ_apply_of_measurable (meas_mul m), map_translate h]

theorem avg_mem {p : ℕ} (hp : 2 ≤ p) (n : ℕ) {μ : P} (hμ : μ ∈ seeds p) :
    avg p n μ ∈ seeds p := by
  rcases hμ with ⟨h, q, hq, hq'⟩
  constructor
  · rw [avg_map p n p μ h]
    have hs (i : ℕ) : p • shift p n i = shift p n (i+1) := by
      rw [shift, shift, pow_succ', mul_smul]
    have he : shift p n (n+2) = shift p n 0 := by
      simp only [shift, pow_zero, one_smul]
      nth_rw 1 [← Nat.sub_add_cancel (show 1 ≤ p^(n+2) by have := den_pos hp n; omega)]
      rw [add_smul, kill_u hp n, zero_add, one_smul]
    simp only [avg, ProbabilityMeasure.coe_mk, hs]
    congr 1
    rw [Finset.sum_range_succ (fun i => translate μ (shift p n (i+1))) (n+1),
      Finset.sum_range_succ' (fun i => translate μ (shift p n i)) (n+1), he]
  · refine ⟨(p^(n+2)-1) * q, Nat.mul_pos (den_pos hp n) hq, fun k => ?_⟩
    rw [← mul_assoc k, avg_map _ _ _ _ (hq' _)]
    have hs (i : ℕ) : (k * (p^(n+2)-1) * q + 1) • shift p n i = shift p n i := by
      rw [add_smul, one_smul, mul_comm (k * _) q, mul_smul, mul_smul,
        shift, smul_comm (p^(n+2)-1) (p^i), kill_u hp n, smul_zero, smul_zero,
        smul_zero, zero_add]
    simp only [avg, ProbabilityMeasure.coe_mk, hs]

theorem avg_atom_le {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (μ : P) (x : T) :
    (avg p n μ : Measure T) {x} ≤ (↑(n+2 : ℕ) : ℝ≥0∞)⁻¹ := by
  let A (i : ℕ) := (fun y => shift p n i + y) ⁻¹' {x}
  have hA (i : ℕ) : MeasurableSet (A i) := (meas_trans _ ) (measurableSet_singleton x)
  have hd : PairwiseDisjoint (↑(Finset.range (n+2)) : Set ℕ) A := by
    intro i hi j hj hne
    exact Set.disjoint_left.mpr fun y hy hy' => hne (shift_inj hp n hi hj (add_right_cancel
      ((show shift p n i + y = x from hy).trans (show shift p n j + y = x from hy').symm)))
  have hb : (∑ i ∈ Finset.range (n+2), (μ : Measure T) (A i)) ≤ 1 := by
    rw [← measure_biUnion_finset hd (fun i _ => hA i)]
    exact prob_le_one
  simp only [avg, ProbabilityMeasure.coe_mk, smul_apply, sum_apply, smul_eq_mul,
    translate, Measure.map_apply (meas_trans _) (measurableSet_singleton _)]
  exact (mul_le_mul_right hb _).trans (mul_one _).le

end
end CommonDilations.Threshold
