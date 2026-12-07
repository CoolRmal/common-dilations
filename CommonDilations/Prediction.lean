module

public import CommonDilations.Information
public import Mathlib.Tactic.Positivity

/-!
# Rational prediction weights

A rational approximation with a relative lower bound costs at most ε in
expected log loss. Rational weights allow the tests to be indexed countably.
-/

public section

open Finset Real

namespace CommonDilations.Coding

/-- Every law on a finite alphabet has a strictly positive rational prediction
with total mass at most one and cross entropy within ε of its entropy. -/
theorem exists_prediction {A : Type*} [Fintype A] [Nonempty A] (P : A → ℝ)
    (hP : ∀ a, 0 ≤ P a) (hP' : ∑ a, P a = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : A → ℚ, (∀ a, 0 < q a) ∧ (∑ a, q a ≤ 1) ∧
      (∑ a, P a * (-Real.log (q a : ℝ))) ≤ Information.entropy P + ε := by
  have hc : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs : 0 < (1 - exp (-ε)) / (Fintype.card A : ℝ) :=
    div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hε))) hc
  have hx (a : A) := exists_rat_btwn (lt_add_of_pos_right (exp (-ε) * P a) hs)
  let q := fun a => (hx a).choose
  have hlo (a : A) : exp (-ε) * P a < q a := (hx a).choose_spec.1
  have hhi (a : A) : (q a : ℝ) ≤ exp (-ε) * P a + (1 - exp (-ε)) / (Fintype.card A : ℝ) :=
    (hx a).choose_spec.2.le
  refine ⟨q, ?_, ?_, ?_⟩
  · intro a
    exact Rat.cast_pos.mp ((mul_nonneg (exp_pos _).le (hP a)).trans_lt (hlo a))
  · have h := sum_le_sum (s := univ) (fun a _ => hhi a)
    rw [sum_add_distrib, ← mul_sum, hP', mul_one, sum_const, card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hc.ne', add_sub_cancel] at h
    exact_mod_cast h
  · calc
      _ ≤ ∑ a, (P a * (-log (P a)) + P a * ε) := by
        refine sum_le_sum fun a _ => ?_
        rcases (hP a).eq_or_lt with hz | hp
        · simp [← hz]
        have hl := Real.log_le_log (mul_pos (exp_pos _) hp) (hlo a).le
        rw [log_mul (exp_pos _).ne' hp.ne', log_exp] at hl
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith) hp.le
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul, hP', one_mul]
        rfl

end CommonDilations.Coding
