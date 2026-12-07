module

public import CommonDilations.Lacunary
public import CommonDilations.LacunaryGrid
public import CommonDilations.Density

/-!
# Excluding one scale of rational tests

Each rational test repeats on a cyclic group and is imposed starting at its
period. The total cost is uniform in the length of the prefix.
-/
@[expose] public section

open Finset
noncomputable section
namespace CommonDilations

local notation "𝕋" => AddCircle (1 : ℝ)

/-- Dilations failing a test on a rational close to the prescribed centers. -/
def badScale (p Q L : ℕ) (h : ℤ) (δ : ℝ) (E : Finset 𝕋) : Set ℕ :=
  {c | ∃ x : 𝕋, Q ≤ addOrderOf x ∧ addOrderOf x < p * Q ∧
    (∃ z ∈ E, dist x z ≤ 2 / (Q : ℝ) ^ 2) ∧ addOrderOf x ≤ c ∧
    (L : ℝ) * δ < ‖∑ i ∈ range L, AddCircle.fourier h ((p ^ i) • (c • x))‖}

private theorem period_reduce (x : 𝕋) (n : ℕ) :
    (n % addOrderOf x) • x = n • x := by
  calc
    _ = (n % addOrderOf x + n / addOrderOf x * addOrderOf x) • x := by
      rw [add_smul, mul_smul, addOrderOf_nsmul_eq_zero, smul_zero, add_zero]
    _ = _ := by rw [Nat.mod_add_div']

/-- The density cost of all failed tests at one scale. -/
theorem badScale_periodic_bound {p Q L : ℕ} {h : ℤ} {δ : ℝ} (E : Finset 𝕋)
    (hp : 2 ≤ p) (hh : h ≠ 0) (hsize : h.natAbs * p ^ L < Q)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    EventuallyPeriodic (badScale p Q L h δ E) ∧
      ∀ M : ℕ, pref (badScale p Q L h δ E) M ≤
        (E.card : ℝ) * (4 * (p : ℝ)^2 + 1) * (4 * Real.exp (-(L : ℝ) * δ^2 / 16)) * M := by
  have hQ : 0 < Q := Nat.zero_lt_of_lt hsize
  obtain ⟨S, hcard, hS⟩ := circle_union_tests E hQ p
  let R (x : 𝕋) := (range (addOrderOf x)).filter fun c =>
    (L : ℝ) * δ < ‖∑ i ∈ range L, AddCircle.fourier h ((p ^ i) • (c • x))‖
  let A (x : 𝕋) := residueBad (addOrderOf x) (R x)
  have hper (x : 𝕋) (hx : x ∈ S) : 0 < addOrderOf x := hQ.trans_le ((hS x).mp hx).1
  have ha (c : ℕ) (x : 𝕋) (hx : x ∈ S) :
      c ∈ A x ↔ addOrderOf x ≤ c ∧
        (L : ℝ) * δ < ‖∑ i ∈ range L, AddCircle.fourier h ((p ^ i) • (c • x))‖ := by
    simp only [A, residueBad, R, Set.mem_ofPred_eq, mem_filter, mem_range, period_reduce,
      Nat.mod_lt c (hper x hx), true_and]
  have he : badScale p Q L h δ E = ⋃ x ∈ S, A x := by
    ext c
    simp only [badScale, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨x, h₁, h₂, h₃, h₄⟩
      have hx := (hS x).mpr ⟨h₁, h₂, h₃⟩
      exact ⟨x, hx, (ha c x hx).mpr h₄⟩
    · rintro ⟨x, hx, hfail⟩
      obtain ⟨h₁, h₂, h₃⟩ := (hS x).mp hx
      exact ⟨x, h₁, h₂, h₃, (ha c x hx).mp hfail⟩
  rw [he]
  refine ⟨EventuallyPeriodic.biUnion S A (fun x hx => residueBad_periodic (hper x hx) _), ?_⟩
  intro M
  let b := 4 * Real.exp (-(L : ℝ) * δ^2 / 16)
  have hb (x : 𝕋) (hx : x ∈ S) : pref (A x) M ≤ b * M := by
    refine (residueBad_bound (hper x hx) (R x) M).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (div_le_iff₀ (Nat.cast_pos.mpr (hper x hx) : (0 : ℝ) < addOrderOf x)).mpr
    have horder := hsize.trans_le ((hS x).mp hx).1
    refine (lacunary_tail hp hh (show addOrderOf x = addOrderOf x from rfl) horder hδ hδ1).trans ?_
    unfold b
    exact le_of_eq (by ring)
  have hcard' : (S.card : ℝ) ≤ (E.card : ℝ) * (4 * (p : ℝ)^2 + 1) := by exact_mod_cast hcard
  refine (pref_biUnion_le S A M).trans ((sum_le_sum hb).trans ?_)
  rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard' (by unfold b; positivity))
    (by positivity)

end CommonDilations
