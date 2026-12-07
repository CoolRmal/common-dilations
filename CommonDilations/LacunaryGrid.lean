module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Counting the test points on a short arc

Two distinct points of order bounded by P on the unit circle have
distance at least 1/P². Lift a small neighborhood to the line and assign
each test point its own interval of length 1/P².
-/
@[expose] public section

open AddCircle Finset
open scoped Classical
noncomputable section
namespace CommonDilations

local notation "𝕋" => AddCircle (1 : ℝ)

private theorem circle_lift (x : 𝕋) :
    ∃ y : ℝ, (y : 𝕋) = x ∧ |y| = ‖x‖ := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨z - (round z : ℝ), ?_, UnitAddCircle.norm_eq.symm⟩
  have hz : ((↑(round z) : ℝ) : 𝕋) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨round z, by simp⟩
  rw [AddCircle.coe_sub, hz, sub_zero]

theorem circle_grid_spacing {x y : 𝕋} {P : ℕ} (hx : 0 < addOrderOf x)
    (hy : 0 < addOrderOf y) (hxP : addOrderOf x ≤ P) (hyP : addOrderOf y ≤ P)
    (hxy : x ≠ y) : 1 ≤ (P : ℝ)^2 * dist x y := by
  have hmul : 0 < addOrderOf x * addOrderOf y := Nat.mul_pos hx hy
  have hz : (addOrderOf x * addOrderOf y) • (x-y) = 0 := by
    rw [smul_sub, mul_smul, smul_comm (addOrderOf x), addOrderOf_nsmul_eq_zero,
      mul_smul, addOrderOf_nsmul_eq_zero, smul_zero, smul_zero, sub_zero]
  have hle : addOrderOf (x-y) ≤ P^2 :=
    (Nat.le_of_dvd hmul (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz)).trans
      (by rw [sq]; exact Nat.mul_le_mul hxP hyP)
  have hfin := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, hmul, hz⟩
  have h := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hfin (sub_ne_zero.mpr hxy)
  rw [nsmul_eq_mul] at h
  rw [dist_eq_norm]
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (norm_nonneg _))

/-- A cardinality bound uniform over the location of the center. -/
theorem circle_arc_tests (z : 𝕋) {Q : ℕ} (hQ : 0 < Q) (p : ℕ) :
    ∃ S : Finset 𝕋, S.card ≤ 4 * p^2 + 1 ∧
      ∀ x : 𝕋, x ∈ S ↔ Q ≤ addOrderOf x ∧ addOrderOf x < p * Q ∧
        dist x z ≤ 2 / (Q : ℝ)^2 := by
  let D := {x : 𝕋 | Q ≤ addOrderOf x ∧ addOrderOf x < p * Q ∧
    dist x z ≤ 2 / (Q : ℝ)^2}
  choose v hv hw using fun x : 𝕋 => circle_lift (x-z)
  let scale : ℝ := ((p * Q : ℕ) : ℝ)^2
  have hs : 0 ≤ scale := sq_nonneg _
  let f (x : 𝕋) := scale * v x + 2 * (p : ℝ)^2
  have bounds (x : 𝕋) (hx : x ∈ D) : 0 ≤ f x ∧ f x ≤ ((4 * p^2 : ℕ) : ℝ) := by
    have hvle : |v x| ≤ 2 / (Q : ℝ)^2 := by
      rw [hw, ← dist_eq_norm]
      exact hx.2.2
    have heq : scale * (2 / (Q : ℝ)^2) = 2 * (p : ℝ)^2 := by
      dsimp [scale]
      rw [Nat.cast_mul]
      have h : (Q : ℝ) ≠ 0 := by positivity
      field_simp
    have h : |scale * v x| ≤ 2 * (p : ℝ)^2 := by
      rw [abs_mul, abs_of_nonneg hs]
      exact (mul_le_mul_of_nonneg_left hvle hs).trans_eq heq
    have ⟨h₁,h₂⟩ := abs_le.mp h
    unfold f
    push_cast
    constructor <;> linarith
  let code (x : 𝕋) := ⌊f x⌋₊
  have hm : Set.MapsTo code D ↑(range (4 * p^2 + 1)) := by
    intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le (bounds x hx).2))
  have hi : Set.InjOn code D := by
    intro x hx y hy hxy
    by_contra hne
    have hd := circle_grid_spacing (hQ.trans_le hx.1) (hQ.trans_le hy.1)
      hx.2.1.le hy.2.1.le hne
    have hdist : dist x y ≤ |v x - v y| := by
      have he : ((v x - v y : ℝ) : 𝕋) = x - y := by
        rw [AddCircle.coe_sub, hv, hv]; abel
      rw [dist_eq_norm, ← he, ← Real.norm_eq_abs]
      exact QuotientAddGroup.norm_mk_le_norm
    have hge : 1 ≤ |f x - f y| := by
      dsimp [f]
      rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hs]
      exact hd.trans (mul_le_mul_of_nonneg_left hdist hs)
    have h₁ := Nat.floor_le (bounds x hx).1
    have h₂ := Nat.floor_le (bounds y hy).1
    have h₃ := Nat.lt_floor_add_one (f x)
    have h₄ := Nat.lt_floor_add_one (f y)
    unfold code at hxy
    rw [hxy] at h₁ h₃
    exact (not_lt.mpr hge) (abs_lt.mpr (by constructor <;> linarith))
  have hD := Set.Finite.of_injOn hm hi (finite_toSet _)
  refine ⟨hD.toFinset, ?_, fun x => hD.mem_toFinset⟩
  have hc := card_le_card_of_injOn (s := hD.toFinset) (t := range (4 * p^2 + 1))
    code (by simpa using hm) (by simpa using hi)
  simpa using hc


/-- The whole list of reduced rational tests at one scale. -/
theorem circle_union_tests (E : Finset 𝕋) {Q : ℕ} (hQ : 0 < Q) (p : ℕ) :
    ∃ S : Finset 𝕋, S.card ≤ E.card * (4 * p^2 + 1) ∧
      ∀ x : 𝕋, x ∈ S ↔ Q ≤ addOrderOf x ∧ addOrderOf x < p * Q ∧
        ∃ z ∈ E, dist x z ≤ 2 / (Q : ℝ)^2 := by
  choose S hcard hmem using fun z : 𝕋 => circle_arc_tests z hQ p
  refine ⟨E.biUnion S, ?_, ?_⟩
  · refine card_biUnion_le.trans ?_
    simpa using sum_le_sum (s := E) (g := fun _ => 4 * p ^ 2 + 1) (fun z _ => hcard z)
  · intro x
    simp only [mem_biUnion, hmem]
    constructor
    · rintro ⟨z, hz, hx, hpx, hd⟩
      exact ⟨hx, hpx, z, hz, hd⟩
    · rintro ⟨hx, hpx, z, hz, hd⟩
      exact ⟨z, hz, hx, hpx, hd⟩

end CommonDilations
