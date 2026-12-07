module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# A universal lower bound for block codes

Mix the countably many rational product codes with fixed positive weights.
For a block length b, pad the last incomplete block to length b and pay
for it using the uniform law. The loss is a constant independent of n.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace CommonDilations.Coding

variable {A : Type*} {n b : ℕ}

/-- The i-th complete block of length b in a finite word. -/
def block (w : Fin n → A) (i : Fin (n/b)) (j : Fin b) : A :=
  w ⟨i.val * b + j.val, by
    have hi := Nat.mul_le_mul_right b (show i.val + 1 ≤ n/b from i.isLt)
    rw [Nat.add_mul, one_mul] at hi
    have := Nat.div_mul_le_self n b
    omega⟩

private def pad (a : A) (w : Fin n → A) (j : Fin b) : A :=
  if h : n/b * b + j.val < n then w ⟨_,h⟩ else a

private lemma split_inj (a : A) (hb : 0 < b) :
    Function.Injective (fun w : Fin n → A => (block (b := b) w, pad (b := b) a w)) := by
  intro w v e
  have he := congrArg Prod.fst e
  have ht := congrArg Prod.snd e
  change block (b := b) w = block v at he
  change pad (b := b) a w = pad a v at ht
  funext i
  by_cases hi : i.val < n/b * b
  · let j : Fin (n/b) := ⟨i.val/b, (Nat.div_lt_iff_lt_mul hb).mpr hi⟩
    let k : Fin b := ⟨i.val%b, Nat.mod_lt _ hb⟩
    have hh := congrFun (congrFun he j) k
    simpa only [block, j, k, Nat.div_add_mod', Fin.eta] using hh
  · have hmod := Nat.mod_lt n hb
    have hdiv := Nat.div_add_mod' n b
    let k : Fin b := ⟨i.val - n/b*b, by omega⟩
    have hk : n/b*b + k.val = i.val := Nat.add_sub_of_le (le_of_not_gt hi)
    have hh := congrFun ht k
    simp only [pad, dite_eq_left (show n/b*b + k.val < n by rw [hk]; exact i.isLt)] at hh
    simpa only [hk, Fin.eta] using hh

variable [Fintype A] [Nonempty A]

private lemma product_bound (n : ℕ) (hb : 0 < b) (q : (Fin b → A) → ℝ)
    (hq : ∀ w, 0 < q w) (ht : ∑ w, q w ≤ 1) :
    (∑ w : Fin n → A, ∏ i : Fin (n/b), q (block w i)) ≤
      (Fintype.card (Fin b → A) : ℝ) := by
  let B := Fin b → A
  let a := Classical.choice (inferInstance : Nonempty A)
  let g (u : (Fin (n/b) → B) × B) := ∏ i, q (u.1 i)
  refine le_trans (b := ∑ u, g u) ?_ ?_
  · exact Finset.sum_le_sum_of_injOn _ (split_inj a hb).injOn (subset_univ _)
      (fun _ _ => le_rfl) (fun u _ _ => prod_nonneg fun i _ => (hq (u.1 i)).le)
  · have hprod : (∑ u : Fin (n/b) → B, ∏ i, q (u i)) ≤ 1 := by
      rw [← Fintype.prod_sum (fun _ : Fin (n/b) => q)]
      exact (prod_le_prod₀ (fun _ _ => sum_nonneg fun j _ => (hq j).le)
        (fun _ _ => ht)).trans (by simp)
    simp only [g, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    exact mul_le_of_le_one_right (by positivity) hprod

private def Index (A : Type*) [Fintype A] :=
  {s : Σ b : ℕ, (Fin b → A) → ℚ //
      0 < s.1 ∧ (∀ w, 0 < s.2 w) ∧ ∑ w, s.2 w ≤ 1}

private instance : Countable (Index A) := by unfold Index; infer_instance

private lemma index_nonempty : Nonempty (Index A) := by
  let B := Fin 1 → A
  have hb : (0 : ℚ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  refine ⟨⟨⟨1, fun _ => (Fintype.card B : ℚ)⁻¹⟩, Nat.one_pos, fun _ => inv_pos.mpr hb, ?_⟩⟩
  change ∑ _w : B, (Fintype.card B : ℚ)⁻¹ ≤ 1
  rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hb.ne']

private lemma prior (I : Type*) [Countable I] :
    ∃ a : I → ℝ, (∀ i, 0 < a i) ∧ Summable a ∧ ∑' i, a i ≤ 1 := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat I
  let g (n : ℕ) := (1/2 : ℝ) * (1/2 : ℝ)^n
  have hg : Summable g :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_left _
  refine ⟨g ∘ f, fun i => by simp only [Function.comp_apply, g]; positivity,
    hg.comp_injective hf, ?_⟩
  refine (Summable.tsum_le_tsum_of_inj f hf
    (fun i _ => by dsimp [g]; positivity) (fun i => le_rfl) (hg.comp_injective hf) hg).trans ?_
  unfold g
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private def candidate (I : Index A) (n : ℕ) (w : Fin n → A) : ℝ :=
  (Fintype.card (Fin I.val.1 → A) : ℝ)⁻¹ *
    ∏ i : Fin (n / I.val.1), (I.val.2 (block w i) : ℝ)

private lemma candidate_pos (I : Index A) (n : ℕ) (w : Fin n → A) :
    0 < candidate I n w := by
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (prod_pos fun _ _ => Rat.cast_pos.mpr (I.property.2.1 _))

private lemma candidate_mass (I : Index A) (n : ℕ) : ∑ w, candidate I n w ≤ 1 := by
  obtain ⟨⟨b,q⟩,hb,hq,hq'⟩ := I
  have hpos : (0 : ℝ) < Fintype.card (Fin b → A) := Nat.cast_pos.mpr Fintype.card_pos
  have hcast : (∑ w, (q w : ℝ)) ≤ 1 := by exact_mod_cast hq'
  simp only [candidate, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (product_bound n hb (fun w => (q w : ℝ))
    (fun w => Rat.cast_pos.mpr (hq w)) hcast) (inv_pos.mpr hpos).le).trans_eq
      (inv_mul_cancel₀ hpos.ne')

/-- One family of positive subprobabilities dominates every rational
independent block code up to a fixed factor, uniformly over all lengths. -/
theorem exists_universal (A : Type*) [Fintype A] [Nonempty A] :
    ∃ ρ : ∀ n : ℕ, (Fin n → A) → ℝ, (∀ n w, 0 < ρ n w) ∧
      (∀ n, ∑ w, ρ n w ≤ 1) ∧ ∀ b : ℕ, 0 < b → ∀ q : (Fin b → A) → ℚ,
        (∀ w, 0 < q w) → (∑ w, q w ≤ 1) → ∃ D : ℝ, 0 < D ∧
          ∀ (n : ℕ) (w : Fin n → A),
            D * ∏ i : Fin (n / b), (q (block w i) : ℝ) ≤ ρ n w := by
  obtain ⟨a,ha,has,hat⟩ := prior (Index A)
  let F (n : ℕ) (w : Fin n → A) (I : Index A) := a I * candidate I n w
  have hF (n : ℕ) (w : Fin n → A) (I : Index A) : 0 < F n w I :=
    mul_pos (ha I) (candidate_pos I n w)
  have hsum (n : ℕ) (w : Fin n → A) : Summable (F n w) := by
    refine Summable.of_nonneg_of_le (fun I => (hF n w I).le) (fun I => ?_) has
    exact mul_le_of_le_one_right (ha I).le
      ((single_le_sum (fun v _ => (candidate_pos I n v).le) (mem_univ w)).trans
        (candidate_mass I n))
  refine ⟨fun n w => ∑' I, F n w I, ?_, ?_, ?_⟩
  · obtain ⟨I⟩ := index_nonempty (A := A)
    exact fun n w => (hF n w I).trans_le
      ((hsum n w).le_tsum I (fun j _ => (hF n w j).le))
  · intro n
    rw [← Summable.tsum_finsetSum (f := F n) (fun w _ => hsum n w)]
    have hle (I : Index A) : ∑ w, F n w I ≤ a I := by
      simp only [F, ← mul_sum]
      exact mul_le_of_le_one_right (ha I).le (candidate_mass I n)
    exact (Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le
      (fun I => sum_nonneg fun w _ => (hF n w I).le) hle has) has).trans hat
  · intro b hb q hq hq'
    let I : Index A := ⟨⟨b,q⟩,hb,hq,hq'⟩
    refine ⟨a I * (Fintype.card (Fin b → A) : ℝ)⁻¹,
      mul_pos (ha I) (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)), fun n w => ?_⟩
    rw [mul_assoc]
    exact (hsum n w).le_tsum I (fun j _ => (hF n w j).le)

end CommonDilations.Coding
