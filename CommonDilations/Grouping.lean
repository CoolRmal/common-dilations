module

public import CommonDilations.IntegratedCode
public import CommonDilations.Universal

/-!
# Grouping consecutive observations

The b-step map acting on blocks has the same finite-word laws up to reindexing.
The only loss in discarding a suffix is an enlargement of the cylinder.
-/

public section
noncomputable section

open MeasureTheory Finset Real

namespace CommonDilations.Coding

variable {Ω A : Type*}

private def groupEquiv (A : Type*) (k b : ℕ) :
    (Fin (k*b) → A) ≃ (Fin k → Fin b → A) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl A)).trans (Equiv.curry _ _ _)

private theorem group_word (T : Ω → Ω) (X : Ω → A) (k b : ℕ) (x : Ω) :
    groupEquiv A k b (word T X (k*b) x) = word (T^[b]) (word T X b) k x := by
  funext i j
  change X (T^[j.val + b * i.val] x) = X (T^[j.val] ((T^[b])^[i.val] x))
  rw [Function.iterate_add_apply, Function.iterate_mul]

/-- Reblocking a finite record of length k times b simply reindexes its law. -/
theorem group_entropy [MeasurableSpace Ω] [Fintype A] [MeasurableSpace A]
    (μ : Measure Ω) {T : Ω → Ω} {X : Ω → A}
    (_hT : Measurable T) (_hX : Measurable X) (b k : ℕ) :
    Information.entropy (mass μ (T^[b]) (word T X b) k) =
      Information.entropy (mass μ T X (k*b)) := by
  unfold Information.entropy Information.mean
  symm
  refine Fintype.sum_equiv (groupEquiv A k b) _ _ ?_
  intro w
  have heq : mass μ T X (k*b) w =
      mass μ (T^[b]) (word T X b) k (groupEquiv A k b w) := by
    unfold mass Information.pmass
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, ← group_word, Equiv.apply_eq_iff_eq]
  simp only [heq]

/-- Taking all complete blocks agrees with observation under the b-step map. -/
theorem block_word (T : Ω → Ω) (X : Ω → A) (n b : ℕ) (x : Ω) :
    block (b := b) (word T X n x) = word (T^[b]) (word T X b) (n/b) x := by
  funext i j
  change X (T^[i.val * b + j.val] x) = X (T^[j.val] ((T^[b])^[i.val] x))
  rw [Nat.add_comm, Nat.mul_comm, Function.iterate_add_apply, Function.iterate_mul]

/-- Forgetting the last incomplete block enlarges each cylinder. -/
theorem group_mass_le [MeasurableSpace Ω] [MeasurableSpace A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {T : Ω → Ω} {X : Ω → A}
    (_hT : Measurable T) (_hX : Measurable X) (b n : ℕ) (x : Ω) :
    mass μ T X n (word T X n x) ≤
      mass μ (T^[b]) (word T X b) (n/b) (word (T^[b]) (word T X b) (n/b) x) := by
  refine measureReal_mono ?_
  intro y hy
  change word T X n y = word T X n x at hy
  change word (T^[b]) (word T X b) (n/b) y = word (T^[b]) (word T X b) (n/b) x
  rw [← block_word, ← block_word, hy]

/-- The likelihood of a product prediction on blocks is exponential in the
Birkhoff sum of the single-block log likelihood. -/
theorem group_prod (T : Ω → Ω) (X : Ω → A) {b : ℕ} (q : (Fin b → A) → ℚ)
    (hq : ∀ a, 0 < q a) (n : ℕ) (x : Ω) :
    (∏ i : Fin (n/b), (q (block (word T X n x) i) : ℝ)) =
      Real.exp (birkhoffSum (T^[b]) (fun y => Real.log (q (word T X b y) : ℝ)) (n/b) x) := by
  rw [block_word, birkhoffSum, Real.exp_sum, ← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl
  intro i _
  exact (Real.exp_log (Rat.cast_pos.mpr (hq _))).symm

end CommonDilations.Coding
