module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Tactic.Linarith

/-! A finite coding inequality for stationary observations. -/
@[expose] public section

open Filter Finset Real
open scoped Topology
noncomputable section
namespace CommonDilations.Coding

variable {A : Type*} [Fintype A]

private def takeWord {n k : ℕ} (h : k ≤ n) (w : Fin n → A) : Fin k → A :=
  fun i => w ⟨i.val, by omega⟩

private def dropWord {n k : ℕ} (_h : k ≤ n) (w : Fin n → A) : Fin (n-k) → A :=
  fun i => w ⟨k + i.val, by omega⟩

private theorem sum_split {n k : ℕ} (h : k ≤ n)
    (f : (Fin k → A) → ℝ) (g : (Fin (n-k) → A) → ℝ) :
    (∑ w : Fin n → A, f (takeWord h w) * g (dropWord h w)) =
      (∑ u, f u) * ∑ v, g v := by
  let e : (Fin n → A) ≃ (Fin k → A) × (Fin (n-k) → A) :=
    (Equiv.arrowCongr (finCongr (Nat.add_sub_of_le h).symm) (Equiv.refl A)).trans
      (Fin.appendEquiv k (n-k)).symm
  have hs : (∑ w : Fin n → A, f (takeWord h w) * g (dropWord h w)) =
      ∑ uv : (Fin k → A) × (Fin (n-k) → A), f uv.1 * g uv.2 :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hs, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

private theorem sum_head {n : ℕ} (f : A → ℝ) (g : (Fin n → A) → ℝ) :
    (∑ w : Fin (n+1) → A, f (w 0) * g (Fin.tail w)) =
      (∑ a, f a) * ∑ v, g v := by
  let e := (Fin.consEquiv (n := n) (fun _ => A)).symm
  have h : (∑ w : Fin (n+1) → A, f (w 0) * g (Fin.tail w)) =
      ∑ uv : A × (Fin n → A), f uv.1 * g uv.2 :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [h, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

private def code (q : A → ℝ) (P : ∀ n : ℕ, (Fin n → A) → ℝ) (u r : ℝ) (N : ℕ) :
    ∀ n : ℕ, (Fin n → A) → ℝ
  | 0, _ => 1
  | m+1, w =>
    u * (q (w 0) * code q P u r N m (Fin.tail w)) +
    ∑ j ∈ range (m+1), if hj : j+N ≤ m+1 ∧ 0 < j+N then
      r^(j+N) * (P (j+N) (takeWord hj.1 w) *
        code q P u r N (m+1-(j+N)) (dropWord hj.1 w)) else 0
termination_by n => n
decreasing_by all_goals omega

section Code
variable {q : A → ℝ} {P : ∀ n : ℕ, (Fin n → A) → ℝ} {u r : ℝ} {N : ℕ}

omit [Fintype A] in
private theorem code_pos (hq : ∀ a, 0 < q a) (hP : ∀ n w, 0 ≤ P n w)
    (hu : 0 < u) (hr : 0 < r) (n : ℕ) (w : Fin n → A) :
    0 < code q P u r N n w := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [code]
    | succ m =>
      rw [code]
      refine add_pos_of_pos_of_nonneg (mul_pos hu (mul_pos (hq _) (ih m (by omega) _))) ?_
      refine sum_nonneg fun i _ => ?_
      split
      · exact mul_nonneg (pow_nonneg hr.le _) (mul_nonneg (hP _ _) (ih _ (by omega) _).le)
      · exact le_rfl

private theorem code_mass (hq : ∀ a, 0 < q a) (hP : ∀ n w, 0 ≤ P n w)
    (hq' : ∑ a, q a ≤ 1) (hP' : ∀ n, ∑ w, P n w ≤ 1)
    (hu : 0 < u) (hr : 0 < r) (hcost : ∀ m : ℕ, u + ∑ j ∈ range (m+1), r^(j+N) ≤ 1)
    (n : ℕ) : ∑ w, code q P u r N n w ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [code]
    | succ m =>
      simp only [code, sum_add_distrib]
      refine le_trans (add_le_add ?_ ?_) (hcost m)
      · rw [← mul_sum, sum_head]
        have h₀ := sum_nonneg (s := univ) (fun a _ => (hq a).le)
        exact mul_le_of_le_one_right hu.le ((mul_le_of_le_one_right h₀ (ih m (by omega))).trans hq')
      · rw [sum_comm]
        refine sum_le_sum fun j _ => ?_
        by_cases hj : j+N ≤ m+1 ∧ 0 < j+N
        · simp only [dite_eq_left hj]
          rw [← mul_sum, sum_split]
          have h₀ := sum_nonneg (s := univ) (fun a _ => hP (j+N) a)
          exact mul_le_of_le_one_right (pow_nonneg hr.le _)
            ((mul_le_of_le_one_right h₀ (ih _ (by omega))).trans (hP' _))
        · simp only [dite_eq_right hj, sum_const_zero]
          exact pow_nonneg hr.le _

omit [Fintype A] in
private theorem code_step (hq : ∀ a, 0 < q a) (hP : ∀ n w, 0 ≤ P n w)
    (hu : 0 < u) (hr : 0 < r) (n : ℕ) (w : Fin (n+1) → A) :
    u * (q (w 0) * code q P u r N n (Fin.tail w)) ≤ code q P u r N (n+1) w := by
  rw [code]
  refine le_add_of_nonneg_right (sum_nonneg fun j _ => ?_)
  split
  · exact mul_nonneg (pow_nonneg hr.le _) (mul_nonneg (hP _ _) (code_pos hq hP hu hr _ _).le)
  · exact le_rfl

omit [Fintype A] in
private theorem code_jump (hq : ∀ a, 0 < q a) (hP : ∀ n w, 0 ≤ P n w)
    (hu : 0 < u) (hr : 0 < r) (hN : 0 < N)
    {n k : ℕ} (hk : N ≤ k) (hkn : k ≤ n) (w : Fin n → A) :
    r^k * (P k (takeWord hkn w) * code q P u r N (n-k) (dropWord hkn w)) ≤
      code q P u r N n w := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [code]
    refine le_add_of_nonneg_of_le (mul_nonneg hu.le (mul_nonneg (hq _).le
      (code_pos hq hP hu hr _ _).le)) ?_
    have hj : j+N ≤ m+1 ∧ 0 < j+N := by omega
    apply le_trans _ (single_le_sum (a := j) (f := fun i =>
      if hi : i+N ≤ m+1 ∧ 0 < i+N then r^(i+N) * (P (i+N) (takeWord hi.1 w) *
        code q P u r N (m+1-(i+N)) (dropWord hi.1 w)) else 0) _ (mem_range.mpr (by omega)))
    · simp only [dite_eq_left hj, le_refl]
    · intro i _
      split
      · exact mul_nonneg (pow_nonneg hr.le _) (mul_nonneg (hP _ _) (code_pos hq hP hu hr _ _).le)
      · exact le_rfl

end Code

private theorem choose_cutoff {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ N : ℕ, 0 < N ∧ ∀ m : ℕ, exp (-δ) + ∑ j ∈ range (m+1), exp (-τ)^(j+N) ≤ 1 := by
  have hsum := summable_geometric_of_lt_one (exp_pos (-τ)).le
    (show exp (-τ) < 1 from exp_lt_one_iff.mpr (neg_lt_zero.mpr hτ))
  have hcost : 0 < 1 - exp (-δ) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ))
  obtain ⟨N,hN,hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_sum_nat_add (fun j => exp (-τ)^j)).eventually (gt_mem_nhds hcost))).exists
  refine ⟨N,hN,fun m => ?_⟩
  have h₁ : ∑ j ∈ range (m+1), exp (-τ)^(j+N) ≤ 1 - exp (-δ) :=
    (((summable_nat_add_iff N).mpr hsum).sum_le_tsum (range (m+1))
      (fun i _ => pow_nonneg (exp_pos _).le _)).trans hsmall.le
  linarith

variable {Ω : Type*}

def word (T : Ω → Ω) (X : Ω → A) (n : ℕ) (x : Ω) : Fin n → A :=
  fun i => X (T^[i.val] x)

section Pointwise
variable {q : A → ℝ} {P : ∀ n : ℕ, (Fin n → A) → ℝ}
    {δ τ : ℝ} {N : ℕ} {T : Ω → Ω} {X : Ω → A}

omit [Fintype A] in
private theorem step_log (hq : ∀ a, 0 < q a) (hP : ∀ n w, 0 ≤ P n w)
    (n : ℕ) (x : Ω) :
    -δ + (log (q (X x)) + log (code q P (exp (-δ)) (exp (-τ)) N n (word T X n (T x)))) ≤
      log (code q P (exp (-δ)) (exp (-τ)) N (n+1) (word T X (n+1) x)) := by
  have htail : Fin.tail (word T X (n+1) x) = word T X n (T x) := by
    funext i
    change X (T^[i.val+1] x) = X (T^[i.val] (T x))
    rw [Function.iterate_succ_apply]
  have h := code_step (N := N) hq hP (exp_pos (-δ)) (exp_pos (-τ)) n (word T X (n+1) x)
  rw [htail] at h
  change exp (-δ) * (q (X x) * _) ≤ _ at h
  have hp := code_pos (N := N) hq hP (exp_pos (-δ)) (exp_pos (-τ)) n (word T X n (T x))
  have h' := log_le_log (mul_pos (exp_pos _) (mul_pos (hq _) hp)) h
  rwa [log_mul (exp_pos _).ne' (mul_pos (hq _) hp).ne', log_exp,
    log_mul (hq _).ne' hp.ne'] at h'

omit [Fintype A] in
private theorem jump_log (hq : ∀ a, 0 < q a) (hP : ∀ n w, 0 ≤ P n w)
    (hN : 0 < N) {n k : ℕ} (hk : N ≤ k) (hkn : k ≤ n) (x : Ω)
    (hs : exp (birkhoffSum T (fun y => log (q (X y))) k x + 2 * τ * k) ≤ P k (word T X k x)) :
    birkhoffSum T (fun y => log (q (X y))) k x + τ * k +
        log (code q P (exp (-δ)) (exp (-τ)) N (n-k) (word T X (n-k) (T^[k] x))) ≤
      log (code q P (exp (-δ)) (exp (-τ)) N n (word T X n x)) := by
  have ht : takeWord hkn (word T X n x) = word T X k x := rfl
  have hd : dropWord hkn (word T X n x) = word T X (n-k) (T^[k] x) := by
    funext i
    change X (T^[k+i.val] x) = X (T^[i.val] (T^[k] x))
    rw [add_comm k, Function.iterate_add_apply]
  have h := code_jump hq hP (exp_pos (-δ)) (exp_pos (-τ)) hN hk hkn (word T X n x)
  rw [ht,hd] at h
  have hp := code_pos (N := N) hq hP (exp_pos (-δ)) (exp_pos (-τ)) (n-k) (word T X (n-k) (T^[k] x))
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hp.le)
    (pow_nonneg (exp_pos (-τ)).le k)
  have hu := log_le_log (mul_pos (pow_pos (exp_pos _) _) (mul_pos (exp_pos _) hp)) (he.trans h)
  rw [log_mul (pow_pos (exp_pos _) _).ne' (mul_pos (exp_pos _) hp).ne', log_pow,
    log_exp, log_mul (exp_pos _).ne' hp.ne', log_exp] at hu
  linarith

omit [Fintype A] in
private theorem base_log (hq : ∀ a, 0 < q a) (hP : ∀ n w, 0 ≤ P n w)
    (n : ℕ) (x : Ω) :
    birkhoffSum T (fun y => log (q (X y))) n x - δ * n ≤
      log (code q P (exp (-δ)) (exp (-τ)) N n (word T X n x)) := by
  induction n generalizing x with
  | zero => simp [code]
  | succ n ih =>
    have h := step_log (N := N) (δ := δ) (τ := τ) (X := X) (T := T) hq hP n x
    rw [birkhoffSum_succ_apply', Nat.cast_succ]
    linarith [ih (T x)]

private theorem sum_bound {g : Ω → ℝ} (hg : ∀ x, g x ≤ 1) (n : ℕ) (x : Ω) :
    birkhoffSum T g n x ≤ (n : ℝ) := by
  refine (sum_le_sum (s := range n) (fun i _ => hg (T^[i] x))).trans ?_
  simp

omit [Fintype A] in
private theorem parse_log (hq : ∀ a, 0 < q a) (hP : ∀ n w, 0 ≤ P n w)
    (hN : 0 < N) (hδ : 0 < δ) (hτ : 0 < τ)
    {M : ℕ} {g : Ω → ℝ} (hg : ∀ x, g x ≤ 1)
    (hs : ∀ x, 0 < g x → ∃ k : ℕ, N ≤ k ∧ k ≤ M ∧
      exp (birkhoffSum T (fun y => log (q (X y))) k x + 2 * τ * k) ≤ P k (word T X k x))
    (n : ℕ) (x : Ω) :
    birkhoffSum T (fun y => log (q (X y))) n x + τ * birkhoffSum T g n x - δ * n - τ * M ≤
      log (code q P (exp (-δ)) (exp (-τ)) N n (word T X n x)) := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases h : n ≤ M
    · have hsmall : birkhoffSum T g n x ≤ (M : ℝ) :=
        (sum_bound hg n x).trans (Nat.cast_le.mpr h)
      refine le_trans ?_ (base_log hq hP n x)
      linarith [mul_le_mul_of_nonneg_left hsmall hτ.le]
    by_cases hx : 0 < g x
    · obtain ⟨k,hk,hkM,hs'⟩ := hs x hx
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
      have htail := ih m (by omega) (T^[k] x)
      have hj := jump_log (δ := δ) hq hP hN hk (show k ≤ k+m by omega) x hs'
      rw [Nat.add_sub_cancel_left] at hj
      rw [birkhoffSum_add_right_apply, birkhoffSum_add_right_apply, Nat.cast_add]
      linarith [mul_le_mul_of_nonneg_left (sum_bound (T := T) hg k x) hτ.le,
        mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) k)]
    · cases n with
      | zero => omega
      | succ n =>
        rw [birkhoffSum_succ_apply', birkhoffSum_succ_apply', Nat.cast_succ]
        have hstep := step_log (N := N) (δ := δ) (τ := τ) (X := X) (T := T) hq hP n x
        linarith [ih n (by omega) (T x), mul_nonpos_of_nonneg_of_nonpos hτ.le (le_of_not_gt hx)]

end Pointwise

/-- With an arbitrarily small extra cost per letter, a family of codes
can use the actual prefix probabilities wherever they save enough letters.
The only boundary term is the largest allowed jump length. -/
theorem parse_code (T : Ω → Ω) (X : Ω → A)
    {q : A → ℝ} {P : ∀ n : ℕ, (Fin n → A) → ℝ}
    (hq : ∀ a, 0 < q a) (hq' : ∑ a, q a ≤ 1)
    (hP : ∀ n w, 0 ≤ P n w) (hP' : ∀ n, ∑ w, P n w ≤ 1)
    {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ N : ℕ, ∃ Q : ∀ n : ℕ, (Fin n → A) → ℝ,
      (∀ n w, 0 < Q n w) ∧ (∀ n, ∑ w, Q n w ≤ 1) ∧
      ∀ (M : ℕ) (g : Ω → ℝ), (∀ x, g x ≤ 1) →
      (∀ x, 0 < g x → ∃ k : ℕ, N ≤ k ∧ k ≤ M ∧
        exp (birkhoffSum T (fun y => log (q (X y))) k x + 2 * τ * k) ≤ P k (word T X k x)) →
      ∀ (n : ℕ) (x : Ω),
        birkhoffSum T (fun y => log (q (X y))) n x + τ * birkhoffSum T g n x - δ * n - τ * M ≤
          log (Q n (word T X n x)) := by
  obtain ⟨N,hN,hcost⟩ := choose_cutoff hδ hτ
  exact ⟨N, code q P (exp (-δ)) (exp (-τ)) N, code_pos hq hP (exp_pos _) (exp_pos _),
    code_mass hq hP hq' hP' (exp_pos _) (exp_pos _) hcost,
    fun _ _ hg hs => parse_log hq hP hN hδ hτ hg hs⟩

end CommonDilations.Coding
