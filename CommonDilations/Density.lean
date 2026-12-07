module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-!
# Prefix bounds and countably many periodic tests

Tests begin at their own period. This gives a bound on every prefix. Finite unions have a natural density by periodicity.
A summable tail of prefix bounds then gives the density of the full union.
-/

@[expose] public section

namespace CommonDilations

open Filter Finset
open scoped Topology Classical
noncomputable section

/-- Number of elements of a set in the positive prefix of length M. -/
def pref (A : Set ℕ) (M : ℕ) : ℝ :=
  ((Finset.Icc 1 M).filter (· ∈ A)).card

theorem pref_eq (A : Set ℕ) (M : ℕ) [inst : DecidablePred (· ∈ A)] :
    pref A M = (((Icc 1 M).filter (· ∈ A)).card : ℝ) := by
  unfold pref
  rw [Subsingleton.elim inst (fun n => Classical.propDecidable (n ∈ A))]

theorem pref_nonneg (A : Set ℕ) (M : ℕ) : 0 ≤ pref A M := Nat.cast_nonneg _

theorem pref_mono {A B : Set ℕ} (h : A ⊆ B) (M : ℕ) : pref A M ≤ pref B M := by
  unfold pref
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  exact mem_filter.mpr ⟨(mem_filter.mp hn).1, h (mem_filter.mp hn).2⟩

theorem pref_union_le (A B : Set ℕ) (M : ℕ) : pref (A ∪ B) M ≤ pref A M + pref B M := by
  have h : (Icc 1 M).filter (· ∈ A ∪ B) =
      (Icc 1 M).filter (· ∈ A) ∪ (Icc 1 M).filter (· ∈ B) := by
    ext n
    simp only [mem_union, Set.mem_union, mem_filter]
    exact and_or_left
  rw [pref_eq (A ∪ B), pref_eq A, pref_eq B, h, ← Nat.cast_add]
  exact Nat.cast_le.mpr (card_union_le _ _)

theorem pref_biUnion_le {ι : Type*} (F : Finset ι) (A : ι → Set ℕ) (M : ℕ) :
    pref (⋃ i ∈ F, A i) M ≤ ∑ i ∈ F, pref (A i) M := by
  induction F using Finset.induction_on with
  | empty => simp [pref]
  | @insert i F hi ih =>
    rw [set_biUnion_insert, sum_insert hi]
    exact (pref_union_le _ _ _).trans (add_le_add le_rfl ih)

theorem pref_compl_pos (A : Set ℕ) (M : ℕ) :
    pref {n | 0 < n ∧ n ∉ A} M = (M : ℝ) - pref A M := by
  have he : (Icc 1 M).filter (· ∈ {n | 0 < n ∧ n ∉ A}) =
      (Icc 1 M).filter (· ∉ A) := by
    ext n
    simp only [mem_filter, mem_Icc, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.1, h.2⟩⟩
  rw [pref_eq {n | 0 < n ∧ n ∉ A}, pref_eq A, he, eq_sub_iff_add_eq, add_comm, ← Nat.cast_add]
  rw [card_filter_add_card_filter_not (· ∈ A), Nat.card_Icc]
  simp

/-- Membership ultimately depends only on the residue modulo a positive period. -/
def EventuallyPeriodic (A : Set ℕ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∀ᶠ n in atTop, (n + q ∈ A ↔ n ∈ A)

private theorem period_mul {A : Set ℕ} {q N : ℕ}
    (h : ∀ m ≥ N, m + q ∈ A ↔ m ∈ A) (n : ℕ) (hn : N ≤ n) (k : ℕ) :
    n + q * k ∈ A ↔ n ∈ A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact (h _ (by omega)).trans ih

theorem EventuallyPeriodic.union {A B : Set ℕ}
    (hA : EventuallyPeriodic A) (hB : EventuallyPeriodic B) :
    EventuallyPeriodic (A ∪ B) := by
  obtain ⟨q, hq, hA⟩ := hA
  obtain ⟨r, hr, hB⟩ := hB
  obtain ⟨N, hN⟩ := eventually_atTop.mp hA
  obtain ⟨L, hL⟩ := eventually_atTop.mp hB
  refine ⟨q * r, Nat.mul_pos hq hr, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop L] with n hn hl
  simp only [Set.mem_union]
  exact or_congr (period_mul hN n hn r) (by rw [Nat.mul_comm q r]; exact period_mul hL n hl q)

theorem EventuallyPeriodic.biUnion {ι : Type*} (F : Finset ι) (A : ι → Set ℕ)
    (h : ∀ i ∈ F, EventuallyPeriodic (A i)) : EventuallyPeriodic (⋃ i ∈ F, A i) := by
  induction F using Finset.induction_on with
  | empty => exact ⟨1, by decide, .of_forall (by simp)⟩
  | @insert i F hi ih =>
    rw [set_biUnion_insert]
    exact (h i (mem_insert_self _ _)).union (ih fun j hj => h j (mem_insert_of_mem hj))

/-- A periodically repeated set of residues, starting after the initial period. -/
def residueBad (q : ℕ) (R : Finset ℕ) : Set ℕ := {n | q ≤ n ∧ n % q ∈ R}

theorem residueBad_periodic {q : ℕ} (hq : 0 < q) (R : Finset ℕ) :
    EventuallyPeriodic (residueBad q R) := by
  refine ⟨q, hq, ?_⟩
  filter_upwards [eventually_ge_atTop q] with n hn
  simp [residueBad, hn, Nat.add_mod_right]

theorem residueBad_bound {q : ℕ} (hq : 0 < q) (R : Finset ℕ) (M : ℕ) :
    pref (residueBad q R) M ≤ (R.card : ℝ) / q * M := by
  let T := (Icc 1 M).filter (· ∈ residueBad q R)
  have hT : T.card ≤ (R ×ˢ Icc 1 (M / q)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => (n % q, n / q))
    · intro n hn
      obtain ⟨ha, hb⟩ := mem_filter.mp hn
      exact mem_product.mpr ⟨hb.2, mem_Icc.mpr
        ⟨(Nat.le_div_iff_mul_le hq).mpr (by simpa using hb.1),
          Nat.div_le_div_right (mem_Icc.mp ha).2⟩⟩
    · intro n _ m _ h
      rw [← Nat.mod_add_div n q, ← Nat.mod_add_div m q]
      exact congrArg (fun w : ℕ × ℕ => w.1 + q * w.2) h
  rw [card_product, Nat.card_Icc, Nat.add_sub_cancel] at hT
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_mul_eq_mul_div, le_div_iff₀ hq']
  change (T.card : ℝ) * q ≤ _
  exact_mod_cast calc
    T.card * q ≤ R.card * (M / q) * q := Nat.mul_le_mul_right q hT
    _ ≤ R.card * M := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self M q)

private theorem pref_succ (A : Set ℕ) (M : ℕ) :
    pref A (M+1) = pref A M + if M+1 ∈ A then 1 else 0 := by
  have hi : Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) := by
    ext n
    simp only [mem_insert, mem_Icc]
    omega
  have hne : M + 1 ∉ (Icc 1 M).filter (· ∈ A) := by simp
  unfold pref
  rw [hi, filter_insert]
  split
  · rw [card_insert_of_notMem hne, Nat.cast_add, Nat.cast_one]
  · simp

private theorem error_bounded {f : ℕ → ℝ} {q N : ℕ} (hq : 0 < q)
    (hp : ∀ n ≥ N, f (n + q) = f n) : ∃ B, ∀ n, |f n| ≤ B := by
  obtain ⟨B, hB⟩ := ((Set.finite_Iic (N + q)).image fun n => |f n|).bddAbove
  refine ⟨B, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ N + q
    · exact hB ⟨n, hn, rfl⟩
    · have he : f n = f (n - q) := by
        simpa only [Nat.sub_add_cancel (show q ≤ n by omega)] using hp (n - q) (by omega)
      rw [he]
      exact ih (n - q) (by omega)

theorem EventuallyPeriodic.density {A : Set ℕ} (hA : EventuallyPeriodic A) :
    ∃ d : ℝ, Tendsto (fun M : ℕ => pref A M / M) atTop (𝓝 d) := by
  obtain ⟨q, hq, hp⟩ := hA
  obtain ⟨N, hN⟩ := eventually_atTop.mp hp
  let r := pref A (N + q) - pref A N
  let d : ℝ := r / q
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have hdiff : ∀ n ≥ N, pref A (n + q) - pref A n = r := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [Nat.add_right_comm n 1 q, pref_succ A (n+q), pref_succ A n,
        Nat.add_right_comm n q 1, if_congr (hN (n+1) (by omega)) rfl rfl]
      linarith
  obtain ⟨B, hB⟩ := error_bounded (f := fun n => pref A n - d * n) (N := N) hq (by
    intro n hn
    have hh : d * q = r := div_mul_cancel₀ r hq'
    push_cast
    linarith [hdiff n hn])
  refine ⟨d, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := B)).div_atTop tendsto_natCast_atTop_atTop)
    (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.dist_eq, div_sub' hn'.ne', mul_comm (n : ℝ) d, abs_div, abs_of_pos hn']
  exact div_le_div_of_nonneg_right (hB n) hn'.le


/-- For every fixed prefix only finitely many witnesses to membership are needed. -/
private theorem pref_finite_witness {ι : Type*} (A : ι → Set ℕ) (F : Finset ι) (M : ℕ) :
    ∃ S : Finset ι, F ⊆ S ∧ pref (⋃ i, A i) M ≤ pref (⋃ i ∈ S, A i) M := by
  let T := (Icc 1 M).filter (· ∈ ⋃ i, A i)
  have hex (n : T) : ∃ i, n.val ∈ A i := Set.mem_iUnion.mp (mem_filter.mp n.property).2
  let w : T → ι := fun n => (hex n).choose
  refine ⟨F ∪ T.attach.image w, subset_union_left, ?_⟩
  unfold pref
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  let x : T := ⟨n, hn⟩
  refine mem_filter.mpr ⟨(mem_filter.mp hn).1, Set.mem_iUnion₂.mpr ⟨w x, ?_, (hex x).choose_spec⟩⟩
  exact mem_union.mpr (.inr (mem_image_of_mem w (mem_attach T x)))

/-- The bound on the cost of all tests outside a finite subfamily is uniform in M. -/
theorem pref_iUnion_le_add {ι : Type*} (A : ι → Set ℕ) (b : ι → ℝ)
    (hs : Summable b) (hb : ∀ i (M : ℕ), pref (A i) M ≤ b i * M)
    (F : Finset ι) (M : ℕ) :
    pref (⋃ i, A i) M ≤ pref (⋃ i ∈ F, A i) M + ((∑' i, b i) - ∑ i ∈ F, b i) * M := by
  have hnon (i : ι) : 0 ≤ b i := by
    simpa using (pref_nonneg (A i) 1).trans (hb i 1)
  obtain ⟨S, hFS, hS⟩ := pref_finite_witness A F M
  have he : (⋃ i ∈ S, A i) ⊆ (⋃ i ∈ F, A i) ∪ ⋃ i ∈ S \ F, A i := by
    intro n hn
    obtain ⟨i, hi, hn⟩ := Set.mem_iUnion₂.mp hn
    by_cases h : i ∈ F
    · exact .inl (Set.mem_iUnion₂.mpr ⟨i, h, hn⟩)
    · exact .inr (Set.mem_iUnion₂.mpr ⟨i, mem_sdiff.mpr ⟨hi, h⟩, hn⟩)
  refine hS.trans ((pref_mono he M).trans ((pref_union_le _ _ _).trans
    (add_le_add le_rfl ((pref_biUnion_le _ _ _).trans ?_))))
  calc
    ∑ i ∈ S \ F, pref (A i) M ≤ ∑ i ∈ S \ F, b i * M :=
      sum_le_sum fun i _ => hb i M
    _ = ((∑ i ∈ S, b i) - ∑ i ∈ F, b i) * M := by
      rw [← sum_mul, sum_sdiff_eq_sub hFS]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (sub_le_sub (hs.sum_le_tsum S fun i _ => hnon i) le_rfl)
      (Nat.cast_nonneg _)

theorem pref_iUnion_le {ι : Type*} (A : ι → Set ℕ) (b : ι → ℝ)
    (hs : Summable b) (hb : ∀ i (M : ℕ), pref (A i) M ≤ b i * M) (M : ℕ) :
    pref (⋃ i, A i) M ≤ (∑' i, b i) * M := by
  simpa [pref] using pref_iUnion_le_add A b hs hb ∅ M

/-- Finite unions have density, and the remaining error is uniformly small on every prefix. -/
theorem density_iUnion {ι : Type*} (A : ι → Set ℕ) (b : ι → ℝ)
    (hs : Summable b) (hb : ∀ i (M : ℕ), pref (A i) M ≤ b i * M)
    (hp : ∀ i, EventuallyPeriodic (A i)) :
    ∃ d : ℝ, Tendsto (fun M : ℕ => pref (⋃ i, A i) M / M) atTop (𝓝 d) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro δ hδ
  have hsum : Tendsto (fun F : Finset ι => ∑ i ∈ F, b i) atTop (𝓝 (∑' i, b i)) := hs.hasSum
  obtain ⟨F, hF⟩ := ((tendsto_order.mp hsum).1 ((∑' i, b i) - δ/3) (by linarith)).exists
  let B := ⋃ i ∈ F, A i
  have hsub : B ⊆ ⋃ i, A i :=
    Set.iUnion₂_subset fun i _ => Set.subset_iUnion A i
  have happrox (M : ℕ) (hM : 0 < M) :
      pref B M / M ≤ pref (⋃ i, A i) M / M ∧
      pref (⋃ i, A i) M / M ≤ pref B M / M + δ/3 := by
    have hm : (0 : ℝ) < M := by positivity
    refine ⟨div_le_div_of_nonneg_right (pref_mono hsub M) hm.le, ?_⟩
    have hcost : (∑' i, b i) - ∑ i ∈ F, b i ≤ δ/3 := by linarith
    calc
      _ ≤ (pref B M + (δ/3) * M) / M := div_le_div_of_nonneg_right
        ((pref_iUnion_le_add A b hs hb F M).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcost hm.le))) hm.le
      _ = _ := by rw [add_div, mul_div_cancel_right₀ _ hm.ne']
  obtain ⟨d, hd⟩ := (EventuallyPeriodic.biUnion F A fun i _ => hp i).density
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hd.cauchySeq (δ/3) (by linarith)
  refine ⟨N+1, fun m hm n hn => ?_⟩
  have hd' : dist (pref B m / m) (pref B n / n) < δ/3 := hN m (by omega) n (by omega)
  rw [Real.dist_eq, abs_lt] at hd' ⊢
  obtain ⟨hm₁, hm₂⟩ := happrox m (by omega)
  obtain ⟨hn₁, hn₂⟩ := happrox n (by omega)
  constructor <;> linarith

/-- Cut off each row of tests far enough out to fit its geometric share of ε. -/
theorem common_survivors {ε : ℝ} (hε : 0 < ε)
    (A : ℕ → ℕ → Set ℕ) (b : ℕ → ℕ → ℝ) (hs : ∀ s, Summable (b s))
    (hb : ∀ s, ∀ᶠ j in atTop, EventuallyPeriodic (A s j) ∧
      ∀ M : ℕ, pref (A s j) M ≤ b s j * M) :
    ∃ (J : ℕ → ℕ) (C : Set ℕ) (d : ℝ),
      (∀ n, n ∈ C ↔ 0 < n ∧ ∀ s j, J s ≤ j → n ∉ A s j) ∧
      (∀ M : ℕ, (1-ε) * M ≤ pref C M) ∧
      Tendsto (fun M : ℕ => pref C M / M) atTop (𝓝 d) := by
  have hcut (s : ℕ) : ∃ L : ℕ, (∑' k : ℕ, b s (k + L)) ≤ ε / 2 / 2^s ∧
      ∀ j ≥ L, EventuallyPeriodic (A s j) ∧ ∀ M : ℕ, pref (A s j) M ≤ b s j * M := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hb s)
    have ht := (tendsto_order.mp (tendsto_sum_nat_add (b s))).2 (ε / 2 / 2^s) (by positivity)
    obtain ⟨L, hL, hNL⟩ := (ht.and (eventually_ge_atTop N)).exists
    exact ⟨L, hL.le, fun j hj => hN j (hNL.trans hj)⟩
  let J := fun s => (hcut s).choose
  let U : ℕ × ℕ → Set ℕ := fun i => A i.1 (i.2 + J i.1)
  let B : ℕ × ℕ → ℝ := fun i => b i.1 (i.2 + J i.1)
  have hu (i : ℕ × ℕ) : EventuallyPeriodic (U i) ∧ ∀ M : ℕ, pref (U i) M ≤ B i * M :=
    (hcut i.1).choose_spec.2 _ (Nat.le_add_left _ _)
  have hnon : 0 ≤ B := by
    intro i
    simpa using (pref_nonneg (U i) 1).trans ((hu i).2 1)
  have hrow (s : ℕ) : Summable fun k : ℕ => B (s,k) :=
    (summable_nat_add_iff (J s)).mpr (hs s)
  have hcap (s : ℕ) : (∑' k : ℕ, B (s,k)) ≤ ε / 2 / 2^s := (hcut s).choose_spec.1
  have ht : Summable fun s : ℕ => ∑' k : ℕ, B (s,k) :=
    Summable.of_nonneg_of_le (fun s => tsum_nonneg fun k => hnon (s,k)) hcap
      (summable_geometric_two' ε)
  have hB : Summable B := (summable_prod_of_nonneg hnon).mpr ⟨hrow, ht⟩
  have he : (∑' i, B i) ≤ ε := by
    rw [hB.tsum_prod]
    exact (ht.tsum_le_tsum hcap (summable_geometric_two' ε)).trans_eq (tsum_geometric_two' ε)
  let D := ⋃ i, U i
  let C := {n | 0 < n ∧ n ∉ D}
  obtain ⟨d, hd⟩ := density_iUnion U B hB (fun i => (hu i).2) (fun i => (hu i).1)
  refine ⟨J, C, 1-d, ?_, ?_, ?_⟩
  · intro n
    change 0 < n ∧ n ∉ D ↔ _
    refine and_congr_right fun _ => ⟨fun hn s j hj h => hn ?_, fun hn h => ?_⟩
    · exact Set.mem_iUnion.mpr ⟨(s, j - J s), by simpa [U, Nat.sub_add_cancel hj] using h⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      exact hn i.1 (i.2 + J i.1) (Nat.le_add_left _ _) hi
  · intro M
    have hu' : pref D M ≤ ε * M := (pref_iUnion_le U B hB (fun i => (hu i).2) M).trans
      (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg M))
    dsimp only [C]
    rw [pref_compl_pos]
    linarith
  · refine (tendsto_const_nhds.sub hd).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
    change 1 - pref D M / M = pref {n | 0 < n ∧ n ∉ D} M / M
    rw [pref_compl_pos, sub_div, div_self (show (M : ℝ) ≠ 0 by positivity)]

end
end CommonDilations
