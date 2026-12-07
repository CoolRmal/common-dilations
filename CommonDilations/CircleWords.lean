module

public import CommonDilations.FourierCode
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Tactic.Positivity

/-!
# Reading a circle point from its digits

Choose representatives in the half-open unit interval so that the digit
at every endpoint is unambiguous. Points sharing a prefix of length n
are at distance at most one over the base to the power n.
-/

@[expose] public section

open MeasureTheory
open scoped Classical
noncomputable section
namespace CommonDilations.Coding

local notation "𝕋" => AddCircle (1 : ℝ)

def repr0 (x : 𝕋) : ℝ := (AddCircle.equivIco (1 : ℝ) 0 x).val

theorem repr0_mem (x : 𝕋) : repr0 x ∈ Set.Ico (0 : ℝ) 1 := by
  simpa only [zero_add, repr0] using (AddCircle.equivIco (1 : ℝ) 0 x).property

private theorem coe_repr0 (x : 𝕋) : (↑(repr0 x) : 𝕋) = x := AddCircle.coe_equivIco

/-- The first digit of the representative in the half-open unit interval. -/
def digit (p : ℕ) [NeZero p] (x : 𝕋) : Fin p :=
  ⟨⌊(p : ℝ) * repr0 x⌋₊, (Nat.floor_lt (mul_nonneg (by positivity) (repr0_mem x).1)).mpr
    (mul_lt_of_lt_one_right (Nat.cast_pos.mpr (NeZero.pos p)) (repr0_mem x).2)⟩

theorem measurable_digit (p : ℕ) [NeZero p] : Measurable (digit p) := by
  have hr : Measurable repr0 :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
  have hm : Measurable (fun x => ⌊(p : ℝ) * repr0 x⌋₊) :=
    (measurable_const.mul hr).nat_floor
  let f (k : ℕ) : Fin p := Fin.ofNat p k
  have heq : digit p = fun x => f ⌊(p : ℝ) * repr0 x⌋₊ := by
    funext x
    exact Fin.ext (Nat.mod_eq_of_lt (digit p x).isLt).symm
  rw [heq]
  exact (measurable_of_countable f).comp hm

private theorem repr0_mul (p : ℕ) [NeZero p] (x : 𝕋) :
    repr0 (p • x) = (p : ℝ) * repr0 x - (digit p x).val := by
  have h : (↑((p : ℝ) * repr0 x - (digit p x).val) : 𝕋) = p • x := by
    rw [AddCircle.coe_sub, ← nsmul_eq_mul, AddCircle.coe_nsmul, coe_repr0,
      show (↑(digit p x).val : ℝ) = (digit p x).val • (1 : ℝ) by simp,
      AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero, sub_zero]
  conv_lhs => rw [← h]
  apply AddCircle.equivIco_coe_of_mem
  rw [zero_add]
  exact ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg (by positivity) (repr0_mem x).1)),
    sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩

private theorem repr0_close (p : ℕ) [NeZero p] (n : ℕ) {x y : 𝕋}
    (h : word (fun z : 𝕋 => p • z) (digit p) n x =
      word (fun z : 𝕋 => p • z) (digit p) n y) :
    |repr0 x - repr0 y| ≤ 1 / (p : ℝ)^n := by
  induction n generalizing x y with
  | zero =>
    rw [pow_zero, div_one, abs_le]
    have hx := repr0_mem x
    have hy := repr0_mem y
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  | succ n ih =>
    have hd : digit p x = digit p y := congrFun h 0
    have hb := ih (x := p • x) (y := p • y) (funext fun i => congrFun h i.succ)
    rw [repr0_mul, repr0_mul, hd, sub_sub_sub_cancel_right, ← mul_sub, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg p)] at hb
    rw [pow_succ, div_mul_eq_div_div, le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos p))]
    exact (mul_comm _ _).trans_le hb

/-- Fix one representative per nonempty prefix cell. -/
def center (p : ℕ) [NeZero p] (n : ℕ) (w : Fin n → Fin p) : 𝕋 :=
  if h : ∃ y, word (fun z : 𝕋 => p • z) (digit p) n y = w then h.choose else 0

theorem dist_center (p : ℕ) [NeZero p] (n : ℕ) (x : 𝕋) :
    dist x (center p n (word (fun z : 𝕋 => p • z) (digit p) n x)) ≤ 1 / (p : ℝ)^n := by
  have h : ∃ y, word (fun z : 𝕋 => p • z) (digit p) n y =
      word (fun z : 𝕋 => p • z) (digit p) n x := ⟨x, rfl⟩
  rw [center, dite_eq_left h]
  calc
    dist x h.choose = dist (↑(repr0 x) : 𝕋) (↑(repr0 h.choose) : 𝕋) := by
      rw [coe_repr0, coe_repr0]
    _ ≤ ‖repr0 x - repr0 h.choose‖ := by
      rw [dist_eq_norm, ← AddCircle.coe_sub]
      exact QuotientAddGroup.norm_mk_le_norm
    _ ≤ _ := by
      rw [Real.norm_eq_abs]
      exact repr0_close p n h.choose_spec.symm

end CommonDilations.Coding
