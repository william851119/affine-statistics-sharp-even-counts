module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Numerical portion of the constant-double stopping argument in Section 6 of
*Affine intersections divisible by sixteen*. The terminal bounds and the
transition probabilities are hypotheses of the stopped-average comparison. -/

@[expose] public section

namespace AffineSixteen.Stopping

/-- The two-difference target and the upper bound for a nonexceptional terminal
state, with `h = 2⁻⁽ᵏ⁺²⁾`. -/
def twoPointTarget (h : ℚ) : ℚ := (1 - h) * (1 - 2 * h)

def ordinaryTerminalBound (h : ℚ) : ℚ := 1 - 3 * (3 * h / 2) * (1 - 3 * h)

/-- The exact margin in equation (6.5). -/
theorem terminalMargin (h : ℚ) :
    twoPointTarget h * (1 - h) -
      (twoPointTarget h + 3 * ordinaryTerminalBound h) / 4 =
      h / 8 * (1 - 45 * h - 16 * h ^ 2) := by
  unfold twoPointTarget ordinaryTerminalBound
  ring

theorem terminalMargin_pos {h : ℚ} (hh : 0 < h) (hsmall : h ≤ 1 / 64) :
    (twoPointTarget h + 3 * ordinaryTerminalBound h) / 4 <
      twoPointTarget h * (1 - h) := by
  have hquadratic : h ^ 2 ≤ h / 64 := by
    nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hsmall)]
  have hfactor : 0 < 1 - 45 * h - 16 * h ^ 2 := by linarith
  have hmargin := terminalMargin h
  have hpos : 0 < h / 8 * (1 - 45 * h - 16 * h ^ 2) :=
    mul_pos (by linarith) hfactor
  linarith

/-- The sum of the bounds on entering the exceptional family from orders
`3, …, m+2` is strictly less than one quarter, as in (6.6). -/
theorem hitBudget_lt (m : ℕ) :
    ∑ i ∈ Finset.range m, (1 / 2 : ℚ) ^ i / 8 < 1 / 4 := by
  have hsum : ∑ i ∈ Finset.range m, (1 / 2 : ℚ) ^ i / 8 =
      (1 - (1 / 2 : ℚ) ^ m) / 4 := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hsum]
  have hpow : 0 < (1 / 2 : ℚ) ^ m := by positivity
  linarith

/-- The tail product in (6.7), starting after order two. -/
def tailProduct (h : ℚ) (m : ℕ) : ℚ :=
  ∏ i ∈ Finset.range m, (1 - h / 2 * (1 / 2 : ℚ) ^ i)

private theorem tailProduct_succ (h : ℚ) (m : ℕ) :
    tailProduct h (m + 1) = tailProduct (h / 2) m * (1 - h / 2) := by
  unfold tailProduct
  rw [Finset.prod_range_succ']
  simp only [pow_zero, mul_one]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem tailProduct_gt (m : ℕ) {h : ℚ} (hh : 0 < h) (hsmall : h ≤ 1) :
    1 - h < tailProduct h m := by
  induction m generalizing h with
  | zero => simpa [tailProduct] using sub_lt_self (1 : ℚ) hh
  | succ m ih =>
    rw [tailProduct_succ]
    have hrec := ih (h := h / 2) (by linarith) (by linarith)
    calc
      1 - h ≤ (1 - h / 2) * (1 - h / 2) := by nlinarith [sq_nonneg h]
      _ < tailProduct (h / 2) m * (1 - h / 2) :=
        mul_lt_mul_of_pos_right hrec (by linarith)

/-- Any stopped average with these two terminal estimates and the indicated
exceptional-event bound is strictly below the full product target. -/
theorem stoppedAverage_lt {h w avg : ℚ} (m : ℕ) (hh : 0 < h) (hsmall : h ≤ 1 / 64)
    (hw : w ≤ ∑ i ∈ Finset.range m, (1 / 2 : ℚ) ^ i / 8)
    (havg : avg ≤ w * twoPointTarget h + (1 - w) * ordinaryTerminalBound h) :
    avg < twoPointTarget h * tailProduct h m := by
  have hb : 0 < twoPointTarget h := by
    unfold twoPointTarget
    exact mul_pos (by linarith) (by linarith)
  have hmargin := terminalMargin_pos hh hsmall
  have hu : ordinaryTerminalBound h < twoPointTarget h := by
    nlinarith [mul_nonneg hb.le hh.le]
  have hw' : w ≤ 1 / 4 := (hw.trans_lt (hitBudget_lt m)).le
  calc
    avg ≤ (twoPointTarget h + 3 * ordinaryTerminalBound h) / 4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hw') (sub_nonneg.mpr hu.le)]
    _ < twoPointTarget h * (1 - h) := hmargin
    _ < twoPointTarget h * tailProduct h m :=
      mul_lt_mul_of_pos_left (tailProduct_gt m hh (by linarith)) hb

end AffineSixteen.Stopping
