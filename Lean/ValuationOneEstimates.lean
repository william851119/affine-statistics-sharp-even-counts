module

public import RankProducts
public import Stopping
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sharp constants and the quantitative invariant used for rank one and two
in Sections 4–5 of *Sharp affine-subspace statistics at every even count*. -/

@[expose] public section
namespace AffineEvenCounts.ValuationOne

def dyadic (r : ℕ) : ℚ := (1 / 2 : ℚ) ^ r

theorem dyadic_pos (r : ℕ) : 0 < dyadic r := by unfold dyadic; positivity

theorem dyadic_succ (r : ℕ) : dyadic (r+1) = dyadic r / 2 := by
  simp [dyadic, pow_succ, div_eq_mul_inv]

theorem dyadic_antitone : Antitone dyadic :=
  antitone_nat_of_succ_le fun r => by rw [dyadic_succ]; linarith [dyadic_pos r]

/-- The manuscript's near-top target `p_r = 2 ∏ᵢ₌₁ʳ (1−2⁻ⁱ)`. -/
def target (r : ℕ) : ℚ := 2 * RankProducts.factorBlock 0 r

theorem target_succ (r : ℕ) : target (r+1) = target r * (1 - dyadic (r+1)) := by
  simp [target, RankProducts.factorBlock, Finset.prod_range_succ, dyadic, mul_assoc]

theorem target_pos (r : ℕ) : 0 < target r := by
  unfold target
  rw [← RankProducts.basisProbability_eq_block]
  exact mul_pos (by norm_num) (RankProducts.basisProbability_pos (by omega))

theorem target_antitone : Antitone target :=
  antitone_nat_of_succ_le fun r => by
    rw [target_succ]
    nlinarith [mul_pos (target_pos r) (dyadic_pos (r+1))]

theorem target_le_three_quarters {r : ℕ} (hr : 2 ≤ r) : target r ≤ 3/4 := by
  exact (target_antitone hr).trans
    (by norm_num [target, RankProducts.factorBlock, Finset.prod_range_succ] : target 2 ≤ 3/4)

private theorem block_two (m : ℕ) :
    RankProducts.factorBlock 2 m = Stopping.tailProduct (1/4) m := by
  unfold RankProducts.factorBlock Stopping.tailProduct
  apply Finset.prod_congr rfl
  intro i _
  rw [show 2 + i + 1 = i + 3 by omega, pow_add, one_div_pow]
  norm_num

theorem target_gt_nine_sixteenths {r : ℕ} (hr : 2 ≤ r) : 9/16 < target r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  unfold target
  rw [RankProducts.factorBlock_append, Nat.zero_add, block_two]
  have h := Stopping.tailProduct_gt m (h := 1/4) (by norm_num) (by norm_num)
  norm_num [RankProducts.factorBlock, Finset.prod_range_succ] at *
  linarith

/-- The upper bound on the proportion of simple or zero contractions in
equation (5), written using `h = 2⁻ʳ`. -/
def rho (r : ℕ) : ℚ := 5 * dyadic r / 2 - 2 * dyadic r ^ 2

/-- The nondecomposable-top bias bound `n_r` from equation (5), indexed by
`m = r−4`. -/
def biasFloor : ℕ → ℚ
  | 0 => -4795/32768
  | m+1 => (1 - rho (m+5)) * biasFloor m + rho (m+5) * (1 - 2 * target (m+4))

/-- The bias surplus `δ_r=n_r−(1−2p_r)`. -/
def surplus (m : ℕ) : ℚ := biasFloor m - (1 - 2 * target (m+4))

theorem surplus_succ (m : ℕ) : surplus (m+1) =
    (1 - rho (m+5)) * surplus m - 2 * target (m+4) * dyadic (m+5) := by
  unfold surplus
  change (1 - rho (m+5)) * biasFloor m + rho (m+5) * (1 - 2 * target (m+4)) -
    (1 - 2 * target ((m+4)+1)) = _
  rw [target_succ (m+4)]
  ring

/-- Lemma 4.1, inequality (8), for every degree beginning at four. -/
theorem surplus_lower (m : ℕ) :
    2 * dyadic (m+4) * (1 - 2 * target (m+4) / 3) ≤ surplus m := by
  induction m with
  | zero =>
    norm_num [surplus, biasFloor, dyadic, target, RankProducts.factorBlock, Finset.prod_range_succ]
  | succ m ih =>
    by_cases hsmall : m ≤ 2
    · interval_cases m <;>
        norm_num [surplus, biasFloor, rho, dyadic, target, RankProducts.factorBlock,
          Finset.prod_range_succ]
    have he : dyadic (m+5) ≤ 1/256 := by
      have h := dyadic_antitone (show 8 ≤ m+5 by omega)
      norm_num [dyadic] at h ⊢
      exact h
    have hp : target (m+4) ≤ 7/12 := by
      exact (target_antitone (show 7 ≤ m+4 by omega)).trans
        (by norm_num [target, RankProducts.factorBlock, Finset.prod_range_succ] : target 7 ≤ 7/12)
    have hep := dyadic_pos (m+5)
    have hpp := target_pos (m+4)
    have hrho : 0 ≤ rho (m+5) := by
      unfold rho
      nlinarith [mul_nonneg hep.le (sub_nonneg.mpr he)]
    have hrho' : rho (m+5) ≤ 5/512 := by
      unfold rho
      nlinarith [sq_nonneg (dyadic (m+5))]
    have hep' : dyadic (m+5) * target (m+4) ≤ (1/256 : ℚ) * (7/12) :=
      mul_le_mul he hp hpp.le (by norm_num)
    have margin : 0 ≤ 1 - 2 * rho (m+5) - 5/3 * target (m+4) +
        4/3 * rho (m+5) * target (m+4) - 2/3 * dyadic (m+5) * target (m+4) := by
      nlinarith [mul_nonneg hrho hpp.le]
    have lifted := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 - rho (m+5) by linarith)
    have hdouble : dyadic (m+4) = 2 * dyadic (m+5) := by
      rw [dyadic_succ (m+4)]
      ring
    rw [hdouble] at lifted
    rw [surplus_succ]
    change 2 * dyadic (m+5) * (1 - 2 * target ((m+4)+1) / 3) ≤ _
    rw [target_succ (m+4)]
    nlinarith only [lifted, mul_nonneg hep.le margin]

/-- Lemma 4.1, inequality (9): a nondecomposable residual and one
conditional quadratic loss suffice for the required nonalternating gap. -/
theorem bias_after_deletion (m : ℕ) :
    (1 - biasFloor m)/2 - 2 * dyadic (m+4) * target (m+4)/3 ≤
      target (m+4) - dyadic (m+4) := by
  have h := surplus_lower m
  unfold surplus at h
  linarith

end AffineEvenCounts.ValuationOne
