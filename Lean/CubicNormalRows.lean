module

public import CubicDegenerate

/-! The nonexceptional cubic estimate after splitting a negative quadratic derivative. -/

@[expose] public section
namespace AffineEvenCounts.CubicRows
open ClassicalPhases ClassicalTwoPoint CubicEight
open scoped Classical BigOperators
local notation "𝔽" => ZMod 2

variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]

omit [Module 𝔽 W] in
theorem corr_parity (f : W → 𝔽) : correlation f f f = 1-2*parityFraction f := by
  rw [CommonCubic.correlation_pair,parityFraction,TwoPoint.fraction_eq_expect]
  have he (b : 𝔽) : Walsh.sign b=1-2*TwoPoint.bit (b=1) := by
    rcases (show ∀ b : 𝔽,b=0 ∨ b=1 by decide) b with rfl|rfl <;> norm_num [Walsh.sign,TwoPoint.bit]
  simp only [he,Finset.expect_sub_distrib,← Finset.mul_expect,Fintype.expect_const]

omit [Module 𝔽 W] in
theorem corr_lower (f g h : W → 𝔽) : -1≤correlation f g h := by
  rw [CommonCubic.correlation_pair]
  apply le_trans (le_of_eq (Fintype.expect_const (ι := W×W) (-1:ℚ)).symm)
  apply Finset.expect_le_expect
  intro z _; unfold Walsh.sign; split <;> norm_num

omit [Module 𝔽 W] in
theorem corr_split (f : B×W → 𝔽) :
    correlation f f f = 𝔼 i, 𝔼 j, correlation (fun z => f (i,z))
      (fun z => f (j,z)) (fun z => f (i+j,z)) := by
  unfold correlation
  have hp (F : B×W → ℚ) : (𝔼 v, F v)=𝔼 i, 𝔼 x, F (i,x) := by
    rw [← Finset.univ_product_univ,Finset.expect_product]
  simp_rw [hp]
  apply Finset.expect_congr rfl; intro i _
  rw [Finset.expect_comm]
  rfl

theorem corr_nonexceptional (f : B×W → 𝔽) (hf : HasDegreeLE 3 f) (h0 : f 0=0)
    (hne : ¬Exceptional 3 2 f) {a : W} {b : 𝔽}
    (hz : ∀ x, f (0,x+a)=f (0,x)+b)
    (hn : ∀ i : B, i≠0 → ∀ x, f (i,x+a)=f (i,x)+b+1) :
    -1/4≤correlation f f f := by
  let R := fun (i : B) (x : W) => f (i,x)
  have hdeg : HasDegreeLE 3 (R I) := by
    have h := (hf.translate (I,0)).compHom (AddMonoidHom.inr B W)
    simpa [R] using h
  have ddeg (j : B) : HasDegreeLE 2 (fun x => R j x-R I x) := by
    have h := ((hf (j-I,0)).translate (I,0)).compHom (AddMonoidHom.inr B W)
    simpa [R,diff] using h
  have hmix : -1/2≤correlation (R I) (R J) (R K) := by
    rcases CommonCubic.dichotomy hdeg (ddeg J) (ddeg K) with h | ⟨c,hc⟩
    · simpa only [neg_div] using (abs_le.mp h).1
    · rcases (show ∀ z : 𝔽, z=0 ∨ z=1 by decide) c with rfl|rfl
      · norm_num [correlation,hc,Walsh.sign]
      · exact (hne (exceptional_constant_negative f hf h0 hz (hn I (by decide)) hc)).elim
  rw [corr_split]
  change _ ≤ 𝔼 i, 𝔼 j, correlation (R i) (R j) (R (i+j))
  rw [four_row_formula R hz hn]
  linarith [corr_lower (R 0) (R 0) (R 0)]

end AffineEvenCounts.CubicRows
