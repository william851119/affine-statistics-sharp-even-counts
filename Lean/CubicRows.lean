module

public import CommonCubic
public import ClassicalInduction

/-! Four cosets of the kernel associated to an extremal quadratic
directional derivative of a cubic. -/

@[expose] public section
namespace AffineEvenCounts.CubicRows
open scoped BigOperators Classical
open CubicEight ClassicalPhases
local notation "𝔽" => ZMod 2
abbrev B := 𝔽 × 𝔽
abbrev I : B := (1,0)
abbrev J : B := (0,1)
abbrev K : B := (1,1)

variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]

private theorem bit_expect (f : 𝔽 → ℚ) : (𝔼 b, f b) = (f 0+f 1)/2 := by
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, show (Finset.univ : Finset 𝔽) = {0,1} by decide]
  simp [zero_ne_one]

theorem four_expect (f : B → ℚ) : (𝔼 b, f b) = (f 0+f I+f J+f K)/4 := by
  rw [← Finset.univ_product_univ,Finset.expect_product]
  simp only [bit_expect]
  change _ = (f (0,0)+f (1,0)+f (0,1)+f (1,1))/4
  ring

omit [Module 𝔽 W] in
theorem corr_symm (f g h : W → 𝔽) : correlation f g h = correlation g f h := by
  unfold correlation
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl; intro x _
  apply Finset.expect_congr rfl; intro y _
  rw [add_comm x y,add_comm (f y) (g x)]

theorem corr_cycle (f g h : W → 𝔽) : correlation f g h = correlation g h f := by
  rw [CommonCubic.correlation_pair, CommonCubic.correlation_pair]
  let e : W×W ≃ W×W := {
    toFun := fun v => (v.2,v.1+v.2)
    invFun := fun v => (v.1+v.2,v.1)
    left_inv := by rintro ⟨x,y⟩; simp [add_left_comm y,TopForm.binary_add_self]
    right_inv := by rintro ⟨x,y⟩; simp [add_right_comm x y x,TopForm.binary_add_self] }
  apply Fintype.expect_equiv e
  rintro ⟨x,y⟩
  change Walsh.sign (f x+g y+h (x+y)) = Walsh.sign (g y+h (x+y)+f (y+(x+y)))
  rw [add_left_comm y x y,TopForm.binary_add_self,add_zero]
  congr 1; abel

theorem corr_mixed_zero {f g : W → 𝔽} {a : W} {b : 𝔽}
    (hf : ∀ x, f (x+a)=f x+b) (hg : ∀ x, g (x+a)=g x+b+1) :
    correlation f g g=0 := by
  have eqv : correlation f g g =
      (𝔼 x, 𝔼 y, Walsh.sign (f (x+a)+g y+g ((x+y)+a))) := by
    unfold correlation
    apply Fintype.expect_equiv (Equiv.addRight a)
    intro x
    change _ = 𝔼 y, Walsh.sign (f ((x+a)+a)+g y+g (((x+a)+y)+a))
    simp only [add_assoc x a a,TopForm.binary_add_self,add_zero]
    congr 1
    funext y
    rw [add_right_comm x a y, add_assoc (x+y) a a,TopForm.binary_add_self,add_zero]
  have hs (x y : W) : f (x+a)+g y+g ((x+y)+a) = 1+(f x+g y+g (x+y)) := by
    rw [hf,hg]
    calc
      _ = 1+(f x+g y+g (x+y))+(b+b) := by abel
      _ = _ := by rw [TopForm.binary_add_self,add_zero]
  simp_rw [hs, Walsh.sign_add 1, show Walsh.sign (1:𝔽)= -1 by decide,neg_one_mul,
    Finset.expect_neg_distrib] at eqv
  change correlation f g g = -correlation f g g at eqv
  linarith

theorem four_row_formula (F : B → W → 𝔽) {a : W} {b : 𝔽}
    (hz : ∀ x, F 0 (x+a)=F 0 x+b)
    (hn : ∀ v : B, v≠0 → ∀ x, F v (x+a)=F v x+b+1) :
    (𝔼 i, 𝔼 j, correlation (F i) (F j) (F (i+j))) =
      (correlation (F 0) (F 0) (F 0)+6*correlation (F I) (F J) (F K))/16 := by
  let C := fun i j k => correlation (F i) (F j) (F k)
  have van (v : B) (hv : v≠0) : C 0 v v=0 ∧ C v 0 v=0 ∧ C v v 0=0 := by
    have h := corr_mixed_zero hz (hn v hv)
    refine ⟨h,(corr_symm ..).trans h, (corr_cycle ..).trans ((corr_symm ..).trans h)⟩
  have hI := van I (by decide)
  have hJ := van J (by decide)
  have hK := van K (by decide)
  have cyc (i j k : B) : C i j k = C j k i := corr_cycle .. 
  have sym (i j k : B) : C i j k = C j i k := corr_symm ..
  have h₁ : C I K J = C I J K := (cyc ..).trans ((sym ..).trans (cyc I J K).symm)
  have h₂ : C J I K = C I J K := sym ..
  have h₃ : C J K I = C I J K := (cyc ..).symm
  have h₄ : C K I J = C I J K := cyc ..
  have h₅ : C K J I = C I J K := (sym ..).trans h₃
  change (𝔼 i, 𝔼 j, C i j (i+j)) = (C 0 0 0+6*C I J K)/16
  simp only [four_expect,zero_add,add_zero,show I+I=0 by decide,show J+J=0 by decide,
    show K+K=0 by decide,show I+J=K by decide,show I+K=J by decide,show J+I=K by decide,
    show J+K=I by decide,show K+I=J by decide,show K+J=I by decide,
    hI.1,hI.2.1,hI.2.2,hJ.1,hJ.2.1,hJ.2.2,hK.1,hK.2.1,hK.2.2,h₁,h₂,h₃,h₄,h₅]
  ring

end AffineEvenCounts.CubicRows
