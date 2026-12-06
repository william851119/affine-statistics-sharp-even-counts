module

public import CubicRows
import Mathlib.Tactic.LinearCombination

/-! A constant negative mixed row forces the exceptional cubic. -/

@[expose] public section
namespace AffineEvenCounts.CubicRows
open scoped BigOperators Classical
open ClassicalPhases ClassicalTwoPoint
local notation "𝔽" => ZMod 2
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]

private theorem add_self (x : 𝔽) : x+x=0 := TopForm.binary_add_self x
private theorem cases_f (x : 𝔽) : x=0 ∨ x=1 := (show ∀ z : 𝔽, z=0 ∨ z=1 by decide) x

omit [Fintype W] in
private theorem common_affine (A B C : W → 𝔽) (hc : ∀ x y, A x+B y+C (x+y)=1) :
    ∃ l : W →ₗ[𝔽] 𝔽, (∀ x, A x=l x+A 0) ∧ (∀ x, B x=l x+B 0) ∧ (∀ x, C x=l x+C 0) := by
  have hax (x) := hc x 0
  have hbx (x) := hc 0 x
  have h₀ := hc 0 0
  simp only [zero_add,add_zero] at hax hbx h₀
  let l : W →ₗ[𝔽] 𝔽 := {
    toFun := fun x => C 0-C x
    map_add' := by intro x y; linear_combination -(hc x y)+(hax x)+(hbx y)-h₀
    map_smul' := by intro b x; rcases cases_f b with rfl|rfl <;> simp }
  refine ⟨l,?_,?_,?_⟩
  · intro x; change A x=(C 0-C x)+A 0; linear_combination hax x-h₀
  · intro x; change B x=(C 0-C x)+B 0; linear_combination hbx x-h₀
  · intro x; change C x=(C 0-C x)+C 0
    rw [SmallSupport.sub_bitSpace,add_right_comm,add_self,zero_add]

private def covector (l : W →ₗ[𝔽] 𝔽) (p q : 𝔽) : B×W →ₗ[𝔽] 𝔽 where
  toFun x := l x.2 + p*x.1.1 + q*x.1.2
  map_add' x y := by simp [mul_add]; ring
  map_smul' b x := by rcases cases_f b with rfl|rfl <;> simp

omit [Module 𝔽 W] in
private theorem density_of_flip (R : W → 𝔽) (a : W) (hR : ∀ x, R (x+a)=R x+1) :
    density R = 1/2 := by
  have hw := Fintype.expect_equiv (Equiv.addRight a) (fun x => TwoPoint.bit (R (x+a)≠0))
    (fun x => TwoPoint.bit (R x≠0)) (fun _ => rfl)
  have h (x : W) : TwoPoint.bit (R (x+a)≠0) = 1-TwoPoint.bit (R x≠0) := by
    rw [hR]; rcases cases_f (R x) with h|h <;> norm_num [h,TwoPoint.bit,add_self]
  simp_rw [h,Finset.expect_sub_distrib,Fintype.expect_const] at hw
  rw [density,TwoPoint.fraction_eq_expect]; linarith

theorem exceptional_constant_negative (f : B×W → 𝔽) (hf : HasDegreeLE 3 f) (h0 : f 0=0)
    {a : W} {b : 𝔽}
    (hz : ∀ x, f (0,x+a)=f (0,x)+b) (hi : ∀ x, f (I,x+a)=f (I,x)+b+1)
    (hconst : ∀ x y, f (I,x)+f (J,y)+f (K,x+y)=1) : Exceptional 3 2 f := by
  obtain ⟨l,hI,hJ,hK⟩ := common_affine (fun x => f (I,x)) (fun x => f (J,x)) (fun x => f (K,x)) hconst
  have hc := hconst 0 0
  simp only [zero_add] at hc
  let u := covector l (1+f (I,0)) (1+f (J,0))
  let q := twist f u
  have h₁ (x : W) : q (I,x)=0 := by
    change 1+(f (I,x)+(l x+(1+f (I,0))*1+(1+f (J,0))*0))=0
    rw [hI, mul_one,mul_zero,add_zero]
    calc
      _ = (1+1)+(l x+l x)+(f (I,0)+f (I,0)) := by abel
      _ = 0 := by simp only [add_self,add_zero]
  have h₂ (x : W) : q (J,x)=0 := by
    change 1+(f (J,x)+(l x+(1+f (I,0))*0+(1+f (J,0))*1))=0
    rw [hJ, mul_one,mul_zero,add_zero]
    calc
      _ = (1+1)+(l x+l x)+(f (J,0)+f (J,0)) := by abel
      _ = 0 := by simp only [add_self,add_zero]
  have h₃ (x : W) : q (K,x)=0 := by
    change 1+(f (K,x)+(l x+(1+f (I,0))*1+(1+f (J,0))*1))=0
    rw [hK, mul_one,mul_one]
    calc
      _ = (1+1)+(l x+l x)+(1+(f (I,0)+f (J,0)+f (K,0))) := by abel
      _ = 0 := by simp only [hc,add_self,add_zero]
  have hla : l a = b+1 := by
    have e := hi 0
    rw [zero_add,hI a] at e
    linear_combination e
  have hzq (x : W) : q (0,x+a)=q (0,x)+1 := by
    change 1+(f (0,x+a)+(l (x+a)+_ * (0:𝔽)+_ * (0:𝔽))) = 1+(f (0,x)+(l x+_ * (0:𝔽)+_ * (0:𝔽)))+1
    simp only [mul_zero,add_zero,map_add,hz,hla]
    calc
      _ = 1+(f (0,x)+l x)+1+(b+b) := by abel
      _ = _ := by rw [add_self,add_zero]
  have hd : density q=1/8 := by
    rw [density,TwoPoint.fraction_eq_expect,← Finset.univ_product_univ,Finset.expect_product,four_expect]
    have hz' := density_of_flip (fun x => q (0,x)) a hzq
    rw [density,TwoPoint.fraction_eq_expect] at hz'
    rw [hz']
    norm_num [h₁,h₂,h₃,TwoPoint.bit]
  rw [ClassicalCubic.density_support] at hd
  have hN : 0 < (Fintype.card (B×W):ℚ) := by exact_mod_cast Fintype.card_pos
  have hcount := (div_eq_div_iff (ne_of_gt hN) (by norm_num : (8:ℚ)≠0)).mp hd
  have hsmall : 4*(2^3*(supportPoints q).card) < 7*Fintype.card (B×W) := by
    exact_mod_cast (show (4:ℚ)*(2^3*(supportPoints q).card)<7*(Fintype.card (B×W):ℚ) by linarith)
  have he := SmallSupport.small_support_gap (by decide : 0<3) (twist_degree (by decide) hf u)
    (show ∃ z, q z≠0 from ⟨0,by simp [q,twist,h0]⟩) hsmall
  rcases he with he|he
  · exact exceptional_of_fiber h0 u he.1
  · have hc' : (2:ℚ)*(2^3*(supportPoints q).card) = 3*(Fintype.card (B×W):ℚ) := by exact_mod_cast he.1
    exfalso; linarith

end AffineEvenCounts.CubicRows
