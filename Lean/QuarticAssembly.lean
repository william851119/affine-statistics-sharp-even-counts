module

public import QuarticCount
public import QuarticSimpleBranch
public import QuarticDividedSquare
public import ValuationOneQuarticRankOne
public import ValuationOneAssembly

/-! Assembly of all alternating four-form cases reducing the sharp quartic
estimate to the signed estimate for nonbasic binary cubics. -/

@[expose] public section
open scoped BigOperators Classical
namespace AffineEvenCounts.ClassicalQuartic
open AlternatingForms ClassicalPhases CubicPairing BasicCubic TwoPoint
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

theorem quartic_of_nonbasic (hB : NonbasicBound V)
    (hH : ∀ (L : V →ₗ[𝔽] 𝔽), NonbasicBound L.ker) :
    ValuationOne.Quartic.ClassicalNonsimpleQuartic V := by
  classical
  intro f hf hz hn hs
  let F := bitForm hf
  change -4795/32768 ≤ cubeBias 3 f
  by_cases hy : ∃ Y : Submodule 𝔽 V, codim Y=1 ∧ restrict F Y=0
  · obtain ⟨Y,hY,hres⟩ := hy
    obtain ⟨L,u,hL,hu⟩ := RankOneTop.exists_functional Y hY
    exact ClassicalQuarticFactor.factor_lower hf hz hn hs L u hu (hL ▸ hres) (hH L)
  push Not at hy
  by_cases he : ∃ a, IsSimple (F.curryLeft a)
  · exact simple_contraction_bound hB hf hz hy he
  push Not at he
  rcases QuarticTensor.TransverseModel.quartic_dichotomy F hn hy he with ⟨B,hr,hB'⟩ | hcount
  · exact QuarticDividedSquare.lower hf hz hB' hr
  let g := fun a => cubeBias 2 (Q f a)
  have hd (a : V) : HasDegreeLE 3 (Q f a) := (hf a).sub_const (f a)
  have ht (a : V) : bitForm (hd a)=F.curryLeft a := bitForm_norm_deriv hf a
  have hpt (a : V) : -11/64+(9/256)*bit (QuarticTensor.Nonbasic F a) ≤ g a := by
    by_cases ha : QuarticTensor.Nonbasic F a
    · simp only [bit,ha,ite_true,mul_one]
      have h := hB _ (hd a) (Qzero hz a) ((ht a) ▸ ha)
      change _ ≤ cubeBias 2 (Q f a)
      linarith
    · simp only [bit,ha,ite_false,mul_zero,add_zero]
      have h := nonsimple_cubic_of_nonbasic hB _ (hd a) ((ht a) ▸ he a)
      change -11/64 ≤ 1-2*hitFraction 2 (Q f a)
      linarith
  have hmean := Finset.expect_le_expect (s:=Finset.univ) (fun a _ => hpt a)
  simp only [Finset.expect_add_distrib,←Finset.mul_expect,Fintype.expect_const,
    ←fraction_eq_expect] at hmean
  rw [mean_deriv]
  change -4795/32768 ≤ 𝔼 a, g a
  linarith

universe u

/-- The signed cubic estimate on finite binary spaces gives the
complementary-phase bound in every degree. -/
theorem nonsimple_bias_of_nonbasic
    (H : ∀ (W : Type u) [AddCommGroup W] [Module 𝔽 W] [Fintype W], NonbasicBound W)
    (W : Type u) [AddCommGroup W] [Module 𝔽 W] [Fintype W] :
    ValuationOne.NonsimpleBias W := by
  have hc : ValuationOne.Quartic.AllNonsimpleCubic.{u} :=
    fun U _ _ _ => nonsimple_cubic_of_nonbasic (H U)
  have hq (U : Type u) [AddCommGroup U] [Module 𝔽 U] [Fintype U] :
      ValuationOne.AlternatingBias.BiasAt U 0 :=
    ValuationOne.Quartic.quartic_of_classical hc (quartic_of_nonbasic (H U) (fun L => H L.ker))
  intro m
  exact ValuationOne.AlternatingBias.all_degrees_of_quartic hq m W

end AffineEvenCounts.ClassicalQuartic
