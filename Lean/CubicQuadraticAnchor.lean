module

public import CubicAnchor
public import BasicCubicFactor
public import CubicDescent
import Mathlib.Tactic.NormNum.IsSquare

/-! Extracting a rank-four quotient from a low signed cubic average in
the absence of a negative rank-two derivative. -/

@[expose] public section
namespace AffineEvenCounts.CubicAnchor
open scoped BigOperators Classical
open CubicEight ClassicalPhases BasicCubic AlternatingForms
local notation "𝔽" => ZMod 2
variable {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]
  [AddCommGroup W] [Module 𝔽 W] [Fintype W]

omit [Module 𝔽 V] [Fintype V] in
def test (f : V → 𝔽) (a x : V) : 𝔽 := diff a f x-f a

omit [Module 𝔽 V] in
theorem correlation_tests (f : V → 𝔽) : correlation f f f=𝔼 a,bias (test f a) := by
  unfold correlation bias
  apply Finset.expect_congr rfl; intro a _
  apply Finset.expect_congr rfl; intro x _
  congr 1
  simp only [test,diff,SmallSupport.sub_bitSpace,add_comm x a]
  abel

theorem bias_pullback (π : V →ₗ[𝔽] W) (hp : Function.Surjective π) (q : W → 𝔽) :
    bias (q∘π)=bias q := by
  have he := CubicDescent.correlation_pullback π hp q (fun _ => 0) (fun _ => 0)
  simpa only [correlation,bias,Function.comp_apply,add_zero,Fintype.expect_const] using he

theorem radical_shift {q : V → 𝔽} (hq : HasDegreeLE 2 q) (h0 : q 0=0) (hμ : bias q≠0)
    {a : V} (ha : a∈radical (bitForm hq)) (x : V) : q (x+a)=q x := by
  have hv (z : V) : q (z+a)=q z+q a := by
    have he := polar_eval hq a z
    have hp : pair (bitForm hq) a z=0 := DFunLike.congr_fun (mem_radical.mp ha) (fun _ => z)
    rw [hp,h0,add_zero,add_comm a z] at he
    exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp he.symm)
  have he := Fintype.expect_equiv (Equiv.addRight a) (fun z => Walsh.sign (q (z+a))) (fun z => Walsh.sign (q z))
    (fun _ => rfl)
  simp only [hv,Walsh.sign_add,← Finset.expect_mul] at he
  have hqa : q a=0 := by
    by_contra hn
    rw [show Walsh.sign (q a)= -1 by simp [Walsh.sign,hn]] at he
    apply hμ
    unfold bias
    linarith
  rw [hv,hqa,add_zero]

theorem quadratic_quotient {q : V → 𝔽} (hq : HasDegreeLE 2 q) (h0 : q 0=0) (hμ : bias q≠0)
    {r : ℕ} (hr : codim (radical (bitForm hq))=r) :
    ∃ (π : V →ₗ[𝔽] Point r) (p : Point r → 𝔽), Function.Surjective π ∧
      π.ker=radical (bitForm hq) ∧ HasDegreeLE 2 p ∧ p 0=0 ∧ bias p=bias q ∧
      ∀ x,q x=p (π x) := by
  obtain ⟨π,hπ,hK⟩ := quotient_with_kernel (radical (bitForm hq)) hr
  obtain ⟨s,hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  let p := fun x => q (s x)
  have he (x : V) : q x=p (π x) := by
    have hk : x-s (π x) ∈ radical (bitForm hq) := by
      rw [← hK,LinearMap.mem_ker,map_sub,show π (s (π x))=π x from LinearMap.congr_fun hs _,sub_self]
    have ht := radical_shift hq h0 hμ hk (s (π x))
    rwa [add_sub_cancel _ _] at ht
  refine ⟨π,p,hπ,hK,SmallSupport.degree_comp hq s.toAddMonoidHom,by simp [p,h0],?_,he⟩
  rw [show q=p∘π from funext he, bias_pullback π hπ]

theorem low_quadratic_rank {q : V → 𝔽} (hq : HasDegreeLE 2 q) (h0 : q 0=0)
    (hb : bias q < -1/8) (hn : bias q≠ -1/2) :
    codim (radical (bitForm hq))=4 ∧ bias q= -1/4 := by
  let r := codim (radical (bitForm hq))
  have hμ : (bias q)^2=ValuationOne.dyadic r :=
    (gauss_dichotomy hq h0).resolve_left (show bias q≠0 by linarith)
  have he : r<6 := by
    by_contra! h
    have hle := hμ.le.trans (ValuationOne.dyadic_antitone h)
    norm_num [ValuationOne.dyadic] at hle
    nlinarith [sq_nonneg (bias q+1/8)]
  have hld : -(1/2:ℚ)≤bias q := by simpa only [neg_div,bias,signMean] using quadratic_sign_lower hq h0
  have hs : IsSquare (ValuationOne.dyadic r) := ⟨bias q,by rw [← hμ,pow_two]⟩
  change r=4 ∧ _
  interval_cases r <;> norm_num [ValuationOne.dyadic] at hs <;>
    norm_num [ValuationOne.dyadic] at hμ ⊢
  · rcases hμ with h|h <;> linarith
  · apply hn
    nlinarith
  · nlinarith

theorem rank_four_anchor {f : V → 𝔽} (hf : HasDegreeLE 3 f) (h0 : f 0=0)
    (hl : correlation f f f < -1/8) (hn : ∀ a,bias (test f a)≠ -1/2) :
    ∃ (π : V →ₗ[𝔽] Point 4) (q : Point 4 → 𝔽) (a : V), Function.Surjective π ∧
      π a=0 ∧ HasDegreeLE 2 q ∧ q 0=0 ∧ bias q= -1/4 ∧
      ∀ x, f (x+a)=f x+q (π x)+f a := by
  obtain ⟨a,ha⟩ : ∃ a,bias (test f a)< -1/8 := by
    by_contra! h
    have t := Finset.expect_le_expect (s := Finset.univ) (fun a _ => h a)
    rw [Fintype.expect_const,← correlation_tests] at t; linarith
  have hd : HasDegreeLE 2 (test f a) := (hf a).sub_const (f a)
  have hz : test f a 0=0 := by simp [test,diff,h0]
  obtain ⟨hr,hb⟩ := low_quadratic_rank hd hz ha (hn a)
  obtain ⟨π,q,hπ,hK,hq,hq0,hμ,he⟩ := quadratic_quotient hd hz (by linarith) hr
  have H : a∈radical (bitForm hd) := by
    rw [← pairLinear_zero]
    ext x
    rw [pairLinear_apply,polar_eval hd,hz,add_zero]
    simp only [test,diff,TopForm.binary_add_self,h0,SmallSupport.sub_bitSpace,zero_add,
      add_assoc a x a,← add_assoc a a x,add_comm x a,add_zero]
    abel_nf
    simp only [LinearMap.zero_apply]
    exact (show ∀ b c d : 𝔽,(2:ℤ) • b+((2:ℤ) • c+(2:ℤ) • d)=0 by decide) _ _ _
  refine ⟨π,q,a,hπ,show a∈π.ker from hK.symm ▸ H,hq,hq0,hμ.trans hb,?_⟩
  intro x
  rw [← he]
  simp only [test,diff]
  abel

end AffineEvenCounts.CubicAnchor
