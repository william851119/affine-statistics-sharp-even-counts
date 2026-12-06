module

public import CubicFourRowCore
public import CubicQuadraticAnchor

/-! A quadratic derivative of mean sign −1/2 is exactly the indicator of
the complement of a codimension-two kernel. This gives four parallel rows. -/

@[expose] public section
open scoped Classical BigOperators
namespace AffineEvenCounts.NegativeRankTwo
open ClassicalPhases CubicEight CubicRows CubicFourRowCore CubicAnchor AlternatingForms BasicCubic
local notation "𝔽" => ZMod 2
universe u
variable {V : Type u} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

private theorem rank_two {q : V→𝔽} (hq : HasDegreeLE 2 q) (hz : q 0=0) (hb : bias q= -1/2) :
    codim (radical (bitForm hq))=2 := by
  let r := codim (radical (bitForm hq))
  have hμ : (bias q)^2=ValuationOne.dyadic r :=
    (gauss_dichotomy hq hz).resolve_left (show bias q≠0 by linarith)
  rw [hb] at hμ
  have hu : r<3 := by
    by_contra! h
    have ht := ValuationOne.dyadic_antitone h
    norm_num [ValuationOne.dyadic] at ht hμ
    linarith
  have hl : 1<r := by
    by_contra! h
    have ht := ValuationOne.dyadic_antitone h
    norm_num [ValuationOne.dyadic] at ht hμ
    linarith
  change r=2
  omega

private theorem three_points {q : Point 2→𝔽} (hz : q 0=0) (hb : bias q= -1/2) (x : Point 2) :
    q x=if x=0 then 0 else 1 := by
  classical
  have hc : Fintype.card (Point 2)=4 := by simp [Point,ZMod.card,Fintype.card_pi]
  have hμ := bias_density q
  rw [ClassicalCubic.density_support,hc,hb] at hμ
  have hs : (supportPoints q).card=3 := by exact_mod_cast (show ((supportPoints q).card : ℚ)=3 by linarith)
  have hsub : supportPoints q ⊆ Finset.univ.erase 0 := by
    intro y hy
    have h : y≠0 := fun e => mem_supportPoints.mp hy (e ▸ hz)
    simp [h]
  have he : supportPoints q=Finset.univ.erase 0 := Finset.eq_of_subset_of_card_le hsub (by simp [hs,hc])
  split_ifs with hx
  · exact hx ▸ hz
  · have hn : x∈supportPoints q := by simp [he,hx]
    exact ((show ∀ b : 𝔽,b=0 ∨ b=1 by decide) _).resolve_left (mem_supportPoints.mp hn)

theorem anchor {f : V→𝔽} (hf : HasDegreeLE 3 f) (h0 : f 0=0) (a : V) (hb : bias (test f a)= -1/2) :
    ∃ π : V →ₗ[𝔽] B, Function.Surjective π ∧ π a=0 ∧
      ∀ x, f (x+a)=f x+f a+(if π x=0 then 0 else 1) := by
  classical
  have hd : HasDegreeLE 2 (test f a) := (hf a).sub_const (f a)
  have hz : test f a 0=0 := by simp [test,diff,h0]
  obtain ⟨π,q,hπ,_,_,hq0,hμ,he⟩ := quadratic_quotient hd hz (by linarith) (rank_two hd hz hb)
  let e := LinearEquiv.finTwoArrow 𝔽 𝔽
  have hq := three_points hq0 (hμ.trans hb)
  have hzero : test f a a=0 := by
    simp only [test,diff,TopForm.binary_add_self,h0,SmallSupport.sub_bitSpace,zero_add]
  have ha : π a=0 := by
    by_contra hn
    simpa [hzero,hq,hn] using he a
  refine ⟨e.toLinearMap.comp π,e.surjective.comp hπ,by simp [ha],?_⟩
  intro x
  have ht := (he x).trans (hq (π x))
  change f (x+a)-f x-f a=_ at ht
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,map_eq_zero_iff e e.injective]
  rw [←ht]; abel

abbrev SimpleCore : Prop := ∀ (W : Type u) [AddCommGroup W] [Module 𝔽 W] [Fintype W]
    (g : B×W→𝔽) (hg : HasDegreeLE 3 g), g 0=0 → IsSimple (bitForm (row_degree hg 0)) →
    ∀ (a : W) (b : 𝔽), (∀ x, g (0,x+a)=g (0,x)+b) →
      (∀ i : B, i≠0 → ∀ x,g (i,x+a)=g (i,x)+b+1) → -35/256≤correlation g g g

theorem bound_of_simple (S : SimpleCore.{u}) {f : V→𝔽} (hf : HasDegreeLE 3 f) (h0 : f 0=0)
    (hr : 6≤codim (radical (bitForm hf))) (a : V) (hb : bias (test f a)= -1/2) :
    -35/256≤correlation f f f := by
  obtain ⟨π,hπ,ha,shift⟩ := anchor hf h0 a hb
  obtain ⟨s,hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  let e := CubicDescent.coordinates π s (fun i => LinearMap.congr_fun hs i)
  let g := fun x => f (e.symm x)
  have hd : HasDegreeLE 3 g := hf.compHom e.symm.toLinearMap.toAddMonoidHom
  have hz : g 0=0 := by simp [g,h0]
  let A : π.ker := ⟨a,ha⟩
  have hshift (i : B) (x : π.ker) : g (i,x+A)=g (i,x)+f a+(if i=0 then 0 else 1) := by
    change f (x.val+a+s i)=f (x.val+s i)+f a+_
    rw [add_right_comm,shift,map_add,show π x.val=0 from x.property,zero_add,
      show π (s i)=i from LinearMap.congr_fun hs i]
  have hzero (x : π.ker) : g (0,x+A)=g (0,x)+f a := by simpa using hshift 0 x
  have hnon (i : B) (hi : i≠0) (x : π.ker) : g (i,x+A)=g (i,x)+f a+1 := by simpa [hi] using hshift i x
  rw [←CubicDescent.correlation_equiv e.symm f f f]
  change -35/256≤correlation g g g
  by_cases hsimp : IsSimple (bitForm (row_degree hd 0))
  · exact S _ g hd hz hsimp A (f a) hzero hnon
  by_cases ht : bitForm (row_degree hd 0)=0
  · have heq : bitForm hd=(bitForm hf).compLinearMap e.symm.toLinearMap := by
      ext w
      rw [bitForm_apply]
      change _=bitForm hf (fun i => e.symm.toLinearMap (w i))
      rw [bitForm_apply,HyperplaneRows.cube_comp]; rfl
    have hr' : 6≤codim (radical (bitForm hd)) := by
      rw [heq,BinaryExterior.codim_radical_pullback _ _ e.symm.surjective]; exact hr
    linarith [CubicFourRowCore.quadratic_core hd hz ((bitForm_zero_iff _).mp ht) hr' hzero hnon]
  · linarith [CubicFourRowCore.nonsimple_core hd hz ht hsimp hzero hnon]

end AffineEvenCounts.NegativeRankTwo
