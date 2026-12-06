module

public import CubicNormalRows

/-! The classical cubic gap. Strictly exceeding 5/8 forces the kernel of
a three-coordinate quotient, up to an affine-linear summand. -/

@[expose] public section
namespace AffineEvenCounts.ClassicalCubic
open scoped BigOperators Classical
open CubicEight CubicRows ClassicalPhases ClassicalTwoPoint
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

private theorem casesBit (x : 𝔽) : x=0 ∨ x=1 := (show ∀ z : 𝔽, z=0 ∨ z=1 by decide) x

private theorem quadratic_witness {f : V → 𝔽} (hf : HasDegreeLE 3 f) (h0 : f 0=0)
    (hbad : 5/8 < parityFraction f) :
    ∃ (a : V) (π : V →ₗ[𝔽] B), Function.Surjective π ∧ π a=0 ∧
      (∀ x, π x=0 → f (x+a)=f x+f a) ∧
      (∀ x, π x≠0 → f (x+a)=f x+f a+1) := by
  let q := fun a x => 1 + (diff a f x - f a)
  have hmean : parityFraction f = 1 - 𝔼 a, density (q a) := by
    rw [parityFraction, TwoPoint.fraction_eq_expect,← Finset.univ_product_univ,Finset.expect_product]
    simp_rw [density,TwoPoint.fraction_eq_expect]
    have he (a x : V) : TwoPoint.bit (f a+f x+f (a+x)=1) = 1-TwoPoint.bit (q a x≠0) := by
      rw [add_comm a x]
      rcases casesBit (f a) with h₁|h₁ <;> rcases casesBit (f x) with h₂|h₂ <;>
        rcases casesBit (f (x+a)) with h₃|h₃ <;> norm_num [q,diff,h₁,h₂,h₃,TwoPoint.bit,
          SmallSupport.sub_bitSpace, show (1:𝔽)+1=0 by decide]
    change (𝔼 a, 𝔼 x, TwoPoint.bit (f a+f x+f (a+x)=1)) = _
    simp only [he,Finset.expect_sub_distrib,Fintype.expect_const]
  obtain ⟨a,ha⟩ : ∃ a, density (q a)<3/8 := by
    by_contra! hall
    have hav := Finset.expect_le_expect (s := Finset.univ) (fun x _ => hall x)
    simp only [Fintype.expect_const] at hav; linarith
  have hq : HasDegreeLE 2 (q a) := (HasDegreeLE.const 1 2).add ((hf a).sub_const (f a))
  have hq0 : q a 0=1 := by simp [q,diff,h0]
  have hN : (0:ℚ)<Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [density_support,div_lt_div_iff₀ hN (by norm_num)] at ha
  obtain ⟨L,b,hL,hfibre⟩ : SmallSupport.AffineFiber 2 (supportPoints (q a)) := by
    have hsmall : 4*(2^2*(supportPoints (q a)).card)<7*Fintype.card V := by
      exact_mod_cast (show (4:ℚ)*(2^2*(supportPoints (q a)).card)<7*(Fintype.card V:ℚ) by linarith)
    rcases SmallSupport.small_support_gap (by decide : 0<2) hq ⟨0,hq0 ▸ one_ne_zero⟩ hsmall with h|h
    · exact h.1
    · have hc : (2:ℚ)*(2^2*(supportPoints (q a)).card)=3*(Fintype.card V:ℚ) := by exact_mod_cast h.1
      exfalso; linarith
  have hb : b=0 := by
    have := (hfibre 0).mp (mem_supportPoints.mpr (hq0 ▸ one_ne_zero))
    simpa using this.symm
  subst b
  let e := LinearEquiv.finTwoArrow 𝔽 𝔽
  let π := e.toLinearMap.comp L
  have hπ (x : V) : π x=0 ↔ q a x≠0 := by
    change e (L x) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective, ← hfibre,mem_supportPoints]
  have haa : q a a=1 := by
    simp [q,diff,TopForm.binary_add_self,h0,SmallSupport.sub_bitSpace,TopForm.binary_add_self,add_assoc]
  refine ⟨a,π,e.surjective.comp hL,(hπ a).mpr (haa ▸ one_ne_zero),?_,?_⟩
  · intro x hx
    exact (show ∀ n u v : 𝔽, 1+(v-n-u)≠0 → v=n+u by decide) _ _ _ ((hπ x).mp hx)
  · intro x hx
    exact (show ∀ n u v : 𝔽, ¬(1+(v-n-u)≠0) → v=n+u+1 by decide) _ _ _ ((not_congr (hπ x)).mp hx)

private noncomputable def split (π : V →ₗ[𝔽] B) (s : B →ₗ[𝔽] V)
    (hs : ∀ b, π (s b)=b) : V ≃ₗ[𝔽] B×π.ker where
  toFun x := (π x, ⟨x-s (π x), by simp [LinearMap.mem_ker,hs]⟩)
  invFun w := w.2.val+s w.1
  left_inv _ := sub_add_cancel _ _
  right_inv := by
    rintro ⟨i,z⟩
    have hz : π z.val=0 := z.property
    ext <;> simp [hz,hs]
  map_add' x y := by ext <;> simp [map_add]; abel
  map_smul' b x := by ext <;> simp [map_smul,smul_sub]

private theorem normalized_robust {f : V → 𝔽} (hf : HasDegreeLE 3 f) (h0 : f 0=0)
    (he : ¬Exceptional 3 2 f) : parityFraction f ≤ 5/8 := by
  by_contra! hbad
  obtain ⟨a,π,hπ,ha,hz,hn⟩ := quadratic_witness hf h0 hbad
  obtain ⟨s,hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  have hsec (i : B) : π (s i)=i := LinearMap.congr_fun hs i
  let e := split π s hsec
  let F := fun w => f (e.symm w)
  have hd : HasDegreeLE 3 F := SmallSupport.degree_comp hf e.symm.toLinearMap.toAddMonoidHom
  have hF0 : F 0=0 := by simp [F,h0]
  have hne : ¬ Exceptional 3 2 F := by
    rintro ⟨L,hL,hD⟩
    refine he ⟨L.comp e.toLinearMap,hL.comp e.surjective,?_⟩
    have HH := SmallSupport.degree_comp hD e.toLinearMap.toAddMonoidHom
    convert HH using 1
    funext x
    by_cases hx : L (e x)=0 <;> simp [F,kernelIndicator,hx]
  let A : π.ker := ⟨a,ha⟩
  have hslope (i : B) (x : π.ker) : e.symm (i,x+A) = e.symm (i,x)+a := by
    change x.val+a+s i = x.val+s i+a
    abel
  have hp (i : B) (x : π.ker) : π (e.symm (i,x)) = i := by
    change π (x.val+s i)=i
    rw [map_add,show π x.val=0 from x.property,hsec,zero_add]
  have hL : -1/4≤correlation F F F := by
    apply corr_nonexceptional F hd hF0 hne (a := A) (b := f a)
    · intro x
      exact (congrArg f (hslope 0 x)).trans (hz _ (hp 0 x))
    · intro i hi x
      exact (congrArg f (hslope i x)).trans (hn _ (fun hz => hi ((hp i x).symm.trans hz)))
  have hh : correlation F F F=correlation f f f := by
    unfold correlation
    apply Fintype.expect_equiv e.symm.toEquiv
    intro x; apply Fintype.expect_equiv e.symm.toEquiv
    intro y; simp [F]
  rw [hh,corr_parity] at hL
  linarith

/-- Lemma B.5 for general finite binary vector spaces. -/
theorem binary_nonexceptional_two_le {f : V → 𝔽} (hf : HasDegreeLE 3 f)
    (hne : ¬Exceptional 3 2 f) : hitFraction 2 f ≤ 5/8 := by
  let g := fun x => f x-f 0
  have h0 : g 0=0 := sub_self _
  rw [← hitFraction_sub_const 1 f (f 0)]
  change hitFraction 2 g ≤ _
  rw [hitFraction_two h0]
  exact normalized_robust (hf.sub_const (f 0)) h0 (fun h => hne (exceptional_of_sub_const h))

theorem equality_iff {f : V → 𝔽} (hf : HasDegreeLE 3 f) :
    hitFraction 2 f=21/32 ↔ Exceptional 3 2 f := by
  constructor
  · intro hh
    by_contra hn
    have := binary_nonexceptional_two_le hf hn
    linarith
  · intro hh
    rw [exceptional_hitFraction hh (by decide)]
    norm_num [beta,Finset.prod_range_succ]

end AffineEvenCounts.ClassicalCubic
