module

public import CubicLinearCore
public import CubicQuadraticAnchor
public import CubicLinearWhole
public import CubicLinearCollapse
public import QuadraticFourCounts

/-! The nonbasic cubic branch with no negative rank-two derivative. -/

@[expose] public section
namespace AffineEvenCounts.NoNegativeRankTwo
open ClassicalPhases AlternatingForms CubicEight CubicAnchor CubicQuadraticCore CubicLinearCore
open scoped Classical BigOperators
local notation "𝔽" => ZMod 2
local notation "U" => Point 4
universe u
variable {V : Type u} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

def FiniteBounds : Prop := ∀ (q : U→𝔽), HasDegreeLE 2 q → q 0=0 → bias q= -1/4 →
  (𝔼 i, 𝔼 j, TwoPoint.bit (independentSurvivor q i j)) ≤ 60/256 ∧
  ∀ (L : U→ₗ[𝔽]𝔽), L≠0 → (𝔼 i, 𝔼 j, TwoPoint.bit (i∈L.ker)*TwoPoint.bit (j∈L.ker)*TwoPoint.bit (independentSurvivor q i j))≤24/256

/-- The portion of the pointwise four-coordinate argument left when every fiber is affine. -/
def AllAffine : Prop := ∀ (W : Type u) [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  (f : U×W→𝔽) (hf : HasDegreeLE 3 f), f 0=0 → 6≤codim (radical (bitForm hf)) →
  (∀ i, HasDegreeLE 1 (row f i)) → ∀ (q : U→𝔽), HasDegreeLE 2 q → q 0=0 → bias q= -1/4 →
  ∀ (a : W) (b : 𝔽), (∀ i x, f (i,x+a)=f (i,x)+q i+b) → (∀ t, bias (test f t)≠ -1/2) →
  -35/256≤correlation f f f

theorem split (hcount : FiniteBounds) (hall : AllAffine.{u}) (f : U×V→𝔽) (hf : HasDegreeLE 3 f) (h0 : f 0=0)
    (hr : 6≤codim (radical (bitForm hf))) (q : U→𝔽) (hq : HasDegreeLE 2 q) (hq0 : q 0=0) (hb : bias q= -1/4)
    (a : V) (b : 𝔽) (hs : ∀ i x, f (i,x+a)=f (i,x)+q i+b) (hn : ∀ t, bias (test f t)≠ -1/2) :
    -35/256≤correlation f f f := by
  let q' := fun i => q i+b
  have hs' (i x) : f (i,x+a)=f (i,x)+q' i := (hs i x).trans (add_assoc ..)
  have hb' : (bias q')^2=1/16 := by
    simp only [bias,q',Walsh.sign_add,←Finset.expect_mul]
    change (bias q*Walsh.sign b)^2=_
    rw [hb]
    rcases (show ∀ b : 𝔽,b=0 ∨ b=1 by decide) b with rfl|rfl <;> norm_num [Walsh.sign]
  by_cases hh : HasDegreeLE 2 (row f 0)
  · by_cases hl : HasDegreeLE 1 (row f 0)
    · by_cases h : ∀ i, HasDegreeLE 1 (row f i)
      · exact hall V f hf h0 hr h q hq hq0 hb a b hs hn
      · obtain ⟨i,hi⟩ := not_forall.mp h
        exact proper f hf h0 hl ⟨i,hi⟩ q a b hs (hcount q hq hq0 hb).1 (hcount q hq hq0 hb).2
    · exact quadratic_core f hf hh hl q' a hs' hb'
  · linarith [rank_four_cubic_core f hf q' a hs' hb' hh]

theorem bound (hcount : FiniteBounds) (hall : AllAffine.{u}) {f : V→𝔽} (hf : HasDegreeLE 3 f) (h0 : f 0=0)
    (hr : 6≤codim (radical (bitForm hf))) (hn : ∀ t, bias (test f t)≠ -1/2) : -35/256≤correlation f f f := by
  by_cases hg : -1/8 ≤ correlation f f f
  · linarith
  obtain ⟨π,q,a,hπ,ha,hq,hq0,hb,he⟩ := rank_four_anchor hf h0 (lt_of_not_ge hg) hn
  obtain ⟨s,hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  let e := CubicDescent.coordinates π s (fun i => LinearMap.congr_fun hs i)
  let g := fun x => f (e.symm x)
  have hdeg : HasDegreeLE 3 g := hf.compHom e.symm.toLinearMap.toAddMonoidHom
  have heq : bitForm hdeg=(bitForm hf).compLinearMap e.symm.toLinearMap := by
    ext w; rw [bitForm_apply]; change _=bitForm hf (fun i => e.symm.toLinearMap (w i))
    rw [bitForm_apply,HyperplaneRows.cube_comp]; rfl
  have hr' : 6≤codim (radical (bitForm hdeg)) := by
    rw [heq,BinaryExterior.codim_radical_pullback _ _ e.symm.surjective]; exact hr
  let A : π.ker := ⟨a,ha⟩
  have hslope (i : U) (x : π.ker) : g (i,x+A)=g (i,x)+q i+f a := by
    change f (x.val+a+s i)=f (x.val+s i)+q i+f a
    rw [add_right_comm,he,map_add,show π x.val=0 from x.property,show π (s i)=i from LinearMap.congr_fun hs i,zero_add]
  have hn' (t : U×π.ker) : bias (test g t)≠ -1/2 := by
    have H : test g t=(test f (e.symm t))∘e.symm := by funext x; simp only [test,g,diff,Function.comp_apply,map_add]
    rw [H,show (test f (e.symm t))∘e.symm = (test f (e.symm t))∘e.symm.toLinearMap from rfl,bias_pullback _ e.symm.surjective]
    exact hn _
  rw [←CubicDescent.correlation_equiv e.symm f f f]
  exact split hcount hall g hdeg (by simp [g,h0]) hr' q hq hq0 hb A (f a) hslope hn'

theorem affine_of_coloring (hc : CubicLinearWhole.ColoringBound) : AllAffine.{u} := by
  intro W _ _ _ f hf h0 hr hrows q hq hq0 hb a b hs hn
  by_cases hx : ∃ x, CubicLinearWhole.coefficient f x≠0 ∧ CubicLinearWhole.coefficient f x≠q
  · exact CubicLinearWhole.nontrivial_coefficient_of_count hc f hf h0 hrows q hq hq0 hb a b hs hn hx
  · have hq₁ : ∃ i, q i=1 := by
      by_contra! h
      have he (i : U) : q i=0 := ((show ∀ b : 𝔽,b=0 ∨ b=1 by decide) _).resolve_right (h i)
      simp only [bias,he,Walsh.sign,ite_true,Fintype.expect_const] at hb
      norm_num at hb
    have hcoeff (x : W) : CubicLinearWhole.coefficient f x=0 ∨ CubicLinearWhole.coefficient f x=q := by
      by_contra! he; exact hx ⟨x,he⟩
    have h5 := CubicLinearCollapse.codim_le_five hf h0 hrows q hq₁ hcoeff
    omega

/-- The nonbasic branch with no negative rank-two derivative, reduced to
the two explicit four-point-coordinate counts and their coloring refinement. -/
theorem bound_of_counts (hcount : FiniteBounds) (hc : CubicLinearWhole.ColoringBound) {f : V→𝔽}
    (hf : HasDegreeLE 3 f) (h0 : f 0=0) (hr : 6≤codim (radical (bitForm hf)))
    (hn : ∀ t, bias (test f t)≠ -1/2) : -35/256≤correlation f f f :=
  bound hcount (affine_of_coloring hc) hf h0 hr hn

/-- Every normalized nonbasic cubic with no derivative of bias `-1/2`
satisfies the unweighted estimate in Proposition B.11. -/
theorem nonbasic_lower {f : V→𝔽} (hf : HasDegreeLE 3 f) (h0 : f 0=0)
    (hr : 6≤codim (radical (bitForm hf))) (hn : ∀ t, bias (test f t)≠ -1/2) :
    -35/256≤correlation f f f :=
  bound_of_counts (fun _ hq hz hb => QuadraticFour.survivor_counts hq hz hb) QuadraticFour.coloring_bound hf h0 hr hn

end AffineEvenCounts.NoNegativeRankTwo
