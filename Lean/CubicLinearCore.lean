module

public import CubicQuadraticCore

/-! The rank-one pairs and the proper-kernel branch of the linear core. -/

@[expose] public section
namespace AffineEvenCounts.CubicLinearCore
open CubicEight CubicAnchor ClassicalPhases CommonCubic CubicQuadraticCore
open scoped BigOperators Classical
local notation "𝔽" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module 𝔽 U] [Fintype U] [AddCommGroup V] [Module 𝔽 V] [Fintype V]

theorem single_nonneg {g h : V → 𝔽} (hg : HasDegreeLE 1 g) (hz : g 0=0) : 0≤correlation g h h := by
  have ha (x y : V) : g (x+y)=g x+g y := by
    have he := (SmallSupport.linearPart g hg).map_add x y
    simpa only [SmallSupport.linearPart,LinearMap.coe_mk,AddHom.coe_mk,hz,sub_zero] using he
  let b := fun x => Walsh.sign (g x+h x)
  have hrow (y : V) : (𝔼 x, Walsh.sign (g x+h y+h (x+y)))=𝔼 x, b x*b y := by
    symm; apply Fintype.expect_equiv (Equiv.addRight y)
    intro x
    change Walsh.sign (g x+h x)*Walsh.sign (g y+h y)=Walsh.sign (g (x+y)+h y+h (x+y+y))
    rw [← Walsh.sign_add,ha,add_assoc x y y,TopForm.binary_add_self,add_zero]
    congr 1; abel
  unfold correlation
  rw [Finset.expect_comm]; simp only [hrow,←Finset.expect_mul,←Finset.mul_expect]
  exact mul_self_nonneg _

omit [Fintype U] in
theorem dependent_nonneg (f : U×V → 𝔽) (h0 : HasDegreeLE 1 (row f 0)) (hz : f 0=0) (i j : U)
    (h : ¬(i≠0 ∧ j≠0 ∧ i≠j)) : 0≤correlation (row f i) (row f j) (row f (i+j)) := by
  by_cases hi : i=0
  · subst i; rw [zero_add]; exact single_nonneg h0 hz
  by_cases hj : j=0
  · subst j; rw [add_zero,CubicRows.corr_symm]; exact single_nonneg h0 hz
  have he : i=j := by by_contra hn; exact h ⟨hi,hj,hn⟩
  subst j; rw [TopForm.binary_add_self,CubicRows.corr_cycle,CubicRows.corr_symm]; exact single_nonneg h0 hz

def independentSurvivor (q : U → 𝔽) (i j : U) : Prop := i≠0 ∧ j≠0 ∧ i≠j ∧ q i=q j ∧ q j=q (i+j)

theorem proper (f : U×V → 𝔽) (hf : HasDegreeLE 3 f) (hz : f 0=0) (h0 : HasDegreeLE 1 (row f 0))
    (hne : ∃ i, ¬HasDegreeLE 1 (row f i)) (q : U→𝔽) (a : V) (b : 𝔽)
    (hs : ∀ i x, f (i,x+a)=f (i,x)+q i+b)
    (allCount : (𝔼 i, 𝔼 j, TwoPoint.bit (independentSurvivor q i j)) ≤ 60/256)
    (kerCount : ∀ (L : U→ₗ[𝔽]𝔽), L≠0 → (𝔼 i, 𝔼 j, TwoPoint.bit (i∈L.ker)*TwoPoint.bit (j∈L.ker)*TwoPoint.bit (independentSurvivor q i j))≤24/256) :
    -35/256≤correlation f f f := by
  let F := row f
  obtain ⟨r,hr⟩ := hne
  have hdeg (i : U) := row_degree hf h0.succ i
  obtain ⟨u,v,huv⟩ := marker_one (hdeg r) hr
  obtain ⟨L,hL⟩ := row_marker hf u v
  have hm (i : U) : diff v (diff u (F i)) 0=L i := by simpa only [marker_zero h0 u v,add_zero] using hL i
  have hLn : L≠0 := by intro he; have hh := (hm r).symm.trans huv; simp [he] at hh
  have low {i : U} (hi : L i≠0) : ¬HasDegreeLE 1 (F i) := fun h => hi ((hm i).symm.trans (marker_zero h u v))
  have two (i j : U) (hi : L i≠0 ∨ L j≠0) : -1/4≤correlation (F i) (F j) (F (i+j)) := by
    by_cases h₁ : L i=0
    · have h₂ := hi.resolve_left (not_not.mpr h₁)
      rw [CubicRows.corr_cycle]
      have hk : L (i+j)≠0 := by simpa [map_add,h₁] using h₂
      linarith [(abs_le.mp (QuadraticCorrelation.two_nonaffine (hdeg j) (hdeg (i+j)) (low h₂) (low hk) (F i))).1]
    by_cases h₂ : L j=0
    · rw [CubicRows.corr_symm,CubicRows.corr_cycle]
      have hk : L (i+j)≠0 := by simpa [map_add,h₂] using h₁
      linarith [(abs_le.mp (QuadraticCorrelation.two_nonaffine (hdeg i) (hdeg (i+j)) (low h₁) (low hk) (F j))).1]
    linarith [(abs_le.mp (QuadraticCorrelation.two_nonaffine (hdeg i) (hdeg j) (low h₁) (low h₂) (F (i+j)))).1]
  have point (i j : U) : (-1/4)*TwoPoint.bit (independentSurvivor q i j) -
      (3/4)*(TwoPoint.bit (i∈L.ker)*TwoPoint.bit (j∈L.ker)*TwoPoint.bit (independentSurvivor q i j)) ≤ correlation (F i) (F j) (F (i+j)) := by
    by_cases hg : independentSurvivor q i j
    · by_cases hi : i∈L.ker <;> by_cases hj : j∈L.ker
      · norm_num [TwoPoint.bit,hg,hi,hj]; exact CubicRows.corr_lower ..
      · simpa [TwoPoint.bit,hg,hi,hj] using two i j (Or.inr hj)
      · simpa [TwoPoint.bit,hg,hi,hj] using two i j (Or.inl hi)
      · simpa [TwoPoint.bit,hg,hi,hj] using two i j (Or.inl hi)
    · simp [TwoPoint.bit,hg]
      by_cases hd : i≠0 ∧ j≠0 ∧ i≠j
      · have hq : ¬((q i+b)=(q j+b) ∧ (q j+b)=(q (i+j)+b)) := fun h => hg ⟨hd.1,hd.2.1,hd.2.2,add_right_cancel h.1,add_right_cancel h.2⟩
        rw [surviving_rows F (fun i => q i+b) a (fun i x => (hs i x).trans (add_assoc ..)) i j,ite_eq_right hq]
      · exact dependent_nonneg f h0 hz i j hd
  have hm' := Finset.expect_le_expect (s:=Finset.univ) fun i _ => Finset.expect_le_expect (s:=Finset.univ) fun j _ => point i j
  simp only [Finset.expect_sub_distrib,←Finset.mul_expect] at hm'
  rw [correlation_rows]; change -35/256 ≤ 𝔼 i, 𝔼 j, correlation (F i) (F j) (F (i+j))
  linarith [kerCount L hLn]

end AffineEvenCounts.CubicLinearCore
