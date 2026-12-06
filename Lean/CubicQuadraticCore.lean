module

public import CubicAnchor
public import SymplecticPair
public import QuadraticCorrelation

/-! The nonzero quadratic core after a negative rank-four derivative. -/

@[expose] public section
namespace AffineEvenCounts.CubicQuadraticCore
open CubicEight CubicAnchor ClassicalPhases CommonCubic ValuationOne AlternatingForms
open scoped BigOperators Classical
local notation "𝔽" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module 𝔽 U] [Fintype U] [AddCommGroup V] [Module 𝔽 V] [Fintype V]

omit [Module 𝔽 V] [Fintype V] in
theorem constant_affine {f g h : V → 𝔽} {b : 𝔽} (hc : ∀ x y, f x+g y+h (x+y)=b) :
    HasDegreeLE 1 f ∧ HasDegreeLE 1 g ∧ HasDegreeLE 1 h := by
  have h0 (x y : V) : h (x+y)-h x=h y-h 0 := by
    have h₁ := hc x y; have h₂ := hc 0 0; have h₃ := hc x 0; have h₄ := hc 0 y
    simp only [zero_add,add_zero] at h₂ h₃ h₄
    calc
      _ = (f x+g y+h (x+y)) + (f 0+g 0+h 0) - (f x+g 0+h x) - (f 0+g y+h y) + (h y-h 0) := by abel
      _ = _ := by rw [h₁,h₂,h₃,h₄]; abel
  have hh : HasDegreeLE 1 h := by intro a x; change h (x+a)-h x = h (0+a)-h 0; rw [zero_add,h0]
  have hed (x : V) : f x = (b-g 0)-h x := by
    have e := hc x 0; rw [add_zero] at e; rw [←e]; abel
  have heg (x : V) : g x = (b-f 0)-h x := by
    have e := hc 0 x; rw [zero_add] at e; rw [←e]; abel
  exact ⟨(funext hed) ▸ bit_degree_sub (HasDegreeLE.const _ _) hh,(funext heg) ▸ bit_degree_sub (HasDegreeLE.const _ _) hh,hh⟩

def row (f : U×V→𝔽) (i : U) (x : V) := f (i,x)

omit [Fintype U] [Fintype V] [Module 𝔽 U] [Module 𝔽 V] in
theorem row_degree {f : U×V→𝔽} (hf : HasDegreeLE 3 f) (h₀ : HasDegreeLE 2 (row f 0)) (i : U) :
    HasDegreeLE 2 (row f i) := by
  have h := (hf (i,0)).compHom (AddMonoidHom.inr U V)
  have hh : HasDegreeLE 2 (fun x => row f i x - row f 0 x) := by simpa [row,diff] using h
  simpa using hh.add h₀

omit [Fintype U] [Fintype V] [Module 𝔽 V] in
theorem row_marker {f : U×V→𝔽} (hf : HasDegreeLE 3 f) (x y : V) :
    ∃ L : U →ₗ[𝔽] 𝔽, ∀ i : U, diff y (diff x (row f i)) 0=L i+diff y (diff x (row f 0)) 0 := by
  let g := fun i : U => diff y (diff x (row f i)) 0
  have hg : HasDegreeLE 1 g := by
    have h := ((hf (0,x)) (0,y)).compHom (AddMonoidHom.inl U V)
    simpa [g,row,diff] using h
  exact ⟨SmallSupport.linearPart g hg,fun i => (sub_add_cancel _ _).symm⟩

omit [Fintype V] in
theorem marker_one {g : V → 𝔽} (hg : HasDegreeLE 2 g) (hng : ¬HasDegreeLE 1 g) :
    ∃ x y, diff y (diff x g) 0=1 := by
  have hn : bitForm hg≠0 := fun h => hng ((bitForm_zero_iff hg).mp h)
  obtain ⟨v,hv⟩ : ∃ v, bitForm hg v≠0 := by by_contra! h; exact hn (AlternatingMap.ext h)
  refine ⟨v 0,v 1,?_⟩
  have h : bitForm hg v=1 := ((show ∀ b : 𝔽,b=0 ∨ b=1 by decide) _).resolve_left hv
  rw [bitForm_apply,List.ofFn_succ,List.ofFn_succ] at h; exact h

omit [Module 𝔽 V] [Fintype V] in
theorem marker_zero {g : V → 𝔽} (hg : HasDegreeLE 1 g) (x y : V) : diff y (diff x g) 0=0 :=
  hasDegreeLE_iff_cubeDiff.mp hg [x,y] rfl 0

theorem kernel_survival (q : U→𝔽) (L : U→ₗ[𝔽]𝔽) :
    1/16 ≤ 𝔼 i, 𝔼 j, TwoPoint.bit (i∈L.ker)*TwoPoint.bit (j∈L.ker)*TwoPoint.bit (q i=q j ∧ q j=q (i+j)) := by
  simp_rw [mul_assoc,←Finset.mul_expect,SymplecticPair.expect_on]
  rw [←Finset.mul_expect]
  have hh := survival_probability (fun i : L.ker => q i.val)
  change (1:ℚ)/16 ≤ dyadic (codim L.ker)*(dyadic (codim L.ker)*(𝔼 i : L.ker, 𝔼 j : L.ker, TwoPoint.bit (q i.val=q j.val ∧ q j.val=q (i+j).val)))
  rw [hh]
  have hK : codim L.ker≤1 := by
    unfold codim; rw [L.quotKerEquivRange.finrank_eq]; simpa using (Submodule.finrank_le L.range)
  have hr : codim L.ker=0 ∨ codim L.ker=1 := by omega
  rcases hr with hr|hr <;> rw [hr] <;> norm_num [dyadic] <;> nlinarith [sq_nonneg (bias (fun i : L.ker => q i.val))]

omit [Module 𝔽 U] [Module 𝔽 V] in
theorem correlation_rows (f : U×V → 𝔽) : correlation f f f=𝔼 i, 𝔼 j, correlation (row f i) (row f j) (row f (i+j)) := by
  have hp (A : U×V → ℚ) : (𝔼 v,A v)=𝔼 i, 𝔼 x,A (i,x) := by
    rw [← Finset.univ_product_univ,Finset.expect_product]
  unfold correlation; simp_rw [hp]
  apply Finset.expect_congr rfl; intro i _; rw [Finset.expect_comm]; rfl

theorem quadratic_core (f : U×V → 𝔽) (hf : HasDegreeLE 3 f) (h0 : HasDegreeLE 2 (row f 0))
    (hn : ¬HasDegreeLE 1 (row f 0)) (q : U→𝔽) (a : V) (hs : ∀ i x, f (i,x+a)=f (i,x)+q i)
    (hb : (bias q)^2=1/16) :
    -35/256 ≤ correlation f f f := by
  let F := row f
  have hdeg (i : U) := row_degree hf h0 i
  obtain ⟨u,v,huv⟩ := marker_one h0 hn
  obtain ⟨L,hL⟩ := row_marker hf u v
  have hm (i : U) : diff v (diff u (F i)) 0=L i+1 := (hL i).trans (congrArg (fun x => L i+x) huv)
  let S := fun i j : U => q i=q j ∧ q j=q (i+j)
  have noall (i j : U) : ¬ (HasDegreeLE 1 (F i) ∧ HasDegreeLE 1 (F j) ∧ HasDegreeLE 1 (F (i+j))) := by
    rintro ⟨h₁,h₂,h₃⟩
    have H₁ := marker_zero h₁ u v; have H₂ := marker_zero h₂ u v; have H₃ := marker_zero h₃ u v
    rw [hm] at H₁ H₂ H₃; rw [map_add] at H₃
    exact (show ∀ x y : 𝔽, x+1=0 → y+1=0 → x+y+1≠0 by decide) _ _ H₁ H₂ H₃
  have bound (i j : U) : -1/2≤correlation (F i) (F j) (F (i+j)) := by
    rcases dichotomy (hdeg i).succ (bit_degree_sub (hdeg j) (hdeg i)) (bit_degree_sub (hdeg (i+j)) (hdeg i)) with h|⟨_,h⟩
    · linarith [(abs_le.mp h).1]
    · exact ((noall i j) (constant_affine h)).elim
  have low (i : U) (hi : i∈L.ker) : ¬ HasDegreeLE 1 (F i) := by
    intro h; have he := marker_zero h u v; rw [hm,show L i=0 from hi] at he; simp at he
  have point (i j : U) : (-1/2)*TwoPoint.bit (S i j) + (1/4)*(TwoPoint.bit (i∈L.ker)*TwoPoint.bit (j∈L.ker)*TwoPoint.bit (S i j)) ≤
      correlation (F i) (F j) (F (i+j)) := by
    by_cases hh : S i j
    · by_cases hi : i∈L.ker <;> by_cases hj : j∈L.ker
      · have h := (abs_le.mp (QuadraticCorrelation.two_nonaffine (hdeg i) (hdeg j) (low i hi) (low j hj) (F (i+j)))).1
        norm_num [TwoPoint.bit,hh,hi,hj]; linarith
      all_goals simpa [TwoPoint.bit,hh,hi,hj] using bound i j
    · rw [surviving_rows F q a hs i j,ite_eq_right hh]; simp [TwoPoint.bit,hh]
  have t := Finset.expect_le_expect (s:=Finset.univ) fun i _ => Finset.expect_le_expect (s:=Finset.univ) fun j _ => point i j
  simp only [Finset.expect_add_distrib,← Finset.mul_expect,S,survival_probability,hb] at t
  rw [correlation_rows]; exact (by linarith [kernel_survival q L] : -35/256 ≤ 𝔼 i, 𝔼 j, correlation (F i) (F j) (F (i+j)))

end AffineEvenCounts.CubicQuadraticCore
