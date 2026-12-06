module

public import CubicQuadraticAnchor
public import CubicLinearCore

/-! The fully affine residual rows with a genuine second quadratic selector. -/

@[expose] public section
open scoped BigOperators Classical
namespace AffineEvenCounts.CubicLinearWhole
open CubicEight CubicAnchor
local notation "𝔽" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module 𝔽 U] [Fintype U]
  [AddCommGroup V] [Module 𝔽 V] [Fintype V]

def coefficient (f : U×V→𝔽) (x : V) (i : U) : 𝔽 := f (i,x)-f (i,0)-f (0,x)

omit [Module 𝔽 U] [Fintype U] [Module 𝔽 V] [Fintype V] in
theorem coefficient_degree {f : U×V→𝔽} (hf : HasDegreeLE 3 f) (x : V) :
    HasDegreeLE 2 (coefficient f x) := by
  have hh := ((hf (0,x)).compHom (AddMonoidHom.inl U V)).sub_const (f (0,x))
  change HasDegreeLE 2 (fun i=>f (i,x)-f (i,0)-f (0,x))
  simpa only [diff,Function.comp_apply,AddMonoidHom.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using hh

omit [Module 𝔽 U] [Fintype U] [Module 𝔽 V] [Fintype V] in
theorem affine_row_shift {f : U×V→𝔽} (hrow : ∀ i, HasDegreeLE 1 (fun z : V=>f (i,z)))
    (x : V) (i : U) (z : V) : f (i,z+x)=f (i,z)+(coefficient f x i+f (0,x)) := by
  have hh := hrow i x z
  change f (i,z+x)-f (i,z)=f (i,0+x)-f (i,0) at hh
  rw [zero_add] at hh
  rw [sub_eq_iff_eq_add.mp hh]
  unfold coefficient
  abel

omit [Module 𝔽 U] [Fintype U] [Module 𝔽 V] [Fintype V] in
theorem coefficient_add {f : U×V→𝔽} (hrow : ∀ i, HasDegreeLE 1 (fun z : V=>f (i,z)))
    (h0 : f (0,0)=0) (x y : V) (i : U) : coefficient f (x+y) i=coefficient f x i+coefficient f y i := by
  unfold coefficient
  rw [affine_row_shift hrow y i x,affine_row_shift hrow y 0 x]
  simp only [coefficient,h0,sub_zero]
  abel

theorem coefficient_bias {f : U×V→𝔽} (hrow : ∀ i, HasDegreeLE 1 (fun z : V=>f (i,z))) (x : V) :
    bias (coefficient f x)=bias (test f (0,x)) := by
  let π := LinearMap.fst 𝔽 U V
  rw [←bias_pullback π (fun v=>⟨(v,0),rfl⟩) (coefficient f x)]
  congr 1
  funext z
  rcases z with ⟨i,w⟩
  change coefficient f x i=f (i+0,w+x)-f (i,w)-f (0,x)
  rw [add_zero,affine_row_shift hrow x i w]
  abel

omit [Module 𝔽 U] [Fintype U] [Module 𝔽 V] in
theorem double_survival {f : U×V→𝔽} (hrow : ∀ i,HasDegreeLE 1 (fun z : V=>f (i,z)))
    {q : U→𝔽} {a : V} {b : 𝔽} (ha : ∀ i z,f (i,z+a)=f (i,z)+q i+b)
    (x : V) (i j : U)
    (h : ¬(q i=q j ∧ q j=q (i+j) ∧ coefficient f x i=coefficient f x j ∧
          coefficient f x j=coefficient f x (i+j))) :
    correlation (fun z=>f (i,z)) (fun z=>f (j,z)) (fun z=>f (i+j,z))=0 := by
  have hq := surviving_rows (fun i z=>f (i,z)) (fun i=>q i+b) a (fun i z=> (ha i z).trans (add_assoc ..)) i j
  have hc := surviving_rows (fun i z=>f (i,z)) (fun i=>coefficient f x i+f (0,x)) x
    (affine_row_shift hrow x) i j
  simp only [add_left_inj] at hq hc
  by_cases hp : q i=q j ∧ q j=q (i+j)
  · have he : ¬(coefficient f x i=coefficient f x j ∧ coefficient f x j=coefficient f x (i+j)) :=
      fun hh=>h ⟨hp.1,hp.2,hh⟩
    simpa [he] using hc
  · simpa [hp] using hq

abbrev Four := Point 4

def surviving (q L : Four→𝔽) (p : Four×Four) : Prop :=
  p.1≠0 ∧ p.2≠0 ∧ p.1≠p.2 ∧ q p.1=q p.2 ∧ q p.2=q (p.1+p.2) ∧
      L p.1=L p.2 ∧ L p.2=L (p.1+p.2)

/-- The numerical input about elliptic quadratic colorings on a four-space. -/
def ColoringBound : Prop := ∀ q L : Four→𝔽,
    HasDegreeLE 2 q → q 0=0 → bias q= -1/4 → HasDegreeLE 2 L → L 0=0 → L≠0 → L≠q →
    bias L≠ -1/2 → bias (L+q)≠ -1/2 → (Finset.univ.filter (surviving q L)).card≤30

private theorem linear_rows_count (f : Four×V→𝔽) (hf0 : f 0=0) {a x : V} {q : Four→𝔽} {b : 𝔽}
    (hrow : ∀ i,HasDegreeLE 1 (fun z : V=>f (i,z)))
    (ha : ∀ i z,f (i,z+a)=f (i,z)+q i+b)
    (hcount : (Finset.univ.filter (surviving q (coefficient f x))).card≤30) :
    -30/256 ≤ correlation f f f := by
  let P := surviving q (coefficient f x)
  let R (i j : Four) := correlation (fun z=>f (i,z)) (fun z=>f (j,z)) (fun z=>f (i+j,z))
  have hpt (p : Four×Four) : -TwoPoint.bit (P p)≤R p.1 p.2 := by
    by_cases hP : P p
    · simp only [TwoPoint.bit,hP,ite_true]
      exact CubicRows.corr_lower _ _ _
    · simp only [TwoPoint.bit,hP,ite_false,neg_zero]
      by_cases hi : p.1≠0 ∧ p.2≠0 ∧ p.1≠p.2
      · exact (double_survival hrow ha x p.1 p.2 (fun h=>hP ⟨hi.1,hi.2.1,hi.2.2,h⟩)).ge
      · exact CubicLinearCore.dependent_nonneg f (hrow 0) hf0 p.1 p.2 hi
  have h := Finset.expect_le_expect (s:=Finset.univ) (fun p _=>hpt p)
  rw [Finset.expect_neg_distrib,←TwoPoint.fraction_eq_expect] at h
  have hsize : Fintype.card (Four×Four)=256 := by simp [Four,Point,Fintype.card_pi,ZMod.card]
  have hp : uniformFraction P ≤ (30:ℚ)/256 := by
    unfold uniformFraction
    rw [hsize]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcount) (by norm_num)
  have hrowE : correlation f f f=𝔼 p : Four×Four,R p.1 p.2 := by
    rw [←Finset.univ_product_univ,Finset.expect_product]
    exact CubicQuadraticCore.correlation_rows f
  rw [hrowE]
  linarith

theorem nontrivial_coefficient_of_count (hc : ColoringBound) (f : Four×V→𝔽)
    (hf : HasDegreeLE 3 f) (hf0 : f 0=0) (hrow : ∀ i,HasDegreeLE 1 (fun z : V=>f (i,z)))
    (q : Four→𝔽) (hq : HasDegreeLE 2 q) (hq0 : q 0=0) (hb : bias q= -1/4)
    (a : V) (b : 𝔽) (ha : ∀ i z,f (i,z+a)=f (i,z)+q i+b)
    (hn : ∀ p,bias (test f p)≠ -1/2)
    (hx : ∃ x,coefficient f x≠0 ∧ coefficient f x≠q) :
    -35/256 ≤ correlation f f f := by
  obtain ⟨x,hx,hnq⟩ := hx
  have hZ : f (0,0)=0 := hf0
  have ham : coefficient f a=q := by
    funext i
    have ht := ha i 0
    have h₀ := ha 0 0
    simp only [zero_add,hZ,hq0] at h₀
    simp only [zero_add] at ht
    rw [coefficient,ht,h₀]
    abel
  have hsum : coefficient f (x+a) = coefficient f x+q := by
    funext i
    rw [coefficient_add hrow hZ,ham]
    rfl
  have hC0 : coefficient f x 0=0 := by simp [coefficient,hZ]
  have hh := hc q (coefficient f x) hq hq0 hb (coefficient_degree hf x) hC0 hx hnq
    (fun h=>hn (0,x) ((coefficient_bias hrow x).symm.trans h))
    (fun h=>hn (0,x+a) ((coefficient_bias hrow (x+a)).symm.trans ((congrArg bias hsum).trans h)))
  exact (by norm_num : (-35:ℚ)/256≤ -30/256).trans (linear_rows_count f hf0 hrow ha hh)

end AffineEvenCounts.CubicLinearWhole
