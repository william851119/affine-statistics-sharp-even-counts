module

public import SymplecticPair
public import ClassicalQuarticFactor

/-! The analytic estimate for a quartic whose top is the divided square of a rank-six form. -/

@[expose] public section
namespace AffineEvenCounts.QuarticDividedSquare
open ClassicalPhases AlternatingForms AlternatingForms.BinaryExterior ValuationOne SymplecticPair
open BasicCubic hiding pair
open scoped Classical BigOperators
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

omit [Fintype V] in
theorem restrict_wedge {L : V →ₗ[𝔽] 𝔽} {b : V} (hb : L b=1) (B : Form V 2) :
    restrict ((QuarticIncidence.wedge L B).curryLeft b) L.ker=restrict B L.ker := by
  ext w
  change QuarticIncidence.wedge L B (Fin.cons b (fun i => (w i).val))=B (fun i => (w i).val)
  rw [QuarticIncidence.wedge_cons,hb,one_mul]
  have he := AlternatingMap.congr_fun (QuarticIncidence.wedge_restrict_kernel L (B.curryLeft b)) w
  change QuarticIncidence.wedge L (B.curryLeft b) (fun i => (w i).val)=0 at he
  rw [he,add_zero]

def dphase (f : V → 𝔽) (a : V) : V → 𝔽 := Complementarity.normalizedDerivative f a

def third (f : V → 𝔽) (a u v : V) : 𝔽 := cubeDiff [u,v] (dphase f a) 0

omit [Fintype V] [Module 𝔽 V] in
theorem third_eq (f : V → 𝔽) (a u v : V) : third f a u v = diff v (diff u f) a - diff v (diff u f) 0 := by
  change cubeDiff [u,v] (fun x => diff a f x-f a) 0=_
  rw [cubeDiff_sub_const]; change diff v (diff u (diff a f)) 0=_
  rw [diff_comm u a,diff_comm v a]; simp [diff]

omit [Fintype V] in
theorem derivative_top {f : V → 𝔽} (hf : HasDegreeLE 4 f) {B : Form V 2} (he : bitForm hf=dividedSquare B) (a : V) :
    bitForm ((hf a).sub_const (f a)) = QuarticIncidence.wedge (pairCovector B a) B := by
  rw [bitForm_norm_deriv (m:=1) hf a,he,dividedSquare_curryLeft]

omit [Fintype V] in
theorem slice_polars {P : V → 𝔽} {B : Form V 2} (hP : HasDegreeLE 3 P) {L : V →ₗ[𝔽] 𝔽}
    (he : bitForm hP=QuarticIncidence.wedge L B) {b : V} (hb : L b=1) :
    ∃ (_ : HasDegreeLE 2 (zeroSlice P L)) (hq : HasDegreeLE 2 (gap P L b)), bitForm hq=restrict B L.ker := by
  have hh : HasDegreeLE 2 (zeroSlice P L) := (bitForm_zero_iff (hP.compHom L.ker.subtype.toAddMonoidHom)).mp
    ((bitForm_restrict (m:=1) hP _).trans (he ▸ QuarticIncidence.wedge_restrict_kernel L B))
  let hq := ((hP b).sub_const (P b)).compHom L.ker.subtype.toAddMonoidHom
  refine ⟨hh,hq,?_⟩
  exact (bitForm_restrict (m:=0) ((hP b).sub_const (P b)) L.ker).trans
    ((congrArg (restrict · L.ker) (bitForm_norm_deriv (m:=0) hP b)).trans (he ▸ restrict_wedge hb B))

omit [Fintype V] in
theorem polars_eq_of_affine {P : V → 𝔽} {L : V →ₗ[𝔽] 𝔽} {b : V} (hH : HasDegreeLE 2 (zeroSlice P L))
    (hq : HasDegreeLE 2 (gap P L b)) (hs : HasDegreeLE 1 (BasicCubic.oneSlice P L b)) : bitForm hH=bitForm hq := by
  apply (bitForm_eq_iff _ _).mpr
  have heq : (fun x => zeroSlice P L x-gap P L b x)=BasicCubic.oneSlice P L b := by
    simp only [SmallSupport.sub_bitSpace]; exact (ClassicalQuarticFactor.oneSlice_eq _ _ _).symm
  rw [heq]; exact hs

def bad (f : V → 𝔽) (a : V) : Prop := cubeBias 2 (dphase f a) < -3/32

theorem bad_imp {f : V → 𝔽} (hf : HasDegreeLE 4 f) (hz : f 0=0) {B : Form V 2} (he : bitForm hf=dividedSquare B)
    (hr : codim (radical B)=6) (a : V) :
    -11/64 ≤ cubeBias 2 (dphase f a) ∧ (bad f a → a∉radical B ∧
      ∀ u v : V, u∈orth B a → v∈orth B a → third f a u v=pair B u v) := by
  let P := dphase f a
  let L := pairCovector B a
  have hp : HasDegreeLE 3 P := (hf a).sub_const (f a)
  have hP0 : P 0=0 := by simp [P,dphase,Complementarity.normalizedDerivative,hz]
  have hF : bitForm hp=QuarticIncidence.wedge L B := derivative_top hf he a
  by_cases ha : a∈radical B
  · have hL : L=0 := LinearMap.ext ((mem_rad B).mp ha)
    have h₂ : HasDegreeLE 2 P := (bitForm_zero_iff hp).mp (by rw [hF,hL]; exact (QuarticIncidence.wedgeFamily B).map_zero)
    have hnon : 0≤cubeBias 2 P := (quadratic_cubeBias h₂ ▸ (dyadic_pos _).le)
    constructor
    · change -11/64≤cubeBias 2 P; linarith
    · intro h; change cubeBias 2 P < -3/32 at h; linarith
  obtain ⟨b,hb⟩ := exists_eval_one (covector_ne ha)
  obtain ⟨hH,hq,hB⟩ := slice_polars hp hF hb
  have rank := rank_orth B hb
  change codim (radical (restrict B L.ker))+2=codim (radical B) at rank
  have hrq : codim (radical (bitForm hq))=4 := by rw [hB]; omega
  by_cases hs : HasDegreeLE 1 (BasicCubic.oneSlice P L b)
  · refine ⟨split_zero hP0 hb hH hq hrq hs,fun _ => ⟨ha,?_⟩⟩
    intro u v hu hv
    let u' : L.ker := ⟨u,hu⟩
    let v' : L.ker := ⟨v,hv⟩
    have top := (polars_eq_of_affine hH hq hs).trans hB
    let t : Fin 2 → L.ker := Fin.cons u' (fun _ => v')
    have hval := AlternatingMap.congr_fun top t
    rw [bitForm_apply] at hval
    have heval := HyperplaneRows.cube_comp L.ker.subtype P t
    change cubeDiff (List.ofFn t) (fun x => P (L.ker.subtype x)) 0=_ at hval
    rw [←heval] at hval
    have hl : List.ofFn (fun i => L.ker.subtype (t i))=[u,v] := by rw [List.ofFn_succ,List.ofFn_succ]; rfl
    rw [hl] at hval
    exact hval.trans (pair_apply B (fun i => (t i).val))
  · have hg := split_nonzero hP0 hb hH hq hs
    constructor
    · change -11/64≤cubeBias 2 P; linarith
    · intro h; change cubeBias 2 P < -3/32 at h; linarith

omit [Fintype V] in
theorem double_top (B : Form V 2) {u v : V} (huv : pair B u v=1) :
    restrict (((dividedSquare B).curryLeft u).curryLeft v) (perp B u v)=restrict B (perp B u v) := by
  ext p
  let z := fun i => (p i).val
  change pfaffianValue B (Fin.cons u (Fin.cons v z))=B z
  rw [pair_apply B z]
  change pair B u v*pair B (z 0) (z 1)+pair B u (z 0)*pair B v (z 1)+pair B u (z 1)*pair B v (z 0)=_
  have hz (i : Fin 2) : pair B u (z i)=0 := ((mem_perp _ _ _ _).mp (p i).property).1
  simp [huv,hz]

theorem third_mass {f : V → 𝔽} (hf : HasDegreeLE 4 f) {B : Form V 2} (he : bitForm hf=dividedSquare B)
    (hr : codim (radical B)=6) {u v : V} (huv : pair B u v=1) :
    (𝔼 x : perp B u v, TwoPoint.bit (third f x.val u v=1)) ≤ 5/8 := by
  let W := perp B u v
  let Q := diff v (diff u f)
  let g := fun x : W => Q x.val - Q 0
  let hq := (hf u) v
  have hg : HasDegreeLE 2 g := (hq.sub_const _).compHom W.subtype.toAddMonoidHom
  have hgF : bitForm hg=restrict B W := by
    calc
      _ = restrict (bitForm (hq.sub_const (Q 0))) W := bitForm_restrict (m:=0) _ W
      _ = restrict (bitForm hq) W := congrArg (restrict · W) (ClassicalQuarticFactor.form_sub_const (r:=0) _ _)
      _ = restrict (((bitForm hf).curryLeft u).curryLeft v) W := by rw [bitForm_curry,bitForm_curry]
      _ = _ := he ▸ double_top B huv
  have hR := rank_perp B huv
  have h4 : codim (radical (bitForm hg))=4 := by rw [hgF]; change codim (radical (restrict B (perp B u v)))=4; omega
  have hs := gauss_square_le hg (sub_self _)
  rw [h4,show dyadic 4=1/16 by norm_num [dyadic]] at hs
  have hl : -1/4≤signMean g := by nlinarith
  simp only [signMean,BasicCubic.sign_bit,Finset.expect_sub_distrib,Fintype.expect_const,←Finset.mul_expect] at hl
  change (𝔼 x : W, TwoPoint.bit (third f x.val u v=1)) ≤ 5/8
  simp only [third_eq]; change (𝔼 x : W, TwoPoint.bit (g x=1))≤5/8; linarith

noncomputable def witness (B : Form V 2) (f : V → 𝔽) (a u v : V) : ℚ :=
  TwoPoint.bit (bad f a)*TwoPoint.bit (u∈orth B a)*TwoPoint.bit (v∈orth B a)*TwoPoint.bit (pair B u v=1)

theorem fixed_direction {f : V → 𝔽} (hf : HasDegreeLE 4 f) (hz : f 0=0) {B : Form V 2} (he : bitForm hf=dividedSquare B)
    (hr : codim (radical B)=6) (a : V) : (𝔼 u, 𝔼 v, witness B f a u v)= (15/128)*TwoPoint.bit (bad f a) := by
  by_cases hb : bad f a
  · have hp := orthogonal_pairs B hr ((bad_imp hf hz he hr a).2 hb).1
    simpa only [witness,TwoPoint.bit,ite_eq_left hb,one_mul,mul_one] using hp
  · simp [witness,TwoPoint.bit,hb]

theorem fixed_pair {f : V → 𝔽} (hf : HasDegreeLE 4 f) (hz : f 0=0) {B : Form V 2} (he : bitForm hf=dividedSquare B)
    (hr : codim (radical B)=6) (u v : V) : (𝔼 a, witness B f a u v)≤(5/32)*TwoPoint.bit (pair B u v=1) := by
  by_cases huv : pair B u v=1
  · let W := perp B u v
    have hdom (a : V) : witness B f a u v ≤ TwoPoint.bit (a∈W)*TwoPoint.bit (third f a u v=1) := by
      by_cases hb : bad f a
      · by_cases h₁ : u∈orth B a <;> by_cases h₂ : v∈orth B a
        · have hw : a∈W := (mem_perp B u v a).mpr ⟨(pair_comm B u a).trans h₁,(pair_comm B v a).trans h₂⟩
          have h₃ := ((bad_imp hf hz he hr a).2 hb).2 u v h₁ h₂
          simp [witness,TwoPoint.bit,hb,h₁,h₂,hw,huv,h₃]
        all_goals simp [witness,TwoPoint.bit,hb,h₁,h₂]; positivity
      · simp [witness,TwoPoint.bit,hb]; positivity
    have htot := Finset.expect_le_expect (s:=Finset.univ) (fun a _ => hdom a)
    rw [expect_on,show dyadic (codim W)=1/4 by rw [show codim W=2 from codim_perp B huv]; norm_num [dyadic]] at htot
    rw [show TwoPoint.bit (pair B u v=1)=1 by simp [TwoPoint.bit,huv],mul_one]
    linarith [third_mass hf he hr huv]
  · simp [witness,TwoPoint.bit,huv]

theorem bad_density {f : V → 𝔽} (hf : HasDegreeLE 4 f) (hz : f 0=0) {B : Form V 2} (he : bitForm hf=dividedSquare B)
    (hr : codim (radical B)=6) : (𝔼 a, TwoPoint.bit (bad f a))≤2/3 := by
  let w := witness B f
  have ht : (𝔼 a, 𝔼 u, 𝔼 v, w a u v)=(𝔼 u, 𝔼 v, 𝔼 a, w a u v) := by
    rw [Finset.expect_comm]; apply Finset.expect_congr rfl; intro u _; apply Finset.expect_comm
  have h1 : (𝔼 a, 𝔼 u, 𝔼 v, w a u v)=(15/128)*(𝔼 a, TwoPoint.bit (bad f a)) := by
    simp only [w,fixed_direction hf hz he hr,←Finset.mul_expect]
  have h2 : (𝔼 u, 𝔼 v, 𝔼 a, w a u v) ≤ 𝔼 u, 𝔼 v, (5/32)*TwoPoint.bit (pair B u v=1) :=
    Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun v _ => fixed_pair hf hz he hr u v
  simp only [←Finset.mul_expect,pair_density,hr] at h2
  rw [←ht,h1] at h2
  norm_num [dyadic] at h2; linarith

theorem lower {f : V → 𝔽} (hf : HasDegreeLE 4 f) (hz : f 0=0) {B : Form V 2} (he : bitForm hf=dividedSquare B)
    (hr : codim (radical B)=6) : -4795/32768 ≤ cubeBias 3 f := by
  have hrow (a : V) : -3/32 - 5/64*TwoPoint.bit (bad f a) ≤ cubeBias 2 (dphase f a) := by
    by_cases h : bad f a
    · simp only [TwoPoint.bit,ite_eq_left h,mul_one]; linarith [(bad_imp hf hz he hr a).1]
    · simp only [TwoPoint.bit,ite_eq_right h,mul_zero,sub_zero]; exact le_of_not_gt h
  have hm := Finset.expect_le_expect (s:=Finset.univ) (fun a _ => hrow a)
  simp only [Finset.expect_sub_distrib,Fintype.expect_const,←Finset.mul_expect] at hm
  have eq : cubeBias 3 f=𝔼 a, cubeBias 2 (dphase f a) := by
    rw [cubeBias,hitFraction_succ 2,Finset.mul_expect,← Fintype.expect_const (ι:=V) (1:ℚ),←Finset.expect_sub_distrib]
    apply Finset.expect_congr rfl; intro a _
    change 1-2*hitFraction 2 (diff a f)=1-2*hitFraction 2 (fun x => diff a f x-f a); rw [hitFraction_sub_const 1]
  rw [eq]; linarith [bad_density hf hz he hr]

end AffineEvenCounts.QuarticDividedSquare
