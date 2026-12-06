module

public import QuarticIncidence
public import ExteriorDimension
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Tactic.FinCases

/-! Exterior linear algebra for the small essential dimensions of cubic and
quartic forms. -/

@[expose] public section
open scoped BigOperators
namespace AffineEvenCounts.AlternatingForms.BinaryExterior
open QuarticIncidence
local notation "𝔽" => ZMod 2
variable {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]

def oneForm (l : Module.Dual 𝔽 V) : Form V 1 := AlternatingMap.ofSubsingleton _ _ _ (0 : Fin 1) l

def linearOf (F : Form V 1) : Module.Dual 𝔽 V := (AlternatingMap.ofSubsingleton _ _ _ (0 : Fin 1)).symm F

theorem pair_as_wedge {l : Module.Dual 𝔽 V} {a : V} (h : l a=1) {n : ℕ} {F : Form V (n+1)}
    (hw : wedge l F=0) : F=wedge l (F.curryLeft a) := by
  ext v
  have hh := AlternatingMap.congr_fun hw (Fin.cons a v)
  rw [wedge_cons,h,one_mul] at hh
  exact (eq_neg_of_add_eq_zero_left hh).trans (CharTwo.neg_eq _)

theorem wedge_pullback {n : ℕ} (l : Module.Dual 𝔽 V) (F : Form V n) (π : W →ₗ[𝔽] V) :
    (wedge l F).compLinearMap π = wedge (l.comp π) (F.compLinearMap π) := by
  ext v
  simp only [AlternatingMap.compLinearMap_apply,wedge_apply,LinearMap.comp_apply]
  rfl

theorem curry_wedge {n : ℕ} (l : Module.Dual 𝔽 V) (F : Form V (n+1)) (a : V) :
    (wedge l F).curryLeft a = l a • F + wedge l (F.curryLeft a) := by
  ext v
  exact wedge_cons l F a v

theorem wedge_zero_right {n : ℕ} (l : Module.Dual 𝔽 V) : wedge l (0 : Form V n)=0 := by
  ext v
  simp [wedge_apply]

theorem wedge_add_right {n : ℕ} (l : Module.Dual 𝔽 V) (F G : Form V n) :
    wedge l (F+G)=wedge l F+wedge l G := by
  ext v
  simp [wedge_apply,mul_add,Finset.sum_add_distrib]

theorem exists_eval_one {l : Module.Dual 𝔽 V} (hl : l≠0) : ∃ a, l a=1 := by
  by_contra! h
  apply hl
  ext a
  have hh : ∀ s : 𝔽, s=0 ∨ s=1 := by decide
  exact (hh _).resolve_right (h a)

variable [FiniteDimensional 𝔽 V]

theorem wedge_eq_zero_of_restrict {n : ℕ} (l : Module.Dual 𝔽 V) (F : Form V (n+1))
    (h : restrict F l.ker=0) : wedge l F=0 := by
  by_cases hl : l=0
  · exact hl ▸ (wedgeFamily F).map_zero
  obtain ⟨a,ha⟩ := exists_eval_one hl
  apply eq_zero_of_restrict_contract (sup_span_top_of_codim_one (codim_ker_of_ne_zero hl)
    (show a∉l.ker by simpa only [LinearMap.mem_ker,ha] using one_ne_zero)) _ (wedge_restrict_kernel l F)
  ext v
  change wedge l F (Fin.cons a (fun i => (v i).val))=0
  have he := AlternatingMap.congr_fun h v
  change F (fun i => (v i).val)=0 at he
  rw [wedge_cons,he,mul_zero,zero_add,wedge_apply]
  simp only [show ∀ i,l (v i).val=0 from fun i=> (v i).property,zero_mul,Finset.sum_const_zero]

theorem wedge_twice {n : ℕ} (l : Module.Dual 𝔽 V) (F : Form V n) :
    wedge l (wedge l F)=0 := wedge_eq_zero_of_restrict l _ (wedge_restrict_kernel l F)

omit [FiniteDimensional 𝔽 V] in
theorem wedge_add_left {n : ℕ} (l m : Module.Dual 𝔽 V) (F : Form V n) :
    wedge (l+m) F=wedge l F+wedge m F := (wedgeFamily F).map_add l m

theorem wedge_comm {n : ℕ} (l m : Module.Dual 𝔽 V) (F : Form V n) :
    wedge l (wedge m F)=wedge m (wedge l F) := by
  have h := wedge_twice (l+m) F
  rw [wedge_add_left,wedge_add_left,wedge_add_right,wedge_add_right,wedge_twice,wedge_twice,
    zero_add,add_zero] at h
  ext v
  have hv := AlternatingMap.congr_fun h v
  exact (eq_neg_of_add_eq_zero_left hv).trans (CharTwo.neg_eq _)

omit [FiniteDimensional 𝔽 V] in
theorem codim_ker_le_one (l : Module.Dual 𝔽 V) : codim l.ker≤1 := by
  unfold codim
  rw [l.quotKerEquivRange.finrank_eq]
  simpa using Submodule.finrank_le l.range

theorem codim_radical_wedge {n : ℕ} (l : Module.Dual 𝔽 V) (F : Form V (n+1)) :
    codim (radical (wedge l F)) ≤ codim (radical F)+1 := by
  have h : radical F ⊓ l.ker ≤ radical (wedge l F) := by
    intro a ha
    rw [wedge_radical_iff _ (show l a=0 from ha.2),mem_radical.mp ha.1,wedge_zero_right]
  have := codim_antitone h
  have := codim_dimension_formula (radical F) l.ker
  have := codim_ker_le_one l
  omega

omit [FiniteDimensional 𝔽 V] in
theorem rank_one_form (F : Form V 1) : codim (radical F) ≤ 1 := by
  have he : radical F = (linearOf F).ker := by
    ext a
    change F.curryLeft a=0 ↔ linearOf F a=0
    constructor
    · intro h
      have hh := AlternatingMap.congr_fun h Fin.elim0
      change F (Fin.cons a Fin.elim0)=0 at hh
      change F (fun _ => a)=0
      convert hh using 2
      funext i
      fin_cases i
      rfl
    · intro h
      ext v
      change F (Fin.cons a v)=0
      change F (fun _ => a)=0 at h
      convert h using 2
      funext i
      fin_cases i
      rfl
  rw [he]
  exact codim_ker_le_one _

theorem injective_wedgeFamily_of_rank_four {F : Form V 2} (hf : 4≤codim (radical F)) :
    Function.Injective (wedgeFamily F) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro l hl
  change l=0
  by_contra hn
  obtain ⟨a,ha⟩ := exists_eval_one hn
  have he := pair_as_wedge ha (show wedge l F=0 from hl)
  have h := codim_radical_wedge l (F.curryLeft a)
  rw [←he] at h
  have := rank_one_form (F.curryLeft a)
  omega

omit [FiniteDimensional 𝔽 V] in
def projection (l : Module.Dual 𝔽 V) {a : V} (ha : l a=1) : V →ₗ[𝔽] l.ker :=
  (LinearMap.id - l.smulRight a).codRestrict l.ker (by
    intro v
    change l (v-l v • a)=0
    simp [ha])

omit [FiniteDimensional 𝔽 V] in
theorem projection_apply (l : Module.Dual 𝔽 V) {a : V} (ha : l a=1) (v : V) :
    (projection l ha v).val = v-l v • a := rfl

omit [FiniteDimensional 𝔽 V] in
theorem projection_inclusion (l : Module.Dual 𝔽 V) {a : V} (ha : l a=1) (v : l.ker) :
    projection l ha v.val=v := by
  apply Subtype.ext
  rw [projection_apply,show l v.val=0 from v.property,zero_smul,sub_zero]

omit [FiniteDimensional 𝔽 V] in
theorem pullback_projection {n : ℕ} (F : Form V (n+1)) (l : Module.Dual 𝔽 V) {a : V}
    (ha : l a=1) (h : a∈radical F) : F=(restrict F l.ker).compLinearMap (projection l ha) := by
  ext v
  apply apply_eq_of_sub_mem_radical
  intro i
  change v i-(projection l ha (v i)).val∈radical F
  rw [projection_apply,sub_sub_cancel]
  exact (radical F).smul_mem _ h

theorem codim_contract_lt {n : ℕ} (F : Form V (n+2)) {a : V} (h : F.curryLeft a≠0) :
    codim (radical (F.curryLeft a)) < codim (radical F) := by
  have hm := Submodule.finrank_mono (sup_span_le_contract F a)
  rw [Submodule.finrank_sup_span_singleton (show a∉radical F from h)] at hm
  have := codim_add_finrank (radical F)
  have := codim_add_finrank (radical (F.curryLeft a))
  omega

private theorem factor_five_coordinates (G : Form V 3) (hV : Module.finrank 𝔽 V=5)
    (hG : codim (radical G)=5) : ∃ l : Module.Dual 𝔽 V, l≠0 ∧ wedge l G=0 := by
  classical
  by_cases hsimple : ∃ a : V, IsSimple (G.curryLeft a)
  · obtain ⟨a,ha⟩ := hsimple
    obtain ⟨l,hl,_,hw⟩ := basic_factor_at_simple G hG ha
    exact ⟨l,hl,hw⟩
  have ⟨a,ha⟩ : ∃ a, G.curryLeft a≠0 := by
    by_contra! hz
    have he := eq_zero_of_curryLeft hz
    subst G
    have ht : radical (0:Form V 3)=⊤ := by simp [radical]
    rw [ht] at hG
    have hc := codim_add_finrank (⊤ : Submodule 𝔽 V)
    rw [finrank_top] at hc
    omega
  let B := G.curryLeft a
  have hB : codim (radical B)=4 := by
    have h₁ := order_le_codim_radical B ha
    have h₂ := no_one_extra_dimension (F:=B)
    have h₃ := codim_contract_lt G ha
    have h₄ : codim (radical B)≠2 := fun h=> hsimple ⟨a,ha,h⟩
    change codim (radical B)<codim (radical G) at h₃
    omega
  obtain ⟨x,hx⟩ := Module.Projective.exists_dual_eq_one 𝔽 (show a≠0 by
    intro hz; apply ha; rw [hz,map_zero])
  have hxn : x≠0 := fun hz=> by simp [hz] at hx
  let Y := x.ker
  let p := projection x hx
  let B₀ := restrict B Y
  have hp : Function.Surjective p := fun y=> ⟨y.val,projection_inclusion x hx y⟩
  have he := pullback_projection B x hx (G.curryLeft_same a)
  have hB₀ : codim (radical B₀)=4 := by
    rw [←codim_radical_pullback B₀ p hp,←he,hB]
  have hY : Module.finrank 𝔽 Y=4 := by
    have h := codim_add_finrank Y
    have hc : codim Y=1 := codim_ker_of_ne_zero hxn
    omega
  have hd : Module.finrank 𝔽 (Module.Dual 𝔽 Y)=Module.finrank 𝔽 (Form Y 3) := by
    rw [Subspace.dual_finrank_eq,finrank_forms,hY]; decide
  have fin : FiniteDimensional 𝔽 (Form Y 3) :=
    Module.Finite.of_injective exteriorPower.alternatingMapLinearEquiv.toLinearMap (LinearEquiv.injective _)
  obtain ⟨η,hη⟩ := (LinearEquiv.ofInjectiveOfFinrankEq (wedgeFamily B₀)
    (injective_wedgeFamily_of_rank_four hB₀.ge) hd).surjective (restrict G Y)
  change wedge η B₀=restrict G Y at hη
  let t := x + η.comp p
  have hpa : p a=0 := by
    apply Subtype.ext
    change a-x a • a=0
    rw [hx,one_smul,sub_self]
  have ht : t a=1 := by simp [t,hx,hpa]
  have htY : t.comp Y.subtype=η := by
    ext y
    change x y.val+η (p y.val)=η y
    rw [show x y.val=0 from y.property,show p y.val=y from projection_inclusion x hx y,zero_add]
  have hGY : restrict (wedge t B) Y = restrict G Y := by
    change (wedge t B).compLinearMap Y.subtype=restrict G Y
    rw [wedge_pullback,htY]
    exact hη
  have hGa : (wedge t B).curryLeft a=G.curryLeft a := by
    rw [curry_wedge,ht,one_smul,show B.curryLeft a=0 from G.curryLeft_same a,wedge_zero_right,add_zero]
  have hGt : G=wedge t B := by
    apply sub_eq_zero.mp
    apply eq_zero_of_restrict_contract (sup_span_top_of_codim_one (codim_ker_of_ne_zero hxn)
      (show a ∉ Y by simpa only [Y,LinearMap.mem_ker,hx] using one_ne_zero))
    · ext v
      exact sub_eq_zero.mpr (AlternatingMap.congr_fun hGY v).symm
    · ext v
      exact sub_eq_zero.mpr (AlternatingMap.congr_fun hGa (fun i=> (v i).val)).symm
  exact ⟨t,fun hz=>by simp [hz] at ht,hGt ▸ wedge_twice t B⟩

/-- Every binary alternating cubic in exactly five essential variables has
a linear factor. -/
theorem basic_factor (G : Form V 3) (h : codim (radical G)=5) :
    ∃ t : Module.Dual 𝔽 V, t≠0 ∧ wedge t G=0 := by
  obtain ⟨π,G₀,hs,_,he,_⟩ := essential_model G h
  have h₀ : codim (radical G₀)=5 := by rw [←codim_radical_pullback G₀ π hs,←he,h]
  obtain ⟨l,hl,hw⟩ := factor_five_coordinates G₀ (Module.finrank_fin_fun 𝔽) h₀
  refine ⟨l.comp π,fun hz=> hl (LinearMap.ext fun w=> ?_),?_⟩
  · obtain ⟨z,rfl⟩ := hs w
    exact LinearMap.congr_fun hz z
  · rw [he,←wedge_pullback,hw]
    rfl

theorem codim_radical_zero (n : ℕ) : codim (radical (0:Form V (n+1)))=0 := by
  have ht : radical (0:Form V (n+1))=⊤ := by simp [radical]
  have hh := codim_add_finrank (⊤ : Submodule 𝔽 V)
  rw [ht]
  rw [finrank_top] at hh
  omega

omit [FiniteDimensional 𝔽 V] in
theorem codim_contract_of_factor_zero {n : ℕ} {G : Form V (n+3)} {t : Module.Dual 𝔽 V}
    (ht : t≠0) (hw : wedge t G=0) {a : V} (ha : t a=0) :
    ∃ B : Form V (n+1), G.curryLeft a=wedge t B := by
  obtain ⟨b,hb⟩ := exists_eval_one ht
  refine ⟨(G.curryLeft b).curryLeft a,?_⟩
  calc G.curryLeft a = (wedge t (G.curryLeft b)).curryLeft a :=
          congrArg (fun F : Form V (n+3)=>F.curryLeft a) (pair_as_wedge hb hw)
       _ = _ := by rw [curry_wedge,ha,zero_smul,zero_add]

theorem basic_zero_side {G : Form V 3} {t : Module.Dual 𝔽 V} (ht : t≠0)
    (hw : wedge t G=0) {a : V} (ha : t a=0) : codim (radical (G.curryLeft a))≤2 := by
  obtain ⟨B,hB⟩ := codim_contract_of_factor_zero ht hw ha
  rw [hB]
  have := rank_one_form B
  have := codim_radical_wedge t B
  omega

/-- The coset complementary to the factor hyperplane is exactly the set of
rank-four contractions of an essential five-variable cubic. -/
theorem basic_transverse_iff {G : Form V 3} (hG : codim (radical G)=5) {t : Module.Dual 𝔽 V}
    (ht : t≠0) (hw : wedge t G=0) (a : V) : t a=1 ↔ codim (radical (G.curryLeft a))=4 := by
  constructor
  · intro ha
    have h := codim_radical_wedge t (G.curryLeft a)
    rw [←pair_as_wedge ha hw,hG] at h
    have hn : G.curryLeft a≠0 := by
      intro hz; rw [hz,codim_radical_zero] at h; omega
    have h₀ := codim_contract_lt G hn
    omega
  · intro h
    have hh : ∀ s : 𝔽, s=0 ∨ s=1 := by decide
    apply (hh _).resolve_left
    intro ha
    have := basic_zero_side ht hw ha
    omega

theorem basic_factor_unique {G : Form V 3} (hG : codim (radical G)=5) {t l : Module.Dual 𝔽 V}
    (ht : t≠0) (hl : l≠0) (htG : wedge t G=0) (hlG : wedge l G=0) : t=l := by
  ext a
  have he := (basic_transverse_iff hG ht htG a).trans (basic_transverse_iff hG hl hlG a).symm
  have hh : ∀ x y : 𝔽, (x=1 ↔ y=1) → x=y := by decide
  exact hh _ _ he

/-- Every nonzero nonsimple cubic has a restriction to five essential
coordinates. A failed Plücker relation for a quadratic contraction supplies
four test vectors in addition to its contracting direction. -/
theorem basic_restriction (G : Form V 3) (hn : G≠0) (hs : ¬ IsSimple G) :
    ∃ Y : Submodule 𝔽 V, Module.finrank 𝔽 Y=5 ∧ codim (radical (restrict G Y))=5 := by
  classical
  let : Finite V := Module.finite_of_finite 𝔽
  obtain ⟨a,ha⟩ : ∃ a, ¬ Eligible G a := by
    by_contra! he
    have h := few_simple_contractions G hn hs
    have hh : Nat.card {a : V // Eligible G a}=Nat.card V :=
      Nat.card_congr (Equiv.subtypeUnivEquiv he)
    rw [hh] at h
    have hp : 0<Nat.card V := Nat.card_pos
    omega
  let B := G.curryLeft a
  have hb : B≠0 := fun hz=>ha (Or.inl hz)
  have hns : ¬ IsSimple B := fun h=>ha (Or.inr h)
  obtain ⟨w,hw⟩ : ∃ w, plucker B w≠0 := by
    by_contra! h
    exact hns (simple_of_plucker_zero hb h)
  obtain ⟨v,hv⟩ : ∃ v, plucker B w v≠0 := by
    by_contra! h
    exact hw (AlternatingMap.ext h)
  let q : Fin 5 → V := Fin.cons a (Fin.cons (w 0) v)
  let Y := Submodule.span 𝔽 (Set.range q)
  have hq (i : Fin 5) : q i ∈ Y := Submodule.subset_span (Set.mem_range_self i)
  let a₀ : Y := ⟨a,hq 0⟩
  let w₀ (i : Fin 1) : Y := ⟨w i,by rw [Subsingleton.elim i 0]; exact hq 1⟩
  let v₀ (i : Fin 3) : Y := ⟨v i,hq i.succ.succ⟩
  let B₀ := restrict B Y
  have hval : plucker B₀ w₀ v₀ = plucker B w v := by
    simp only [plucker_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg₂ (· * ·) _ rfl
    apply congrArg B
    funext j
    fin_cases j <;> rfl
  have hB₀ : B₀≠0 := by
    intro hz
    apply hv
    rw [←hval,hz,plucker_apply]
    simp
  have hns₀ : ¬ IsSimple B₀ := fun h=> hv (hval.symm.trans (AlternatingMap.congr_fun (plucker_simple h w₀) v₀))
  have hdB : 4 ≤ codim (radical B₀) := by
    have ht := order_le_codim_radical B₀ hB₀
    have h₃ := no_one_extra_dimension (F:=B₀)
    have h₂ : codim (radical B₀)≠2 := fun h=>hns₀ ⟨hB₀,h⟩
    omega
  have hg : (restrict G Y).curryLeft a₀=B₀ := contract_restrict G Y a₀
  have ht := codim_contract_lt (restrict G Y) (show (restrict G Y).curryLeft a₀≠0 from hg ▸ hB₀)
  rw [hg] at ht
  have hu : Module.finrank 𝔽 Y ≤ 5 := (finrank_range_le_card q).trans_eq (Fintype.card_fin _)
  have := codim_add_finrank (radical (restrict G Y))
  exact ⟨Y,by omega,by omega⟩

/-- A nonsimple cubic contains a five-plane split by a four-plane on which
the cubic vanishes and its transverse derivative is a nondegenerate bilinear form. -/
theorem basic_split_restriction (G : Form V 3) (hn : G≠0) (hs : ¬ IsSimple G) :
    ∃ (Y : Submodule 𝔽 V) (t : Module.Dual 𝔽 Y) (a : Y),
      Module.finrank 𝔽 Y=5 ∧ t a=1 ∧ Module.finrank 𝔽 t.ker=4 ∧
      restrict (restrict G Y) t.ker=0 ∧
      radical (restrict ((restrict G Y).curryLeft a) t.ker)=⊥ := by
  obtain ⟨Y,hY,hG⟩ := basic_restriction G hn hs
  let F := restrict G Y
  obtain ⟨t,ht,hw⟩ := basic_factor F hG
  obtain ⟨a,ha⟩ := exists_eval_one ht
  have hz : restrict F t.ker=0 := by
    by_contra h
    exact wedge_nonzero ht h hw
  have hd : Module.finrank 𝔽 t.ker=4 := by
    have := codim_add_finrank t.ker
    have := codim_ker_of_ne_zero ht
    omega
  have hp := pullback_projection (F.curryLeft a) t ha (F.curryLeft_same a)
  have hrr := codim_radical_pullback (restrict (F.curryLeft a) t.ker) (projection t ha)
    (fun y=> ⟨y.val,projection_inclusion t ha y⟩)
  rw [←hp,((basic_transverse_iff hG ht hw a).mp ha)] at hrr
  have hh := codim_add_finrank (radical (restrict (F.curryLeft a) t.ker))
  refine ⟨Y,t,a,hY,ha,hd,hz,?_⟩
  change radical (restrict (F.curryLeft a) t.ker)=⊥
  apply Submodule.finrank_eq_zero.mp
  rw [←hrr,hd] at hh
  omega

end AffineEvenCounts.AlternatingForms.BinaryExterior

