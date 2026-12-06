module

public import MixedQuadraticRows
public import BinaryExterior
public import BasicCubic

/-! The stronger common-cubic bound for a nonzero nonsimple leading form. -/

@[expose] public section
namespace AffineEvenCounts.CommonCubic
open scoped BigOperators Classical
open CubicEight ClassicalPhases AlternatingForms MixedQuadraticRows
local notation "𝔽" => ZMod 2
variable {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]

theorem form_comp {r : ℕ} {f : V → 𝔽} (hf : HasDegreeLE (r+2) f) (φ : W→ₗ[𝔽]V) :
    bitForm (SmallSupport.degree_comp hf φ.toAddMonoidHom) = (bitForm hf).compLinearMap φ := by
  apply AlternatingMap.ext; intro u
  simp only [AlternatingMap.compLinearMap_apply,bitForm_apply,SmallSupport.cube_sum,zero_add]
  apply Finset.sum_congr rfl; intro e _
  apply congrArg f
  simp [SmallSupport.vertexMap,Fintype.linearCombination_apply,map_sum]

theorem form_translate {r : ℕ} {f : V → 𝔽} (hf : HasDegreeLE (r+2) f) (a : V) :
    bitForm (hf.translate a) = bitForm hf :=
  (bitForm_eq_iff (hf.translate a) hf).mpr (hf a)

omit [AddCommGroup V] [Module 𝔽 V] in
private theorem abs_bias_const [Fintype V] (f : V → 𝔽) (b : 𝔽) :
    |bias (fun x => f x-b)|=|bias f| := by
  unfold bias
  simp only [SmallSupport.sub_bitSpace,Walsh.sign_add,← Finset.expect_mul,abs_mul]
  rcases (show ∀ z : 𝔽,z=0 ∨ z=1 by decide) b with rfl|rfl <;> simp [Walsh.sign]

theorem flat_of_rank [Fintype V] {q : V → 𝔽} (hq : HasDegreeLE 2 q)
    (hr : 4≤codim (radical (bitForm hq))) : Flat q := by
  intro l hl
  let p := fun x => q x+l x
  let f := fun x => p x-p 0
  have hf : HasDegreeLE 2 f := (hq.add hl.succ).sub_const (p 0)
  have hF : bitForm hf=bitForm hq := by
    apply (bitForm_eq_iff hf hq).mpr
    have he : (fun x => f x-q x) = fun x => l x-p 0 := by funext x; dsimp [f,p]; abel
    rw [he]; exact hl.sub_const _
  have hh := BasicCubic.gauss_square_le hf (sub_self _)
  rw [hF] at hh
  have hsmall := hh.trans (ValuationOne.dyadic_antitone hr)
  change (bias f)^2 ≤ _ at hsmall
  norm_num [ValuationOne.dyadic] at hsmall
  change |bias p| ≤ _
  rw [← abs_bias_const p (p 0)]
  change |bias f| ≤ _
  rw [abs_le]; constructor <;> nlinarith

private theorem slice_data (t : V→ₗ[𝔽]𝔽) (a : V) {f g : V → 𝔽}
    (hf : HasDegreeLE 3 f) (hg : HasDegreeLE 3 g) (he : bitForm hg=bitForm hf)
    (hz : restrict (bitForm hf) t.ker=0) :
    (∀ i : 𝔽, HasDegreeLE 2 (fun x : t.ker => g (x.val+i • a))) ∧
    HasDegreeLE 1 (fun x : t.ker => g (x.val+(0:𝔽) • a)+g (x.val+(1:𝔽) • a)+diff a f x.val) := by
  constructor
  · intro i
    have H := SmallSupport.degree_comp (hg.translate (i • a)) t.ker.subtype.toAddMonoidHom
    apply (bitForm_zero_iff H).mp
    exact (form_comp (hg.translate (i • a)) t.ker.subtype).trans (by rw [form_translate hg,he]; exact hz)
  · have hd := (bitForm_eq_iff hg hf).mp he
    have hh := SmallSupport.degree_comp (hd a) t.ker.subtype.toAddMonoidHom
    convert hh using 1
    funext x
    simp only [zero_smul,one_smul,add_zero,diff,SmallSupport.sub_bitSpace]
    change g x.val+g (x.val+a)+(f (x.val+a)+f x.val) =
      g (x.val+a)+f (x.val+a)+(g x.val+f x.val)
    abel

private theorem basic_slice [Fintype V] (t : V→ₗ[𝔽]𝔽) (a : V) (ha : t a=1) {p f g h : V → 𝔽}
    (hp : HasDegreeLE 3 p) (hf : HasDegreeLE 3 f) (hg : HasDegreeLE 3 g) (hh : HasDegreeLE 3 h)
    (hF : bitForm hf=bitForm hp) (hG : bitForm hg=bitForm hp) (hH : bitForm hh=bitForm hp)
    (hz : restrict (bitForm hp) t.ker=0) (hdim : Module.finrank 𝔽 t.ker=4)
    (hr : radical (restrict ((bitForm hp).curryLeft a) t.ker)=⊥) : |correlation f g h|≤19/64 := by
  let s : 𝔽→ₗ[𝔽] V := LinearMap.toSpanSingleton 𝔽 V a
  have hs (b : 𝔽) : t (s b)=b := by change t (b • a)=b; rw [map_smul,ha,smul_eq_mul,mul_one]
  let e := CubicDescent.coordinates t s hs
  let q := fun x : t.ker => diff a p x.val
  have hq : HasDegreeLE 2 q := SmallSupport.degree_comp (hp a) t.ker.subtype.toAddMonoidHom
  have hflat : Flat q := by
    apply flat_of_rank hq
    have hqf : bitForm hq=restrict ((bitForm hp).curryLeft a) t.ker := by
      rw [bitForm_curry hp a]; exact form_comp (hp a) t.ker.subtype
    rw [hqf,hr]
    have hc := codim_add_finrank (⊥ : Submodule 𝔽 t.ker)
    simpa only [finrank_bot,add_zero,hdim] using hc.ge
  obtain ⟨dF,sF⟩ := slice_data t a hp hf hF hz
  obtain ⟨dG,sG⟩ := slice_data t a hp hg hG hz
  obtain ⟨dH,sH⟩ := slice_data t a hp hh hH hz
  have eqv := CubicDescent.correlation_equiv e.symm f g h
  have e₀ (v : 𝔽×t.ker) : e.symm v=v.2.val+v.1 • a := rfl
  simp only [e₀] at eqv
  have ans := basic_mixed (W := t.ker) (fun i x => f (x.val+i • a)) (fun i x => g (x.val+i • a))
    (fun i x => h (x.val+i • a)) q hflat dF dG dH sF sG sH
  rw [← eqv]
  exact ans

/-- The stronger part of Lemma B.2. The bound 19/64 improves 5/16 for
three inputs with a common nonsimple cubic top. -/
theorem nonsimple_top [Fintype V] {f g h : V → 𝔽}
    (hf : HasDegreeLE 3 f) (hg : HasDegreeLE 3 g) (hh : HasDegreeLE 3 h)
    (hG : bitForm hg=bitForm hf) (hH : bitForm hh=bitForm hf)
    (hn : bitForm hf≠0) (hs : ¬IsSimple (bitForm hf)) : |correlation f g h|≤19/64 := by
  obtain ⟨Y,t,a,_,ha,hdim,hz,hr⟩ := BinaryExterior.basic_split_restriction (bitForm hf) hn hs
  let p := fun w : Y => f w.val
  have hp : HasDegreeLE 3 p := SmallSupport.degree_comp hf Y.subtype.toAddMonoidHom
  have hpt : bitForm hp=restrict (bitForm hf) Y := form_comp hf Y.subtype
  rw [← hpt] at hz hr
  have row {F : V → 𝔽} (hF : HasDegreeLE 3 F) (v : V) :
      HasDegreeLE 3 (fun x : Y => F (v+x.val)) := by
    have H : HasDegreeLE 3 (fun x : Y => F (x.val+v)) := SmallSupport.degree_comp (hF.translate v) Y.subtype.toAddMonoidHom
    simpa only [add_comm v] using H
  have top {F : V → 𝔽} (hF : HasDegreeLE 3 F) (he : bitForm hF=bitForm hf) (v : V) :
      bitForm (row hF v)=bitForm hp := by
    have eqf : (fun x : Y => F (v+x.val))=fun x : Y => F (x.val+v) := by funext x; rw [add_comm]
    have H : bitForm (row hF v)=bitForm (SmallSupport.degree_comp (hF.translate v) Y.subtype.toAddMonoidHom) := by
      apply (bitForm_eq_iff ..).mpr
      have zero : (fun x : Y => F (v+x.val)-F (Y.subtype.toAddMonoidHom x+v)) = fun _ => 0 := by
        funext x; change F (v+x.val)-F (x.val+v)=0; rw [add_comm v,sub_self]
      rw [zero]; exact HasDegreeLE.const 0 _
    exact H.trans ((form_comp (hF.translate v) Y.subtype).trans (by rw [form_translate hF,he]; exact hpt.symm))
  rw [correlation_slices Y.subtype]
  rw [abs_le]
  have bounds (v : V×V) := abs_le.mp (basic_slice t a ha hp (row hf v.1) (row hg v.2)
    (row hh (v.1+v.2)) (top hf rfl _) (top hg hG _) (top hh hH _) hz hdim hr)
  constructor
  · simpa only [Fintype.expect_const,Submodule.subtype_apply] using
      Finset.expect_le_expect (s := Finset.univ) (fun v _ => (bounds v).1)
  · simpa only [Fintype.expect_const,Submodule.subtype_apply] using
      Finset.expect_le_expect (s := Finset.univ) (fun v _ => (bounds v).2)

end AffineEvenCounts.CommonCubic
