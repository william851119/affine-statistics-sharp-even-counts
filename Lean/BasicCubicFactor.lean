module

public import BasicCubic
public import BinaryExterior

/-! The hyperplane splitting and polar formula (50) for basic cubics. -/

@[expose] public section
namespace AffineEvenCounts.BasicCubic
open ClassicalPhases AlternatingForms ValuationOne
open scoped Classical BigOperators
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

omit [Module 𝔽 V] in
theorem embed_hits (k : ℕ) (f : V → 𝔽) : halfProbability k (fun x => embed (f x))=hitFraction k f := by
  rw [halfProbability_eq_hitFraction (fun x => double_embed (f x))]
  exact congrArg (hitFraction k) (funext fun x => bit_embed (f x))

omit [Module 𝔽 V] in
theorem quadratic_sign_lower {f : V → 𝔽} (hf : HasDegreeLE 2 f) (hz : f 0=0) : -1/2 ≤ signMean f := by
  have h := quadratic_upper (SmallSupport.degree_map hf embed)
  rw [embed_hits] at h
  rw [← mean1 hz,cubeBias]; linarith

/-- The zero row restricts to the hyperplane; all other rows have a common pivot average. -/
theorem binary_factor_rows (k : ℕ) (L : V →ₗ[𝔽] 𝔽) (u : V) (hu : L u=1) (f : V → 𝔽) (hz : f 0=0) :
    cubeBias (k+2) f=dyadic (k+2)*cubeBias (k+2) (fun w : L.ker => f w.val) +
      (1-dyadic (k+2))*(𝔼 y : L.ker, cubeBias (k+1) (fun w : L.ker => Complementarity.normalizedDerivative f (y.val+u) w.val)) := by
  let P := fun x => embed (f x)
  have hc (x : V) : P (x+0)=P 0-P x := by
    simp only [P,add_zero,hz,map_zero,zero_sub]; exact eq_neg_of_add_eq_zero_left (double_embed _)
  have he := ComplementaryRows.factor_rows (k:=k) L u hu P L.ker.zero_mem hc
  simp only [P,ComplementaryRows.pivotMean,Complementarity.normalizedDerivative,← map_sub,embed_hits] at he
  simp only [cubeBias,Finset.expect_sub_distrib,Fintype.expect_const,← Finset.mul_expect]
  dsimp only [Complementarity.normalizedDerivative]
  rw [he]; ring

theorem sign_on_subspace (q : V → 𝔽) (K : Submodule 𝔽 V) :
    (𝔼 x, Walsh.sign (q x)*TwoPoint.bit (x∈K))=dyadic (codim K)*signMean (fun x : K => q x.val) := by
  rw [←radical_fraction,uniformFraction_subtype]
  rw [Nat.card_eq_fintype_card]
  have hsum : (∑ x : V, Walsh.sign (q x)*TwoPoint.bit (x∈K))=∑ x : K, Walsh.sign (q x.val) := by
    calc
      _ = ∑ x ∈ Finset.univ.filter (fun x => x∈K), Walsh.sign (q x) := by
        rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro x _
        by_cases h : x∈K <;> simp [TwoPoint.bit,h]
      _ = _ := Finset.sum_subtype _ (by simp) _
  simp only [signMean,Finset.expect,Finset.card_univ,NNRat.smul_def,hsum]
  push_cast
  have hk : (Fintype.card K : ℚ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

def zeroSlice (f : V → 𝔽) (L : V →ₗ[𝔽] 𝔽) (y : L.ker) : 𝔽 := f y.val

def oneSlice (f : V → 𝔽) (L : V →ₗ[𝔽] 𝔽) (u : V) (y : L.ker) : 𝔽 := f (y.val+u)-f u

def gap (f : V → 𝔽) (L : V →ₗ[𝔽] 𝔽) (u : V) (y : L.ker) : 𝔽 := Complementarity.normalizedDerivative f u y.val

theorem split_formula (f : V → 𝔽) (hz : f 0=0) (L : V →ₗ[𝔽] 𝔽) (u : V) (hu : L u=1)
    (hH : HasDegreeLE 2 (zeroSlice f L)) (hS : HasDegreeLE 2 (oneSlice f L u)) :
    cubeBias 2 f = (1/4)*dyadic (codim (radical (bitForm hH))) +
      (3/4)*dyadic (codim (radical (bitForm hS)))*signMean (fun t : radical (bitForm hS) => gap f L u t.val) := by
  have hrow := binary_factor_rows 0 L u hu f hz
  change cubeBias 2 f = dyadic 2*cubeBias 2 (zeroSlice f L) + _ at hrow
  rw [quadratic_cubeBias hH] at hrow
  let B := bitForm hS
  have hder (y t : L.ker) : Complementarity.normalizedDerivative f (y.val+u) t.val = gap f L u t+pair B y t := by
    rw [polar_eval hS]
    simp only [Complementarity.normalizedDerivative,gap,oneSlice,Submodule.coe_add,Submodule.coe_zero,zero_add,sub_self,add_zero]
    rw [add_comm y.val t.val,add_assoc]; abel
  have hm (y : L.ker) : cubeBias 1 (fun t : L.ker => Complementarity.normalizedDerivative f (y.val+u) t.val) =
      𝔼 t : L.ker, Walsh.sign (gap f L u t)*Walsh.sign (pair B y t) := by
    rw [mean1 (by simp [Complementarity.normalizedDerivative,hz])]
    simp only [signMean,hder,Walsh.sign_add]
  simp only [Nat.zero_add,hm] at hrow
  rw [Finset.expect_comm] at hrow
  have hav (t : L.ker) : (𝔼 y : L.ker, Walsh.sign (gap f L u t)*Walsh.sign (pair B y t))=
      Walsh.sign (gap f L u t)*TwoPoint.bit (t∈radical B) := by
    rw [← Finset.mul_expect,← mean_pair B t]
    apply congrArg (fun z : ℚ => Walsh.sign (gap f L u t)*z)
    exact Finset.expect_congr rfl fun y _ => congrArg Walsh.sign (pair_symm B y t)
  simp only [hav,sign_on_subspace] at hrow
  rw [show dyadic 2=1/4 by norm_num [dyadic],show (1:ℚ)-1/4=3/4 by norm_num] at hrow
  simpa only [mul_assoc] using hrow

omit [Fintype V] in
theorem oneSlice_degree {f : V → 𝔽} {L : V →ₗ[𝔽] 𝔽} {u : V} (hH : HasDegreeLE 2 (zeroSlice f L))
    (hq : HasDegreeLE 2 (gap f L u)) : HasDegreeLE 2 (oneSlice f L u) := by
  have he : oneSlice f L u = fun t => zeroSlice f L t+gap f L u t := by
    funext y; simp only [oneSlice,gap,zeroSlice,Complementarity.normalizedDerivative]; abel
  rw [he]; exact SmallSupport.degree_add hH hq

theorem split_nonzero {f : V → 𝔽} (hz : f 0=0) {L : V →ₗ[𝔽] 𝔽} {u : V} (hu : L u=1)
    (hH : HasDegreeLE 2 (zeroSlice f L)) (hq : HasDegreeLE 2 (gap f L u))
    (hs : ¬ HasDegreeLE 1 (oneSlice f L u)) : -3/32 ≤ cubeBias 2 f := by
  let hS := oneSlice_degree hH hq
  let B := bitForm hS
  let K := radical B
  have hr : 2 ≤ codim K := order_le_codim_radical B (fun hh => hs ((bitForm_zero_iff hS).mp hh))
  have hμ := quadratic_sign_lower (hq.compHom K.subtype.toAddMonoidHom) (by simp [gap,Complementarity.normalizedDerivative,hz])
  have hmass : dyadic (codim K)≤1/4 := (dyadic_antitone hr).trans (by norm_num [dyadic])
  change -1/2 ≤ signMean (fun t : K => gap f L u t.val) at hμ
  rw [split_formula f hz L u hu hH hS]
  change -3/32 ≤ (1/4)*dyadic _ + (3/4)*dyadic (codim K)*signMean _
  have hm0 := (dyadic_pos (codim K)).le
  have hpp := mul_nonneg hm0 (sub_nonneg.mpr hμ)
  have hH0 := dyadic_pos (codim (radical (bitForm hH)))
  nlinarith

omit [Fintype V] in
theorem bitForm_restrict {m : ℕ} {f : V → 𝔽} (hf : HasDegreeLE (m+2) f) (K : Submodule 𝔽 V) :
    bitForm (hf.compHom K.subtype.toAddMonoidHom)=restrict (bitForm hf) K := by
  ext u
  change bitForm _ u=bitForm hf (fun i => K.subtype (u i))
  rw [bitForm_apply,bitForm_apply,HyperplaneRows.cube_comp]
  rfl

omit [Fintype V] in
theorem bitForm_norm_deriv {m : ℕ} {f : V → 𝔽} (hf : HasDegreeLE (m+3) f) (a : V) :
    bitForm ((hf a).sub_const (f a))=(bitForm hf).curryLeft a := by
  rw [bitForm_curry]; ext u; rw [bitForm_apply,bitForm_apply,List.ofFn_succ,cubeDiff_sub_const]

theorem basic_slices {f : V → 𝔽} (hf : HasDegreeLE 3 f) (h5 : codim (radical (bitForm hf))=5)
    {L : V →ₗ[𝔽] 𝔽} (hL : L≠0) (hw : QuarticIncidence.wedge L (bitForm hf)=0) {u : V} (hu : L u=1) :
    ∃ (_hH : HasDegreeLE 2 (zeroSlice f L)) (hq : HasDegreeLE 2 (gap f L u)), codim (radical (bitForm hq))=4 := by
  let F := bitForm hf
  have hH3 := hf.compHom L.ker.subtype.toAddMonoidHom
  have hH : HasDegreeLE 2 (zeroSlice f L) := by
    apply (bitForm_zero_iff hH3).mp
    rw [bitForm_restrict (m:=1) hf L.ker]; by_contra h; exact QuarticIncidence.wedge_nonzero hL h hw
  let hqu := (hf u).sub_const (f u)
  let hq := hqu.compHom L.ker.subtype.toAddMonoidHom
  refine ⟨hH,hq,?_⟩
  change codim (radical (bitForm (hqu.compHom L.ker.subtype.toAddMonoidHom)))=4
  rw [bitForm_restrict (m:=0) hqu L.ker,bitForm_norm_deriv (m:=0) hf u]
  have hp := BinaryExterior.pullback_projection (F.curryLeft u) L hu (F.curryLeft_same u)
  have hrr := BinaryExterior.codim_radical_pullback (restrict (F.curryLeft u) L.ker) (BinaryExterior.projection L hu)
    (fun y => ⟨y.val,BinaryExterior.projection_inclusion L hu y⟩)
  exact hrr.symm.trans ((congrArg (fun G : Form V 2 => codim (radical G)) hp.symm).trans
    ((BinaryExterior.basic_transverse_iff h5 hL hw u).mp hu))

theorem split_zero {f : V → 𝔽} (hz : f 0=0) {L : V →ₗ[𝔽] 𝔽} {u : V} (hu : L u=1)
    (hH : HasDegreeLE 2 (zeroSlice f L)) (hq : HasDegreeLE 2 (gap f L u))
    (hr : codim (radical (bitForm hq))=4) (hs : HasDegreeLE 1 (oneSlice f L u)) :
    -11/64 ≤ cubeBias 2 f := by
  let hS := oneSlice_degree hH hq
  have hzero := (bitForm_zero_iff hS).mpr hs
  have heq : bitForm hH=bitForm hq := by
    apply (bitForm_eq_iff hH hq).mpr
    convert hs using 1
    funext t
    simp only [zeroSlice,gap,oneSlice,Complementarity.normalizedDerivative,SmallSupport.sub_bitSpace]
    calc
      _ = (f t.val+f t.val)+(f (t.val+u)+f u) := by abel
      _ = _ := by rw [TopForm.binary_add_self,zero_add]
  have hsq := gauss_square_le hq (by simp [gap,Complementarity.normalizedDerivative,hz])
  rw [hr,show dyadic 4=1/16 by norm_num [dyadic]] at hsq
  have hμ : -1/4 ≤ signMean (gap f L u) := by nlinarith
  rw [split_formula f hz L u hu hH hS,mul_assoc,←sign_on_subspace,heq,hr,hzero]
  have hm (x : L.ker) : TwoPoint.bit (x∈ radical (0 : Form L.ker 2))=1 := by
    simp [TwoPoint.bit,radical]
  simp only [hm,mul_one,show dyadic 4=1/16 by norm_num [dyadic]]
  change -11/64 ≤ 1/4*(1/16)+(3/4)*signMean (gap f L u); linarith

theorem basic_normalized {f : V → 𝔽} (hf : HasDegreeLE 3 f) (hz : f 0=0)
    (h5 : codim (radical (bitForm hf))=5) : -11/64 ≤ cubeBias 2 f := by
  obtain ⟨L,hL,hw⟩ := BinaryExterior.basic_factor _ h5
  obtain ⟨u,hu⟩ := BinaryExterior.exists_eval_one hL
  obtain ⟨hH,hq,hr⟩ := basic_slices hf h5 hL hw hu
  by_cases hs : HasDegreeLE 1 (oneSlice f L u)
  · exact split_zero hz hu hH hq hr hs
  · linarith [split_nonzero hz hu hH hq hs]

theorem basic_global {f : V → 𝔽} (hf : HasDegreeLE 3 f) (h5 : codim (radical (bitForm hf))=5) :
    hitFraction 2 f ≤ 75/128 := by
  let g := fun x => f x-f 0
  let hg := hf.sub_const (f 0)
  have hg5 : bitForm hg=bitForm hf := by
    ext v; rw [bitForm_apply,bitForm_apply,List.ofFn_succ,cubeDiff_sub_const]
  have h := basic_normalized hg (sub_self _) (hg5 ▸ h5)
  simp only [cubeBias,hitFraction_sub_const] at h
  linarith

theorem basic_low_slice {f : V → 𝔽} (hf : HasDegreeLE 3 f) (hz : f 0=0)
    (h5 : codim (radical (bitForm hf))=5) (hbad : cubeBias 2 f < -35/256) :
    ∃ (L : V →ₗ[𝔽] 𝔽) (u : V), L u=1 ∧ QuarticIncidence.wedge L (bitForm hf)=0 ∧
      HasDegreeLE 1 (oneSlice f L u) := by
  obtain ⟨L,hL,hw⟩ := BinaryExterior.basic_factor _ h5
  obtain ⟨u,hu⟩ := BinaryExterior.exists_eval_one hL
  obtain ⟨hH,hq,_⟩ := basic_slices hf h5 hL hw hu
  refine ⟨L,u,hu,hw,?_⟩; by_contra hs; linarith [split_nonzero hz hu hH hq hs]

end AffineEvenCounts.BasicCubic
