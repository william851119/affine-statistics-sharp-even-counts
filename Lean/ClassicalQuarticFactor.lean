module

public import BasicCubicFactor
public import ClassicalInduction

/-! The vanishing-hyperplane branch of the nonsimple quartic estimate. -/

@[expose] public section
namespace AffineEvenCounts.ClassicalQuarticFactor
open ClassicalPhases AlternatingForms ValuationOne BasicCubic
open scoped Classical BigOperators
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

theorem cubic_full_bias {f : V → 𝔽} (hf : HasDegreeLE 3 f) :
    cubeBias 3 f = 𝔼 a : V, dyadic (codim (radical ((bitForm hf).curryLeft a))) := by
  rw [cubeBias,hitFraction_succ 2,Finset.mul_expect,← Fintype.expect_const (ι:=V) (1:ℚ),←Finset.expect_sub_distrib]
  apply Finset.expect_congr rfl
  intro a _; rw [bitForm_curry]; exact quadratic_cubeBias (hf a)

theorem cubic_full_nonneg {f : V → 𝔽} (hf : HasDegreeLE 3 f) : 0 ≤ cubeBias 3 f := by
  rw [cubic_full_bias hf]; exact Finset.expect_nonneg fun _ _ => (dyadic_pos _).le

theorem cubic_full_basic {f : V → 𝔽} (hf : HasDegreeLE 3 f) (h5 : codim (radical (bitForm hf))=5) :
    1/16 ≤ cubeBias 3 f := by
  rw [cubic_full_bias hf]
  apply Finset.le_expect Finset.univ_nonempty
  intro a _
  have hr : codim (radical ((bitForm hf).curryLeft a))≤4 := by
    by_cases hz : (bitForm hf).curryLeft a=0
    · rw [hz,BinaryExterior.codim_radical_zero]; decide
    · have := BinaryExterior.codim_contract_lt (bitForm hf) hz; omega
  exact (show (1:ℚ)/16=dyadic 4 by norm_num [dyadic]).le.trans (dyadic_antitone hr)

def pivot (f : V → 𝔽) (L : V →ₗ[𝔽] 𝔽) (u : V) (y t : L.ker) : 𝔽 :=
  Complementarity.normalizedDerivative f (y.val+u) t.val

omit [Fintype V] in
theorem pivot_sub (f : V → 𝔽) (L : V →ₗ[𝔽] 𝔽) (u : V) (y : L.ker) :
    (fun t => pivot f L u y t - gap f L u t) = Complementarity.normalizedDerivative (BasicCubic.oneSlice f L u) y := by
  funext t
  simp only [pivot,gap,BasicCubic.oneSlice,Complementarity.normalizedDerivative,Submodule.coe_add,add_assoc]; abel

omit [Fintype V] in
theorem oneSlice_eq (f : V → 𝔽) (L : V →ₗ[𝔽] 𝔽) (u : V) :
    BasicCubic.oneSlice f L u= fun t => zeroSlice f L t+gap f L u t := by
  funext t; simp only [BasicCubic.oneSlice,zeroSlice,gap,Complementarity.normalizedDerivative]; abel

omit [Fintype V] in
theorem slice_diff (f : V → 𝔽) (L : V →ₗ[𝔽] 𝔽) (u : V) (l : L.ker →ₗ[𝔽] 𝔽) (s y a : L.ker) :
    (fun w => BasicCubic.oneSlice (pivot f L u (y+a)) l s w - BasicCubic.oneSlice (pivot f L u y) l s w) =
      fun w : l.ker => diff a (BasicCubic.oneSlice f L u) (w.val+(s+y)) - diff a (BasicCubic.oneSlice f L u) (s+y) := by
  funext t
  simp only [BasicCubic.oneSlice,pivot,Complementarity.normalizedDerivative,diff,Submodule.coe_add,add_assoc]; abel

omit [Fintype V] in
theorem form_sub_const {r : ℕ} {f : V → 𝔽} (hf : HasDegreeLE (r+2) f) (b : 𝔽) :
    bitForm (hf.sub_const b)=bitForm hf := by
  ext v; rw [bitForm_apply,bitForm_apply,List.ofFn_succ,cubeDiff_sub_const]

omit [Fintype V] in
theorem form_translate {r : ℕ} {f : V → 𝔽} (hf : HasDegreeLE (r+2) f) (a : V) :
    bitForm (hf.translate a) = bitForm hf := (bitForm_eq_iff _ _).mpr (hf a)

theorem exists_nonzero_restricted (D : Form V 3) (hn : D≠0) (l : V →ₗ[𝔽] 𝔽) {s : V} (hs : l s=1) :
    ∃ a, restrict (D.curryLeft a) l.ker≠0 := by
  by_contra! hh
  have ht : l.ker ⊔ Submodule.span 𝔽 {s}=⊤ := sup_span_top_of_codim_one
    (codim_ker_of_ne_zero (fun h => by simp [h] at hs)) (by change l s≠0; rw [hs]; decide)
  apply hn
  apply eq_zero_of_restrict_contract ht D _ (hh s)
  apply eq_zero_of_curryLeft
  intro x; rw [contract_restrict]; exact hh x.val

theorem separated_slices {f : V → 𝔽} {L : V →ₗ[𝔽] 𝔽} {u : V}
    (hS : HasDegreeLE 3 (BasicCubic.oneSlice f L u)) (hSn : ¬ HasDegreeLE 2 (BasicCubic.oneSlice f L u))
    {l : L.ker →ₗ[𝔽] 𝔽} {s : L.ker} (hs : l s=1) :
    ∃ a : L.ker, ∀ y : L.ker, ¬ HasDegreeLE 1 (BasicCubic.oneSlice (pivot f L u (y+a)) l s) ∨
      ¬ HasDegreeLE 1 (BasicCubic.oneSlice (pivot f L u y) l s) := by
  obtain ⟨a,ha⟩ := exists_nonzero_restricted (bitForm hS) (fun h => hSn ((bitForm_zero_iff hS).mp h)) l hs
  refine ⟨a,fun y => ?_⟩
  by_contra! hh
  have hd := bit_degree_sub hh.1 hh.2
  rw [slice_diff] at hd
  let S := BasicCubic.oneSlice f L u
  let Q := diff a S
  let Q' := fun z => Q (z+(s+y))-Q (s+y)
  have hq : HasDegreeLE 2 Q := hS a
  have hq' : HasDegreeLE 2 Q' := (hq.translate (s+y)).sub_const (Q (s+y))
  have hz := (bitForm_zero_iff (hq'.compHom l.ker.subtype.toAddMonoidHom)).mpr hd
  apply ha
  rw [bitForm_restrict (m:=0) hq' l.ker] at hz
  have hF : bitForm hq'=bitForm hq := (form_sub_const (r:=0) (hq.translate (s+y)) _).trans (form_translate hq (s+y))
  rw [hF,← bitForm_curry hS a] at hz; exact hz

theorem averaged_basic {f : V → 𝔽} {L : V →ₗ[𝔽] 𝔽} {u : V} (hz : f 0=0)
    (hq : HasDegreeLE 3 (gap f L u)) (hp : ∀ y, HasDegreeLE 3 (pivot f L u y))
    (hT : ∀ y, bitForm (hp y)=bitForm hq)
    (h5 : codim (radical (bitForm hq))=5) (hS : HasDegreeLE 3 (BasicCubic.oneSlice f L u))
    (hSn : ¬ HasDegreeLE 2 (BasicCubic.oneSlice f L u)) : -17/128 ≤ 𝔼 y : L.ker, cubeBias 2 (pivot f L u y) := by
  obtain ⟨l,hl,hw⟩ := BinaryExterior.basic_factor (bitForm hq) h5
  obtain ⟨s,hs⟩ := BinaryExterior.exists_eval_one hl
  obtain ⟨a,ha⟩ := separated_slices hS hSn hs
  let b := fun y : L.ker => cubeBias 2 (pivot f L u y)
  have hpn (y : L.ker) : pivot f L u y 0=0 := by simp [pivot,Complementarity.normalizedDerivative,hz]
  have hmin (y : L.ker) : -11/64 ≤ b y := basic_normalized (hp y) (hpn y) ((hT y).symm ▸ h5)
  have hgood (y : L.ker) (hy : ¬ HasDegreeLE 1 (BasicCubic.oneSlice (pivot f L u y) l s)) : -3/32 ≤ b y := by
    obtain ⟨hH,hp',_⟩ := basic_slices (hp y) ((hT y).symm ▸ h5) hl ((hT y).symm ▸ hw) hs
    exact split_nonzero (hpn y) hs hH hp' hy
  have hrow : -17/64 ≤ 𝔼 y : L.ker, (b (y+a)+b y) := by
    apply Finset.le_expect Finset.univ_nonempty
    intro y _; rcases ha y with h|h
    · linarith [hgood (y+a) h,hmin y]
    · linarith [hgood y h,hmin (y+a)]
  have he : (𝔼 y, b (y+a))=𝔼 y, b y := Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ => rfl)
  rw [Finset.expect_add_distrib,he] at hrow
  change -17/128 ≤ 𝔼 y, b y; linarith

/-- The factor branch of A.8. Its only external bound is the cubic estimate
for leading forms of essential dimension at least six. -/
theorem factor_lower {f : V → 𝔽} (hf : HasDegreeLE 4 f) (hz : f 0=0)
    (hn : bitForm hf≠0) (hns : ¬IsSimple (bitForm hf))
    (L : V →ₗ[𝔽] 𝔽) (u : V) (hu : L u=1) (hY : restrict (bitForm hf) L.ker=0)
    (nonbasic : ∀ (g : L.ker → 𝔽) (hg : HasDegreeLE 3 g), g 0=0 → 6≤codim (radical (bitForm hg)) → -35/256≤cubeBias 2 g) :
    -4795/32768 ≤ cubeBias 3 f := by
  let H := zeroSlice f L
  let q := gap f L u
  let S := BasicCubic.oneSlice f L u
  have hL : L≠0 := fun h => by simp [h] at hu
  have hH : HasDegreeLE 3 H := (bitForm_zero_iff (hf.compHom L.ker.subtype.toAddMonoidHom)).mp
    ((bitForm_restrict (m:=2) hf L.ker).trans hY)
  have hq : HasDegreeLE 3 q := ((hf u).sub_const (f u)).compHom L.ker.subtype.toAddMonoidHom
  have hp (y : L.ker) : HasDegreeLE 3 (pivot f L u y) :=
    ((hf (y.val+u)).sub_const (f (y.val+u))).compHom L.ker.subtype.toAddMonoidHom
  have hpn (y : L.ker) : pivot f L u y 0=0 := by simp [pivot,Complementarity.normalizedDerivative,hz]
  have hS : HasDegreeLE 3 S := by rw [show S=fun t => H t+q t from oneSlice_eq f L u]; exact hH.add hq
  have ht (y : L.ker) : bitForm (hp y)=bitForm hq := by
    apply (bitForm_eq_iff _ _).mpr
    rw [show (fun x => pivot f L u y x - q x) = Complementarity.normalizedDerivative S y from pivot_sub _ _ _ _]
    exact (hS y).sub_const (S y)
  have hqF : bitForm hq=restrict ((bitForm hf).curryLeft u) L.ker :=
    (bitForm_restrict (m:=1) ((hf u).sub_const (f u)) L.ker).trans (congrArg (restrict · L.ker) (bitForm_norm_deriv (m:=1) hf u))
  have hg := nonsimple_restrict_contract (bitForm hf) hn hns L.ker (codim_ker_of_ne_zero hL) hY (show u∉L.ker by change L u≠0; rw [hu]; decide)
  rw [← hqF] at hg
  have he := binary_factor_rows 1 L u hu f hz
  change cubeBias 3 f=dyadic 3*cubeBias 3 H+(1-dyadic 3)*(𝔼 y : L.ker, cubeBias 2 (pivot f L u y)) at he
  rw [show dyadic 3=1/8 by norm_num [dyadic],show (1:ℚ)-1/8=7/8 by norm_num] at he
  have hH0 := cubic_full_nonneg hH
  by_cases h5 : codim (radical (bitForm hq))=5
  · by_cases hSlow : HasDegreeLE 2 S
    · have heq : bitForm hH=bitForm hq := by
        apply (bitForm_eq_iff _ _).mpr
        rw [show (fun x => H x-q x)=S by simp only [SmallSupport.sub_bitSpace]; exact (oneSlice_eq f L u).symm]
        exact hSlow
      have hH' := cubic_full_basic hH (heq ▸ h5)
      have hmean : -11/64 ≤ 𝔼 y : L.ker, cubeBias 2 (pivot f L u y) := by
        apply Finset.le_expect Finset.univ_nonempty; intro y _; exact basic_normalized (hp y) (hpn y) (ht y ▸ h5)
      linarith
    · have hmean := averaged_basic hz hq hp ht h5 hS hSlow; linarith
  · have hr3 := order_le_codim_radical (bitForm hq) hg.1
    have hr4 := BinaryExterior.no_one_extra_dimension (F:=bitForm hq)
    have hn3 : codim (radical (bitForm hq))≠3 := fun h => hg.2 ⟨hg.1,h⟩
    have hr : 6≤codim (radical (bitForm hq)) := by omega
    have hmean : -35/256 ≤ 𝔼 y : L.ker, cubeBias 2 (pivot f L u y) := by
      apply Finset.le_expect Finset.univ_nonempty; intro y _; exact nonbasic _ (hp y) (hpn y) (ht y ▸ hr)
    linarith

end AffineEvenCounts.ClassicalQuarticFactor
