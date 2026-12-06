module

public import ValuationOneQuartic
public import AlternatingBias

/-! Complementarity gives an extra gain in the quartic factor case:
on at least half of the nonzero-row pivots the cubic on the hyperplane
has genuinely linear double. -/

@[expose] public section
namespace AffineEvenCounts.ValuationOne.Quartic
open AlternatingForms ComplementaryRows AlternatingBias
open scoped Classical
local notation "𝔽" => ZMod 2
local notation "𝕋" => TopForm.Circle
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

private theorem coset_one (L E : V →ₗ[𝔽] 𝔽) (u : V) (hu : L u=1) (hE : E≠0) :
    1/2 ≤ uniformFraction (fun y : L.ker => E (y.val+u)=1) := by
  have hL : L ≠ 0 := by intro h; simp [h] at hu
  by_cases heq : E=L
  · subst E
    have h (y : L.ker) : L (y.val+u)=1 := by simp [show L y.val=0 from y.property,hu]
    have hN : (Fintype.card L.ker : ℚ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [h,uniformFraction,Finset.filter_true,Finset.card_univ,div_self hN]
    norm_num
  · have hpair := Cubic.independent_pair L E hL hE (Ne.symm heq)
    obtain ⟨v,hv⟩ := hpair (0,1)
    have hvL : L v=0 := congrArg Prod.fst hv
    have hvE : E v=1 := congrArg Prod.snd hv
    let M := E.comp L.ker.subtype
    have hM : M ≠ 0 := by
      intro h
      have hm := LinearMap.congr_fun h (⟨v,hvL⟩ : L.ker)
      change E v=0 at hm
      exact one_ne_zero (hvE.symm.trans hm)
    have hs := surjective_of_ne_zero_of_finrank_eq_one (K:=𝔽) (by simp) hM
    have h (y : L.ker) : E (y.val+u)=1 ↔ M y=1-E u := by rw [map_add]; exact eq_sub_iff_add_eq.symm
    simp only [h]
    rw [RankDomination.uniform_image M hs (fun b => b=1-E u),uniformFraction_subtype]
    simp [ZMod.card]

omit [Fintype V] in
/-- Evaluation of the doubled top at (v,a) detects variation of the
doubled a-derivative along v. -/
private theorem bilinear_value {P : V → 𝕋} (hp : P 0=0) (hd : HasDegreeLE 2 (fun x => P x+P x))
    (v a : V) :
    (TopForm.multilinear hd) (Fin.cons v (fun _ => a)) = TopForm.bit (deriv P a v+deriv P a v) := by
  change TopForm.bit (cubeDiff (List.ofFn (Fin.cons v (fun _ : Fin 1 => a))) (fun x => P x+P x) 0) = _
  rw [List.ofFn_cons,List.ofFn_succ]
  simp only [List.ofFn_zero,cubeDiff,deriv,Complementarity.normalizedDerivative,diff,zero_add,hp,add_zero,sub_zero]
  congr 1
  rw [add_comm a v]
  abel

/-- A genuinely rank-two (or larger) bilinear double has a witness in
any prescribed hyperplane. Its evaluation at the pivot is a nonzero
linear functional on the ambient space. -/
private theorem pivot_witness {P : V → 𝕋} (hp : P 0=0) (hd : HasDegreeLE 2 (fun x => P x+P x))
    (L : V →ₗ[𝔽] 𝔽) (hy : codim L.ker=1) (hr : 2 ≤ codim (TopForm.multilinear hd).curryLeft.ker) :
    ∃ E : V →ₗ[𝔽] 𝔽, E≠0 ∧ ∀ a, E a=1 →
      ¬ HasDegreeLE 0 (fun y : L.ker => deriv P a y.val + deriv P a y.val) := by
  let B := TopForm.multilinear hd
  have hn : ¬ L.ker ≤ B.curryLeft.ker := by
    intro h
    have hc := codim_antitone h
    change 2 ≤ codim B.curryLeft.ker at hr
    omega
  obtain ⟨v,hvY,hvR⟩ : ∃ v, v∈L.ker ∧ v∉B.curryLeft.ker := by
    by_contra! h; exact hn (fun v hv => h v hv)
  let e0 : Fin 0 → V := Fin.elim0
  let C := B.curryLeft v
  let E : V →ₗ[𝔽] 𝔽 :=
    { toFun := fun a => C.curryLeft a e0
      map_add' := by intro a b; simp
      map_smul' := by intro a b; simp }
  have hEval (a : V) : E a = TopForm.bit (deriv P a v + deriv P a v) := by
    have ht : Fin.cons a e0 = (fun _ : Fin 1 => a) := by funext i; fin_cases i; rfl
    change B (Fin.cons v (Fin.cons a e0)) = _
    rw [ht]; exact bilinear_value hp hd v a
  refine ⟨E,?_,?_⟩
  · intro h
    apply hvR
    apply MultilinearMap.ext
    intro t
    have ht : Fin.cons (t 0) e0 = t := by funext i; fin_cases i; rfl
    exact ht ▸ LinearMap.congr_fun h (t 0)
  · intro a ha h0
    have he := h0 (⟨v,hvY⟩ : L.ker)
    have hz : deriv P a 0=0 := by simp [deriv,Complementarity.normalizedDerivative,hp]
    change deriv P a v+deriv P a v=deriv P a 0+deriv P a 0 at he
    rw [hz,add_zero] at he
    rw [hEval,he,TopForm.bit_zero] at ha
    exact zero_ne_one ha

theorem quartic_factor_rank_ge_two (H : ∀ Y : Submodule 𝔽 V, ClassicalNonsimpleCubic Y) {P : V → 𝕋}
    (hp : HasDegreeLE 4 P) (h0 : P 0=0) (hd : HasDegreeLE 2 (fun x => P x+P x))
    {e : V} (hPe : ∀ x, P (x+e)=P e-P x)
    (hn : TopForm.alternating hp hd≠0) (hs : ¬IsSimple (TopForm.alternating hp hd))
    (Y : Submodule 𝔽 V) (hy : codim Y=1) (hFY : restrict (TopForm.alternating hp hd) Y=0)
    (hr : 2 ≤ codim (TopForm.multilinear hd).curryLeft.ker) :
    -63/512 ≤ 1-2*halfProbability 3 P := by
  let F := TopForm.alternating hp hd
  obtain ⟨L,u,hLY,hu⟩ := RankOneTop.exists_functional Y hy
  subst Y
  have heY : e∈L.ker := radical_le_vanishing_hyperplane F hn L.ker hy hFY
    (show e∈radical F from TopForm.complementary_curryLeft_zero hp hd hPe)
  have hzero := SmallRank.lower_degree_half (fun z : L.ker => P z.val)
    ((TopForm.alternating_eq_zero_iff _ _).mp ((alternating_restrict hp hd L.ker).symm.trans hFY))
  obtain ⟨E,hE,hW⟩ := pivot_witness h0 hd L hy hr
  let A := fun y : L.ker => halfProbability 2 (fun w : L.ker => deriv P (y.val+u) w.val)
  let I := fun y : L.ker => E (y.val+u)=1
  have hpoint (y : L.ker) : A y ≤ 75/128 - TwoPoint.bit (I y)*(4/128) := by
    let a := y.val+u
    let Q := deriv P a
    have ha : a∉L.ker := by change L (y.val+u)≠0; simp [show L y.val=0 from y.property,hu]
    have hQ : HasDegreeLE 3 Q := (hp a).sub_const (P a)
    have hD : HasDegreeLE 1 (fun z => Q z+Q z) := normalized_double_degree hd a
    have ht : F.curryLeft a=TopForm.alternating hQ hD := normalized_top hp hd a
    have hcomplex := (nonsimple_restrict_contract F hn hs L.ker hy hFY ha).2
    rw [ht,alternating_restrict hQ hD L.ker] at hcomplex
    have hz : Q 0=0 := by simp [Q,deriv,Complementarity.normalizedDerivative,h0]
    have hcb := cubic_nonsimple (H L.ker) (hQ.compHom L.ker.subtype.toAddMonoidHom) hz
      (hD.compHom L.ker.subtype.toAddMonoidHom) hcomplex
    by_cases hi : I y
    · have h' : A y ≤ 71/128 := hcb.2 (hW a hi)
      simp [TwoPoint.bit,hi]; linarith
    · simpa [TwoPoint.bit,hi] using hcb.1
  have havg := Finset.expect_le_expect (s:=Finset.univ) (fun y _ => hpoint y)
  rw [Finset.expect_sub_distrib,Fintype.expect_const,← Finset.expect_mul,← TwoPoint.fraction_eq_expect] at havg
  have hdense : 1/2 ≤ uniformFraction I := coset_one L E u hu hE
  change pivotMean 2 L u P ≤ _ at havg
  rw [factor_rows L u hu P heY hPe]
  norm_num only [dyadic,one_div_pow,show (2:ℚ)^3=8 by norm_num]
  linarith

end AffineEvenCounts.ValuationOne.Quartic
