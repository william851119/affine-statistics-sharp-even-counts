module

public import ComplementaryRows
public import NoFactorCount
public import ValuationOneSmallRank
import Mathlib.Tactic.Linarith

/-! The alternating complementary bias induction in Appendix A.9. -/

@[expose] public section
open scoped BigOperators Classical
namespace AffineEvenCounts.ValuationOne.AlternatingBias
open AlternatingForms ComplementaryRows SmallRank RankDomination Residuals
local notation "𝔽" => ZMod 2
local notation "𝕋" => TopForm.Circle
universe u
variable {V : Type u} [AddCommGroup V] [Module 𝔽 V]

def BiasAt (V : Type u) [AddCommGroup V] [Module 𝔽 V] [Fintype V] (m : ℕ) : Prop :=
  ∀ (P : Phase V) (hp : HasDegreeLE (m+4) P) (hd : HasDegreeLE (m+2) (fun x => P x+P x)),
    P 0=0 → (∃ e : V, e ≠ 0 ∧ ∀ x, P (x+e)=P e-P x) → TopForm.alternating hp hd ≠ 0 →
      ¬ IsSimple (TopForm.alternating hp hd) → biasFloor m ≤ 1-2*halfProbability (m+3) P

theorem bias_ge_baseline (m : ℕ) : 1-2*target (m+4) ≤ biasFloor m := by
  have h := surplus_lower m
  unfold surplus at h
  have h0 : 0 ≤ 1-2*target (m+4)/3 := by linarith [target_le_three_quarters (r:=m+4) (by omega)]
  linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℚ)≤2) (dyadic_pos (m+4)).le) h0]

private theorem rho_bounds (m : ℕ) : 0 ≤ rho (m+5) ∧ rho (m+5) ≤ 1 := by
  have h := dyadic_pos (m+5)
  have h' : dyadic (m+5) ≤ 1/32 := (dyadic_antitone (by omega : 5 ≤ m+5)).trans (by norm_num [dyadic])
  unfold rho
  constructor <;> nlinarith [mul_nonneg h.le (sub_nonneg.mpr h'), sq_nonneg (dyadic (m+5))]

theorem bias_nonpos (m : ℕ) : biasFloor m ≤ 0 := by
  induction m with
  | zero => norm_num [biasFloor]
  | succ m ih =>
    rw [biasFloor]
    have h := rho_bounds m
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith [h.2]) ih)
      (mul_nonpos_of_nonneg_of_nonpos h.1 (by linarith [target_gt_nine_sixteenths (r:=m+4) (by omega)]))

theorem bias_step_le (m : ℕ) : biasFloor (m+1) ≤ biasFloor m := by
  rw [biasFloor]
  have h := mul_le_mul_of_nonneg_left (bias_ge_baseline m) (rho_bounds m).1
  linarith

theorem alternating_restrict {m : ℕ} {P : Phase V} (hp : HasDegreeLE (m+2) P)
    (hd : HasDegreeLE m (fun x => P x+P x)) (Y : Submodule 𝔽 V) :
    restrict (TopForm.alternating hp hd) Y =
      TopForm.alternating (hp.compHom Y.subtype.toAddMonoidHom) (hd.compHom Y.subtype.toAddMonoidHom) := by
  ext v
  change TopForm.bit (cubeDiff (List.ofFn (fun i => (v i).val)) P 0) =
    TopForm.bit (cubeDiff (List.ofFn v) (fun x : Y => P x.val) 0)
  have hh := cube_precomp P Y.subtype.toAddMonoidHom (List.ofFn v) 0
  simpa [List.map_ofFn, Function.comp_def] using congrArg TopForm.bit hh

omit [Module 𝔽 V] in
theorem normalized_double_degree {m : ℕ} {P : Phase V} (hd : HasDegreeLE (m+1) (fun x => P x+P x))
    (a : V) : HasDegreeLE m (fun x => Complementarity.normalizedDerivative P a x +
      Complementarity.normalizedDerivative P a x) := by
  have he : (fun x => Complementarity.normalizedDerivative P a x+Complementarity.normalizedDerivative P a x) =
      fun x => diff a (fun y => P y+P y) x - (P a+P a) := by
    funext x; simp only [Complementarity.normalizedDerivative,diff]; abel
  exact he ▸ (hd a).sub_const (P a+P a)

theorem normalized_top {m : ℕ} {P : Phase V} (hp : HasDegreeLE (m+3) P)
    (hd : HasDegreeLE (m+1) (fun x => P x+P x)) (a : V) :
    (TopForm.alternating hp hd).curryLeft a =
      TopForm.alternating ((hp a).sub_const (P a)) (normalized_double_degree hd a) := by
  ext v; exact TopForm.multilinear_cons_normalized hp a v

theorem simple_upper [Fintype V] {m : ℕ} {P : Phase V}
    (hp : HasDegreeLE (m+4) P) (hd : HasDegreeLE (m+2) (fun x => P x+P x))
    (he : TopForm.alternating hp hd = 0 ∨ IsSimple (TopForm.alternating hp hd)) :
    halfProbability (m+3) P ≤ target (m+4) := by
  rcases he with hz | hs
  · exact (lower_degree_half P ((TopForm.alternating_eq_zero_iff hp hd).mp hz)).trans
      (by linarith [target_gt_nine_sixteenths (r:=m+4) (by omega)])
  obtain ⟨π,hπ,G,hG⟩ := simple_event hp hd hs
  have hr : Module.finrank 𝔽 (Point (m+4)) = m+4 := Module.finrank_fin_fun 𝔽
  have h := perturbation_bound π hπ (show m+3 ≤ Module.finrank 𝔽 (Point (m+4)) by rw [hr]; omega) G
  dsimp only at h
  rw [hr,basis_one_less (m+3)] at h
  rw [halfProbability_eq_mass,hG]
  exact h.trans (sub_le_self _ (mul_nonneg
    (by linarith [target_gt_nine_sixteenths (r:=m+4) (by omega)]) (mass_nonneg _)))

private theorem no_factor_step [Fintype V] {m : ℕ} (ih : BiasAt V m) (P : Phase V)
    (hp : HasDegreeLE (m+5) P) (hd : HasDegreeLE (m+3) (fun x => P x+P x))
    (h0 : P 0=0) {e : V} (he : e≠0) (hc : ∀ x, P (x+e)=P e-P x)
    (hn : TopForm.alternating hp hd ≠ 0)
    (hY : ∀ Y : Submodule 𝔽 V, codim Y=1 → restrict (TopForm.alternating hp hd) Y ≠ 0) :
    biasFloor (m+1) ≤ 1-2*halfProbability (m+4) P := by
  let F := TopForm.alternating hp hd
  let A := fun a => halfProbability (m+3) (Complementarity.normalizedDerivative P a)
  let b := (1-biasFloor m)/2
  let p := target (m+4)
  have hbp : b ≤ p := by dsimp [b,p]; linarith [bias_ge_baseline m]
  have hbound (a : V) : A a ≤ b+(p-b)*TwoPoint.bit (Eligible F a) := by
    let Q := Complementarity.normalizedDerivative P a
    have hQ : HasDegreeLE (m+4) Q := (hp a).sub_const (P a)
    have hD : HasDegreeLE (m+2) (fun x => Q x+Q x) := normalized_double_degree hd a
    have ht := normalized_top hp hd a
    change F.curryLeft a = TopForm.alternating hQ hD at ht
    by_cases h : Eligible F a
    · have h' := h
      unfold Eligible at h'
      rw [ht] at h'
      have hh := simple_upper hQ hD h'
      simpa [TwoPoint.bit,h,p,A,Q] using hh
    · have hcQ := Complementarity.normalizedDerivative_complementary h0 hc a
      have hh := ih Q hQ hD hcQ.1 ⟨e,he,hcQ.2⟩
        (fun hz => h (Or.inl (ht.trans hz))) (fun hs => h (Or.inr (ht ▸ hs)))
      simp only [TwoPoint.bit,h,↓reduceIte,mul_zero,add_zero]
      change halfProbability (m+3) Q ≤ (1-biasFloor m)/2
      linarith
  have hm := Finset.expect_le_expect (s := (Finset.univ : Finset V)) (fun a _ => hbound a)
  rw [Finset.expect_add_distrib,Fintype.expect_const,← Finset.mul_expect,← TwoPoint.fraction_eq_expect] at hm
  have heq : halfProbability (m+4) P = 𝔼 a, A a := by
    rw [halfProbability_normalized_succ (m+2), Fintype.expect_eq_sum_div_card]
  have hmass := no_factor_contraction_density F hn hY
  rw [heq, biasFloor]
  have hs := mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr hbp)
  change _ ≤ (p-b)*rho (m+5) at hs
  dsimp only [p,b] at hm hs
  linarith

private theorem factor_step [Fintype V] {m : ℕ}
    (ih : ∀ (W : Type u) [AddCommGroup W] [Module 𝔽 W] [Fintype W], BiasAt W m) (P : Phase V)
    (hp : HasDegreeLE (m+5) P) (hd : HasDegreeLE (m+3) (fun x => P x+P x))
    (h0 : P 0=0) {e : V} (he : e≠0) (hc : ∀ x, P (x+e)=P e-P x)
    (hn : TopForm.alternating hp hd ≠ 0) (hs : ¬ IsSimple (TopForm.alternating hp hd))
    (Y : Submodule 𝔽 V) (hy : codim Y=1) (hz : restrict (TopForm.alternating hp hd) Y=0) :
    biasFloor (m+1) ≤ 1-2*halfProbability (m+4) P := by
  let F := TopForm.alternating hp hd
  obtain ⟨L,u,hLY,hu⟩ := RankOneTop.exists_functional Y hy
  subst Y
  have heY : e∈L.ker := radical_le_vanishing_hyperplane F hn L.ker hy hz
    (show e∈radical F from TopForm.complementary_curryLeft_zero hp hd hc)
  have hzero := lower_degree_half (fun z : L.ker => P z.val)
    ((TopForm.alternating_eq_zero_iff _ _).mp ((alternating_restrict hp hd L.ker).symm.trans hz))
  have hpiv : pivotMean (m+3) L u P ≤ (1-biasFloor m)/2 := by
    apply Finset.expect_le Finset.univ_nonempty
    intro y _
    let a := y.val+u
    let Q := Complementarity.normalizedDerivative P a
    have ha : a∉L.ker := by
      change L (y.val+u)≠0
      simp [show L y.val=0 from y.property,hu]
    have ht := normalized_top hp hd a
    have hqa : HasDegreeLE (m+4) Q := (hp a).sub_const (P a)
    have hda : HasDegreeLE (m+2) (fun x => Q x+Q x) := normalized_double_degree hd a
    have hgc := nonsimple_restrict_contract F hn hs L.ker hy hz ha
    change restrict (F.curryLeft a) L.ker ≠0 ∧ ¬IsSimple (restrict (F.curryLeft a) L.ker) at hgc
    change F.curryLeft a=TopForm.alternating hqa hda at ht
    rw [ht,alternating_restrict hqa hda L.ker] at hgc
    have hcQ := Complementarity.normalizedDerivative_complementary h0 hc a
    have hh := ih L.ker (fun z : L.ker => Q z.val) (hqa.compHom L.ker.subtype.toAddMonoidHom)
      (hda.compHom L.ker.subtype.toAddMonoidHom) hcQ.1
      ⟨⟨e,heY⟩,fun hz' => he (congrArg Subtype.val hz'),fun x => hcQ.2 x.val⟩ hgc.1 hgc.2
    change halfProbability (m+3) (fun z : L.ker => Q z.val) ≤ _
    linarith
  rw [factor_rows L u hu P heY hc]
  have hq := dyadic_pos (m+4)
  have hq' : dyadic (m+4) ≤ 1 := (dyadic_antitone (by omega : 0 ≤ m+4)).trans (by norm_num [dyadic])
  have hzm : halfProbability (m+4) (fun z : L.ker => P z.val) ≤ (1-biasFloor m)/2 := by
    linarith [bias_nonpos m]
  have hsum := add_le_add (mul_le_mul_of_nonneg_left hzm hq.le)
    (mul_le_mul_of_nonneg_left hpiv (sub_nonneg.mpr hq'))
  linarith [bias_step_le m]

/-- All degrees of the complementary nonsimple alternating estimate reduce
to its quartic base, uniformly over all binary vector spaces. -/
theorem all_degrees_of_quartic
    (quartic : ∀ (W : Type u) [AddCommGroup W] [Module 𝔽 W] [Fintype W], BiasAt W 0) :
    ∀ m : ℕ, ∀ (W : Type u) [AddCommGroup W] [Module 𝔽 W] [Fintype W], BiasAt W m := by
  intro m
  induction m with
  | zero => exact quartic
  | succ m ih =>
    intro W _ _ _ P hp hd h0 hcomp hn hs
    obtain ⟨e,he,hc⟩ := hcomp
    by_cases h : ∃ Y : Submodule 𝔽 W, codim Y=1 ∧ restrict (TopForm.alternating hp hd) Y=0
    · obtain ⟨Y,hy,hz⟩ := h
      exact factor_step ih P hp hd h0 he hc hn hs Y hy hz
    · exact no_factor_step (ih W) P hp hd h0 he hc hn (fun Y hy hz => h ⟨Y,hy,hz⟩)

end AffineEvenCounts.ValuationOne.AlternatingBias
