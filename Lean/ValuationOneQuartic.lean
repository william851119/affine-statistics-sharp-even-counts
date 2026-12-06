module

public import ValuationOneCubic
public import ContractionDensity
public import NoFactorCount
import Mathlib.Tactic.Linarith

/-! Cubic sign estimates and their averaged quartic consequence (32). -/

@[expose] public section
namespace AffineEvenCounts.ValuationOne.Quartic
open ClassicalPhases HyperplaneRows HyperplaneLift Residuals SmallRank AlternatingForms
open scoped Classical
local notation "𝔽" => ZMod 2
local notation "𝕋" => AddCircle (1 : ℝ)
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

/-- The common bound on all classical cubic forms outside the simple
branch in Proposition A.3, including lower-degree cubics. -/
def ClassicalNonsimpleCubic (V : Type*) [AddCommGroup V] [Module 𝔽 V] [Fintype V] : Prop :=
  ∀ (f : V → 𝔽) (hf : HasDegreeLE 3 f), ¬ IsSimple (bitForm hf) → hitFraction 2 f ≤ 75/128

omit [Fintype V] in
private theorem lift_quadratic (L : V →ₗ[𝔽] 𝔽) : HasDegreeLE 2 (lift L.toAddMonoidHom 2) := by
  by_cases hn : L=0
  · have h : lift L.toAddMonoidHom 2 = fun _ => 0 := by funext x; simp [lift,hn]
    rw [h]; exact HasDegreeLE.const _ _
  · obtain ⟨e,he⟩ := surjective_of_ne_zero_of_finrank_eq_one (K:=𝔽) (by simp) hn 1
    exact lift_degree L.toAddMonoidHom (e:=e) he _

omit [Fintype V] in
private theorem top_after_linear_row {Q C : V → 𝕋} (hp : HasDegreeLE 3 Q)
    (hd : HasDegreeLE 1 (fun x => Q x+Q x)) (hC : HasDegreeLE 3 C) (h₂ : ∀ x, C x+C x=0)
    (L : V →ₗ[𝔽] 𝔽) (hs : ∀ x, Q x = C x + lift L.toAddMonoidHom 2 x) :
    TopForm.alternating hp hd = bitForm (binaryPhase_degree hC h₂) := by
  ext v
  rw [TopForm.alternating_apply,bitForm_apply,show Q=_ from funext hs,cubeDiff_add]
  simp only [hasDegreeLE_iff_cubeDiff.mp (lift_quadratic L) (List.ofFn v) (by simp) 0,add_zero]
  rw [← embed_binary_cube h₂,bit_embed]

theorem cubic_nonsimple (H : ClassicalNonsimpleCubic V) {Q : V → 𝕋} (hp : HasDegreeLE 3 Q)
    (hz : Q 0=0) (hd : HasDegreeLE 1 (fun x => Q x+Q x)) (hns : ¬ IsSimple (TopForm.alternating hp hd)) :
    halfProbability 2 Q ≤ 75/128 ∧
      (¬ HasDegreeLE 0 (fun x => Q x+Q x) → halfProbability 2 Q ≤ 71/128) := by
  obtain ⟨L,C,hC,h₂,hs⟩ := Cubic.split_linear_double hp hz hd
  let f := binaryPhase C
  have hf : HasDegreeLE 3 f := binaryPhase_degree hC h₂
  have htop := top_after_linear_row hp hd hC h₂ L hs
  have hB : booleanProbability 2 f ≤ 75/128 := H f hf (htop ▸ hns)
  by_cases hn : L=0
  · have hQ : Q=C := by funext x; simpa [lift,hn] using hs x
    rw [hQ]
    refine ⟨?_,fun hn => (hn (fun x => (h₂ x).trans (h₂ 0).symm)).elim⟩
    rw [halfProbability_eq_hitFraction h₂]; exact hB
  · have hhit : hit 2 Q = symDiff (Cubic.success f) (Cubic.row L) := funext hs ▸ Cubic.toggled_binary h₂ L
    have hK : booleanProbability 2 (fun t : L.ker => f t.val) ≤ 21/32 :=
      ClassicalCubic.binary_two_le (hf.compHom L.ker.subtype.toAddMonoidHom)
    have hbound : halfProbability 2 Q ≤ 71/128 := by
      rw [halfProbability_eq_mass,hhit,Cubic.toggled_mass L hn]; linarith
    exact ⟨hbound.trans (by norm_num),fun _ => hbound⟩

noncomputable def deriv (P : V → 𝕋) (a : V) := Complementarity.normalizedDerivative P a

omit [Fintype V] [Module 𝔽 V] in
private theorem derivative_double {P : V → 𝕋} (hd : HasDegreeLE 2 (fun x => P x+P x)) (a : V) :
    HasDegreeLE 1 (fun x => deriv P a x + deriv P a x) := by
  have h := (hd a).sub_const (P a+P a)
  convert h using 1
  funext x
  simp only [deriv,Complementarity.normalizedDerivative,diff]; abel

omit [Fintype V] in
private theorem derivative_top {P : V → 𝕋} (hp : HasDegreeLE 4 P)
    (hd : HasDegreeLE 2 (fun x => P x+P x)) (a : V) :
    (TopForm.alternating hp hd).curryLeft a =
      TopForm.alternating ((hp a).sub_const (P a)) (derivative_double hd a) := by
  ext v
  exact TopForm.multilinear_cons_normalized hp a v

/-- Pointwise form of the four entries of the quartic table. The 0/1
variables refer to the classical doubled derivative and the simplicity
of the cubic contraction of the actual four-form. -/
theorem cubic_quartic_entry (H : ClassicalNonsimpleCubic V) {P : V → 𝕋}
    (hp : HasDegreeLE 4 P) (hz : P 0=0) (hd : HasDegreeLE 2 (fun x => P x+P x)) (a : V) :
    let S := IsSimple ((TopForm.alternating hp hd).curryLeft a)
    let Z := HasDegreeLE 0 (fun x => deriv P a x + deriv P a x)
    1 - 2*halfProbability 2 (deriv P a) ≥
      -7/64 - (if Z then 4/64 else 0) - (if S then 3/64 else 0) - (if Z ∧ S then 6/64 else 0) := by
  have hD : HasDegreeLE 3 (deriv P a) := (hp a).sub_const (P a)
  have hD0 : deriv P a 0=0 := by simp [deriv,Complementarity.normalizedDerivative,hz]
  have hD₂ := derivative_double hd a
  have hall := Cubic.alternating_cubic hD hD0 hD₂
  dsimp only
  by_cases hs : IsSimple ((TopForm.alternating hp hd).curryLeft a)
  · by_cases hc : HasDegreeLE 0 (fun x => deriv P a x+deriv P a x)
    · simp only [hs,hc,ite_true,and_self]; linarith [hall.1]
    · simp only [hs,hc,ite_true,ite_false,false_and]; linarith [hall.2 hc]
  · have htop : (TopForm.alternating hp hd).curryLeft a = TopForm.alternating hD hD₂ :=
      derivative_top hp hd a
    have hns := cubic_nonsimple H hD hD0 hD₂ (htop ▸ hs)
    by_cases hc : HasDegreeLE 0 (fun x => deriv P a x+deriv P a x)
    · simp only [hs,hc,ite_true,ite_false,and_false]; linarith [hns.1]
    · simp only [hs,hc,ite_false,and_false]; linarith [hns.2 hc]

/-- The radical of the bilinear top of the double cuts out exactly
the directions whose normalized derivative has constant double. -/
private theorem classical_directions {P : V → 𝕋} (hd : HasDegreeLE 2 (fun x => P x+P x)) :
    uniformFraction (fun a => HasDegreeLE 0 (fun x => deriv P a x + deriv P a x)) =
      dyadic (codim (TopForm.multilinear hd).curryLeft.ker) := by
  let K := (TopForm.multilinear hd).curryLeft.ker
  have he (a : V) : HasDegreeLE 0 (fun x => deriv P a x + deriv P a x) ↔ a∈K := by
    change HasDegreeLE 0 (fun x => Complementarity.normalizedDerivative P a x +
      Complementarity.normalizedDerivative P a x) ↔ (TopForm.multilinear hd).curryLeft a=0
    simpa only [not_not] using not_congr (doubled_derivative_iff (m:=0) hd a)
  simp only [he]
  have hout := outside_subspace_fraction K
  have hadd : uniformFraction (fun a => a∈K) + uniformFraction (fun a => a∉K) = 1 := by
    simp only [TwoPoint.fraction_eq_expect,← Finset.expect_add_distrib]
    have hh (a : V) : TwoPoint.bit (a∈K) + TwoPoint.bit (a∉K)=1 := by
      by_cases h : a∈K <;> simp [TwoPoint.bit,h]
    simp only [hh,Fintype.expect_const]
  linarith

private theorem fraction_mono {A : Type*} [Fintype A] {p q : A → Prop} (h : ∀ a, p a → q a) :
    uniformFraction p ≤ uniformFraction q := by
  unfold uniformFraction; gcongr; exact h _

/-- Equation (32), averaged over actual normalized derivatives of the
quartic. No independence assumption between the two predicates is used. -/
theorem quartic_table (H : ClassicalNonsimpleCubic V) {P : V → 𝕋} (hp : HasDegreeLE 4 P)
    (hz : P 0=0) (hd : HasDegreeLE 2 (fun x => P x+P x)) :
    let F := TopForm.alternating hp hd;
    let S := fun a => IsSimple (F.curryLeft a);
    let Z := fun a => HasDegreeLE 0 (fun x => deriv P a x + deriv P a x);
    (-7/64 - 4/64*dyadic (codim (TopForm.multilinear hd).curryLeft.ker) -
      3/64*uniformFraction S - 6/64*uniformFraction (fun a => Z a ∧ S a)) ≤ 1 - 2*halfProbability 3 P := by
  let S := fun a => IsSimple ((TopForm.alternating hp hd).curryLeft a)
  let Z := fun a => HasDegreeLE 0 (fun x => deriv P a x + deriv P a x)
  have h (a : V) : -7/64 - TwoPoint.bit (Z a)*(4/64) - TwoPoint.bit (S a)*(3/64) -
      TwoPoint.bit (Z a ∧ S a)*(6/64) ≤ 1 - halfProbability 2 (deriv P a)*2 := by
    have h₁ := cubic_quartic_entry H hp hz hd a
    change _ ≥ -7/64 - (if Z a then 4/64 else 0) - (if S a then 3/64 else 0) -
      (if Z a ∧ S a then 6/64 else 0) at h₁
    by_cases hs : S a <;> by_cases hc : Z a <;> simpa [TwoPoint.bit,hs,hc,mul_comm] using h₁
  have hh := Finset.expect_le_expect (s:=Finset.univ) (fun a _ => h a)
  simp only [Finset.expect_sub_distrib,Fintype.expect_const,← Finset.expect_mul,
    ← TwoPoint.fraction_eq_expect] at hh
  have hz' : uniformFraction Z = dyadic (codim (TopForm.multilinear hd).curryLeft.ker) := classical_directions hd
  rw [hz'] at hh
  simp only
  rw [halfProbability_normalized_succ (c:=1)]
  rw [Fintype.expect_eq_sum_div_card] at hh
  change _ ≤ 1-2*((∑ a, halfProbability 2 (deriv P a)) / Fintype.card V)
  linarith

private theorem simple_density (F : Form V 4) (hn : F≠0) (hns : ¬IsSimple F) :
    uniformFraction (fun a => IsSimple (F.curryLeft a)) ≤ 1/4 := by
  have hd := uniformFraction_few_simple_contractions F hn hns
  exact (fraction_mono (fun _ hs => Or.inr hs)).trans (by norm_num at hd ⊢; exact hd)

private theorem simple_density_no_factor (F : Form V 4) (hn : F≠0)
    (hY : ∀ Y : Submodule 𝔽 V, codim Y=1 → restrict F Y ≠ 0) :
    uniformFraction (fun a => IsSimple (F.curryLeft a)) ≤ 19/128 := by
  have hd := no_factor_contraction_density (r:=1) F hn hY
  apply (fraction_mono (q:=Eligible F) (fun _ hs => Or.inr hs)).trans
  convert hd using 1
  norm_num [rho,dyadic]

/-- Effective quartics whose doubled bilinear top has rank ≥3. -/
theorem quartic_rank_ge_three (H : ClassicalNonsimpleCubic V) {P : V → 𝕋} (hp : HasDegreeLE 4 P)
    (hz : P 0=0) (hd : HasDegreeLE 2 (fun x => P x+P x)) (hn : TopForm.alternating hp hd≠0)
    (hns : ¬ IsSimple (TopForm.alternating hp hd)) (hr : 3 ≤ codim (TopForm.multilinear hd).curryLeft.ker) :
    -9/64 ≤ 1-2*halfProbability 3 P := by
  have ht := quartic_table H hp hz hd
  have hS := simple_density _ hn hns
  have hZ : dyadic (codim (TopForm.multilinear hd).curryLeft.ker) ≤ 1/8 :=
    (dyadic_antitone hr).trans (by norm_num [dyadic])
  have hX := fraction_mono (p:=fun a => HasDegreeLE 0 (fun x => deriv P a x + deriv P a x) ∧
    IsSimple ((TopForm.alternating hp hd).curryLeft a)) (fun _ h => h.1)
  rw [classical_directions hd] at hX
  linarith

/-- No-factor effective quartics of doubled contraction rank at least two.
The A.6 incidence bound allows the overlap X to be charged to S. -/
theorem quartic_no_factor (H : ClassicalNonsimpleCubic V) {P : V → 𝕋} (hp : HasDegreeLE 4 P)
    (hz : P 0=0) (hd : HasDegreeLE 2 (fun x => P x+P x)) (hn : TopForm.alternating hp hd≠0)
    (hY : ∀ Y : Submodule 𝔽 V, codim Y=1 → restrict (TopForm.alternating hp hd) Y ≠ 0)
    (hr : 2 ≤ codim (TopForm.multilinear hd).curryLeft.ker) :
    -1195/8192 ≤ 1-2*halfProbability 3 P := by
  have ht := quartic_table H hp hz hd
  have hS := simple_density_no_factor _ hn hY
  have hZ : dyadic (codim (TopForm.multilinear hd).curryLeft.ker) ≤ 1/4 :=
    (dyadic_antitone hr).trans (by norm_num [dyadic])
  have hX := fraction_mono (p:=fun a => HasDegreeLE 0 (fun x => deriv P a x + deriv P a x) ∧
    IsSimple ((TopForm.alternating hp hd).curryLeft a)) (fun _ h => h.2)
  linarith

end AffineEvenCounts.ValuationOne.Quartic
