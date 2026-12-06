module

public import ValuationOneQuarticFactor

/-! The quarter-row lift of an effective quartic with rank-one double.
The cubic nonsimple estimate suffices for the classical comparison here. -/

@[expose] public section
namespace AffineEvenCounts.ValuationOne.Quartic
open AlternatingForms AlternatingBias ComplementaryRows ClassicalPhases HyperplaneRows HyperplaneLift
open Residuals SmallRank RankDomination
open scoped Classical
local notation "𝔽" => ZMod 2
local notation "𝕋" => TopForm.Circle
universe u
variable {V : Type u} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

abbrev AllNonsimpleCubic : Prop := ∀ (W : Type u) [AddCommGroup W] [Module 𝔽 W] [Fintype W],
  ClassicalNonsimpleCubic W

theorem zero_double_degree {V : Type*} [AddCommGroup V] {P : V → 𝕋} (ht : ∀ x, P x+P x=0) (r : ℕ) :
    HasDegreeLE r (fun x => P x+P x) := by
  rw [show (fun x => P x+P x) = (fun _ => 0) from funext ht]
  exact HasDegreeLE.const _ _

private theorem classical_coarse_factor (H : AllNonsimpleCubic.{u}) {P : V → 𝕋}
    (hp : HasDegreeLE 4 P) (hz : P 0=0) (h₂ : ∀ x,P x+P x=0)
    (hn : TopForm.alternating hp (zero_double_degree h₂ 2)≠0)
    (hs : ¬ IsSimple (TopForm.alternating hp (zero_double_degree h₂ 2)))
    (Y : Submodule 𝔽 V) (hy : codim Y=1) (hY : restrict (TopForm.alternating hp (zero_double_degree h₂ 2)) Y=0) :
    -77/512 ≤ 1-2*halfProbability 3 P := by
  let hd := zero_double_degree h₂ 2
  let F := TopForm.alternating hp hd
  obtain ⟨L,u,hLY,hu⟩ := RankOneTop.exists_functional Y hy
  subst Y
  have hc (x : V) : P (x+0)=P 0-P x := by
    rw [add_zero,hz,zero_sub]; exact eq_neg_of_add_eq_zero_left (h₂ x)
  have hzero := lower_degree_half (fun z : L.ker => P z.val)
    ((TopForm.alternating_eq_zero_iff _ _).mp ((alternating_restrict hp hd L.ker).symm.trans hY))
  have hpiv : pivotMean 2 L u P ≤ 75/128 := by
    apply Finset.expect_le Finset.univ_nonempty
    intro y _
    let a := y.val+u
    let Q := Complementarity.normalizedDerivative P a
    have ha : a∉L.ker := by change L (y.val+u)≠0; simp [show L y.val=0 from y.property,hu]
    have hQ : HasDegreeLE 3 Q := (hp a).sub_const (P a)
    have hdQ : HasDegreeLE 1 (fun x => Q x+Q x) := normalized_double_degree hd a
    have htop : F.curryLeft a=TopForm.alternating hQ hdQ := normalized_top hp hd a
    have hsub := (nonsimple_restrict_contract F hn hs L.ker hy hY ha).2
    rw [htop,alternating_restrict hQ hdQ L.ker] at hsub
    have hQ0 : Q 0=0 := by simp [Q,Complementarity.normalizedDerivative,hz]
    exact (cubic_nonsimple (H L.ker) (hQ.compHom L.ker.subtype.toAddMonoidHom) hQ0
      (hdQ.compHom L.ker.subtype.toAddMonoidHom) hsub).1
  rw [factor_rows L u hu P (show (0:V)∈L.ker from L.ker.zero_mem) hc]
  norm_num only [dyadic,one_div_pow,show (2:ℚ)^3=8 by norm_num]
  linarith

private theorem classical_coarse_no_factor (H : ClassicalNonsimpleCubic V) {P : V → 𝕋}
    (hp : HasDegreeLE 4 P) (hz : P 0=0) (h₂ : ∀ x,P x+P x=0)
    (hn : TopForm.alternating hp (zero_double_degree h₂ 2)≠0)
    (hY : ∀ Y : Submodule 𝔽 V, codim Y=1 → restrict (TopForm.alternating hp (zero_double_degree h₂ 2)) Y≠0) :
    -1579/8192 ≤ 1-2*halfProbability 3 P := by
  let hd := zero_double_degree h₂ 2
  let F := TopForm.alternating hp hd
  let S := fun a => IsSimple (F.curryLeft a)
  let Z := fun a => HasDegreeLE 0 (fun x => deriv P a x + deriv P a x)
  have ht := quartic_table H hp hz hd
  change -7/64 - 4/64*dyadic (codim (TopForm.multilinear hd).curryLeft.ker) -
    3/64*uniformFraction S - 6/64*uniformFraction (fun a => Z a ∧ S a) ≤ _ at ht
  have hm : uniformFraction S ≤ 19/128 := by
    have h := no_factor_contraction_density (r:=1) F hn hY
    have hf : uniformFraction S ≤ uniformFraction (Eligible F) := by
      unfold uniformFraction; gcongr; exact Or.inr
    exact hf.trans (h.trans (by norm_num [rho,dyadic]))
  have hx : uniformFraction (fun a => Z a ∧ S a) ≤ uniformFraction S := by
    unfold uniformFraction; gcongr; exact And.right
  have hZ : dyadic (codim (TopForm.multilinear hd).curryLeft.ker) ≤ 1 :=
    (dyadic_antitone (Nat.zero_le _)).trans (by norm_num [dyadic])
  linarith

theorem classical_quartic_nonsimple_coarse (H : AllNonsimpleCubic.{u}) {P : V → 𝕋}
    (hp : HasDegreeLE 4 P) (hz : P 0=0) (h₂ : ∀ x,P x+P x=0)
    (hn : TopForm.alternating hp (zero_double_degree h₂ 2)≠0)
    (hs : ¬ IsSimple (TopForm.alternating hp (zero_double_degree h₂ 2))) :
    -1579/8192 ≤ 1-2*halfProbability 3 P := by
  by_cases hy : ∃ Y : Submodule 𝔽 V, codim Y=1 ∧ restrict (TopForm.alternating hp (zero_double_degree h₂ 2)) Y=0
  · obtain ⟨Y,hY,hv⟩ := hy
    exact (by norm_num : (-1579/8192 : ℚ) ≤ -77/512).trans (classical_coarse_factor H hp hz h₂ hn hs Y hY hv)
  · exact classical_coarse_no_factor (H V) hp hz h₂ hn (fun Y hY hv => hy ⟨Y,hY,hv⟩)

theorem classical_quartic_global (H : AllNonsimpleCubic.{u}) {P : V → 𝕋} (hp : HasDegreeLE 4 P)
    (hz : P 0=0) (h₂ : ∀ x,P x+P x=0) : -59/256 ≤ 1-2*halfProbability 3 P := by
  let hd := zero_double_degree h₂ 2
  by_cases hs : TopForm.alternating hp hd = 0 ∨ IsSimple (TopForm.alternating hp hd)
  · have h := simple_upper (m:=0) hp hd hs
    norm_num [target,RankProducts.factorBlock,Finset.prod_range_succ] at h
    linarith
  · push Not at hs
    exact (by norm_num : (-59/256 : ℚ) ≤ -1579/8192).trans
      (classical_quartic_nonsimple_coarse H hp hz h₂ hs.1 hs.2)

omit [Fintype V] in
theorem quartic_top_lower_error {P C R : V → 𝕋} (hp : HasDegreeLE 4 P)
    (hd : HasDegreeLE 2 (fun x => P x+P x)) (hC : HasDegreeLE 4 C) (h₂ : ∀ x,C x+C x=0)
    (hs : ∀ x, P x=C x+R x) (hR : HasDegreeLE 3 R) :
    TopForm.alternating hp hd=TopForm.alternating hC (zero_double_degree h₂ 2) := by
  ext v
  simp only [TopForm.alternating_apply,show P=(fun x => C x+R x) from funext hs,cubeDiff_add,
    hasDegreeLE_iff_cubeDiff.mp hR (List.ofFn v) (by simp) 0,add_zero]

private theorem quartic_toggle (L : V →ₗ[𝔽] 𝔽) {u : V} (hu : L u=1) (Q : V → 𝕋) (f : V → 𝔽)
    (he : ∀ v : Fin 3 → V, cubeDiff (List.ofFn v) Q 0=ClassicalPhases.embed (cubeDiff (List.ofFn v) f 0)) :
    1-2*halfProbability 3 (fun x => Q x+lift L.toAddMonoidHom 3 x) =
      5/7*(1-2*booleanProbability 3 f) + 1/28*(1-2*booleanProbability 3 (fun z : L.ker => f z.val)) := by
  let A := fun v : Fin 3 → V => decide (successes f v)
  let Z := ones (rowForm L 3)
  have htag (v : Fin 3 → V) : Z v = true ↔ tag L v = 1 := by
    simp only [Z,ones,decide_eq_true_eq,rowForm_one_iff]; exact funext_iff.symm
  have hhit : hit 3 (fun x => Q x+lift L.toAddMonoidHom 3 x) = symDiff A Z := by
    funext v
    rw [Bool.eq_iff_iff]
    simp only [hit,decide_eq_true_eq,RankOneRows.toggle_pointwise (d:=2) L hu Q he,symDiff,A]
    by_cases h : tag L v=1
    · rw [(htag v).mpr h,ite_eq_left h]
      by_cases hf : successes f v <;> simp [hf]
    · have hZ : Z v=false := Bool.eq_false_iff.mpr (fun hz => h ((htag v).mp hz))
      simp [h,hZ]
  have hmA : mass A=booleanProbability 3 f := by
    simp only [mass_eq_uniformFraction,A,decide_eq_true_eq,booleanProbability]
  have hLn : L≠0 := by intro h; simp [h] at hu
  have hmZ : mass Z = 1/8 := by unfold Z; rw [row_mass L hLn]; norm_num [dyadic]
  have hj : 7*mass (joint A Z) = booleanProbability 3 f -
      booleanProbability 3 (fun z : L.ker => f z.val)/8 := by
    have h := clipped_joint_identity (c:=3) L hu f (1 : Point 3) one_ne_zero
    simp only [mass_eq_uniformFraction,joint,Bool.and_eq_true,A,decide_eq_true_eq,htag]
    norm_num only [show (2:ℚ)^3=8 by norm_num,show (8:ℚ)-1=7 by norm_num,and_comm] at h
    exact h
  rw [halfProbability_eq_mass,hhit,symDiff_mass,hmA,hmZ]
  linarith

/-- A rank-one genuinely quadratic double reduces the quartic to
a classical quartic plus an eighth-linear row at the tested order. -/
theorem quartic_rank_one (H : AllNonsimpleCubic.{u}) {P : V → 𝕋} (hp : HasDegreeLE 4 P)
    (hz : P 0=0) (hd : HasDegreeLE 2 (fun x => P x+P x)) (hnD : ¬HasDegreeLE 1 (fun x => P x+P x))
    (hn : TopForm.alternating hp hd≠0) (hs : ¬IsSimple (TopForm.alternating hp hd))
    (hr : codim (TopForm.multilinear hd).curryLeft.ker=1) : -8367/57344 ≤ 1-2*halfProbability 3 P := by
  obtain ⟨L,u,Q,hu,_,hQ0,hQ,hdQ,hP⟩ := split_rank_one (t:=0) hp hz hd hnD _ hr rfl
  obtain ⟨C,J,hC,hJ,hC0,_,h₂,hQJ⟩ := split_double_on_space Q hQ hdQ (by decide) hQ0
  let f := binaryPhase C
  have hsP (x : V) : P x=C x+(J x+lift L.toAddMonoidHom 3 x) := by
    rw [hP,hQJ,add_assoc]
  have htop := quartic_top_lower_error hp hd hC h₂ hsP (hJ.succ.add (lift_degree _ hu _))
  have hc := classical_quartic_nonsimple_coarse H hC hC0 h₂ (htop ▸ hn) (htop ▸ hs)
  have hk := classical_quartic_global H (hC.compHom L.ker.subtype.toAddMonoidHom) hC0
    (fun w : L.ker => h₂ w.val)
  change -59/256 ≤ 1-2*halfProbability 3 (fun z : L.ker => C z.val) at hk
  have hf : booleanProbability 3 f=halfProbability 3 C := (halfProbability_eq_hitFraction h₂ 3).symm
  have hfK : booleanProbability 3 (fun z : L.ker => f z.val)=halfProbability 3 (fun z : L.ker => C z.val) :=
    (halfProbability_eq_hitFraction (fun z : L.ker => h₂ z.val) 3).symm
  have hQcube (v : Fin 3 → V) : cubeDiff (List.ofFn v) Q 0=embed (cubeDiff (List.ofFn v) f 0) := by
    rw [show Q=(fun x => C x+J x) from funext hQJ,cubeDiff_add]
    simp only [hasDegreeLE_iff_cubeDiff.mp hJ (List.ofFn v) (by simp) 0,add_zero]
    exact (embed_binary_cube h₂ _ _).symm
  rw [show P=_ from funext hP,quartic_toggle L hu Q f hQcube,hf,hfK]
  linarith

/-- Effective nonclassical quartics in the complementary class satisfy
the required n₄ bound in every contraction rank. -/
theorem effective_quartic (H : AllNonsimpleCubic.{u}) {P : V → 𝕋} (hp : HasDegreeLE 4 P)
    (hz : P 0=0) (hd : HasDegreeLE 2 (fun x => P x+P x)) (hnD : ¬HasDegreeLE 1 (fun x => P x+P x))
    {e : V} (hPe : ∀ x, P (x+e)=P e-P x) (hn : TopForm.alternating hp hd≠0)
    (hs : ¬IsSimple (TopForm.alternating hp hd)) : -4795/32768 ≤ 1-2*halfProbability 3 P := by
  let B := TopForm.multilinear hd
  let k := codim B.curryLeft.ker
  have hk : 0<k := by
    by_contra! h
    have hr := codim_add_finrank B.curryLeft.ker
    have htop : B.curryLeft.ker=⊤ := Submodule.eq_top_of_finrank_eq (by dsimp [k] at h; omega)
    have hb : B=0 := by
      ext v
      have hv : v 0 ∈ B.curryLeft.ker := by rw [htop]; trivial
      change B.curryLeft (v 0)=0 at hv
      simpa [MultilinearMap.curryLeft_apply] using MultilinearMap.congr_fun hv (Fin.tail v)
    exact hnD ((TopForm.multilinear_eq_zero_iff hd).mp hb)
  by_cases hk1 : k=1
  · exact (by norm_num : (-4795/32768:ℚ) ≤ -8367/57344).trans (quartic_rank_one H hp hz hd hnD hn hs hk1)
  have hk2 : 2≤k := by omega
  by_cases hY : ∃ Y : Submodule 𝔽 V, codim Y=1 ∧ restrict (TopForm.alternating hp hd) Y=0
  · obtain ⟨Y,hy,h0⟩ := hY
    exact (by norm_num : (-4795/32768:ℚ) ≤ -63/512).trans
      (quartic_factor_rank_ge_two (fun Y => H Y) hp hz hd hPe hn hs Y hy h0 hk2)
  · exact (by norm_num : (-4795/32768:ℚ) ≤ -1195/8192).trans
      (quartic_no_factor (H V) hp hz hd hn (fun Y hy h0 => hY ⟨Y,hy,h0⟩) hk2)

def ClassicalNonsimpleQuartic (V : Type*) [AddCommGroup V] [Module 𝔽 V] [Fintype V] : Prop :=
  ∀ (f : V → 𝔽) (hf : HasDegreeLE 4 f), f 0=0 → bitForm hf≠0 → ¬IsSimple (bitForm hf) →
    -4795/32768 ≤ 1-2*hitFraction 3 f

/-- For all complementary quartics only the Boolean nonsimple cubic and
quartic estimates in Appendix A remain. The splitting and all effective
nonclassical branches are proved above. -/
theorem quartic_of_classical (H : AllNonsimpleCubic.{u}) (H₄ : ClassicalNonsimpleQuartic V) : BiasAt V 0 := by
  intro P hp hd hz hcomp hn hs
  obtain ⟨e,_,he⟩ := hcomp
  by_cases hD : HasDegreeLE 1 (fun x => P x+P x)
  · obtain ⟨C,J,hC,hJ,hC0,_,h₂,hsplit⟩ := split_double_on_space P hp hD (by decide) hz
    have ht := quartic_top_lower_error hp hd hC h₂ hsplit hJ.succ
    let f := binaryPhase C
    have hf : HasDegreeLE 4 f := binaryPhase_degree hC h₂
    have hf0 : f 0=0 := by simp [f,binaryPhase,hC0]
    have hfF : TopForm.alternating hC (zero_double_degree h₂ 2)=bitForm hf := by
      ext v
      rw [TopForm.alternating_apply,bitForm_apply,← embed_binary_cube h₂,bit_embed]
    have hc := H₄ f hf hf0 (ht.trans hfF ▸ hn) (ht.trans hfF ▸ hs)
    have heq : halfProbability 3 P=halfProbability 3 C := by
      unfold halfProbability; congr 1; funext v
      rw [show P=(fun x => C x+J x) from funext hsplit,cubeDiff_add]
      simp only [hasDegreeLE_iff_cubeDiff.mp hJ (List.ofFn v) (by simp) 0,add_zero]
    change biasFloor 0 ≤ 1-2*halfProbability 3 P
    rw [heq,halfProbability_eq_hitFraction h₂]
    exact hc
  · exact effective_quartic H hp hz hd hD he hn hs

end AffineEvenCounts.ValuationOne.Quartic
