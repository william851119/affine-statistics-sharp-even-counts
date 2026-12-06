module

public import ValuationOne
public import ValuationOneRankDomination
public import ClassicalCircle
public import HyperplaneLift
import Mathlib.Tactic.Linarith

/-! The three residual-top cases at contraction rank one and two in §5.2
of the every-even-count theorem. -/

@[expose] public section
namespace AffineEvenCounts.ValuationOne.SmallRank
open ClassicalPhases HyperplaneLift Residuals RankDomination
local notation "𝔽" => ZMod 2
local notation "𝕋" => AddCircle (1 : ℝ)
open scoped Classical
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

noncomputable def hit (c : ℕ) (P : V → 𝕋) (v : Fin c → V) : Bool :=
  decide (cubeDiff (List.ofFn v) P 0=half)

omit [Module 𝔽 V] in
theorem halfProbability_eq_mass [Fintype V] (c : ℕ) (P : V → 𝕋) :
    halfProbability c P = mass (hit c P) := by
  simp only [mass_eq_uniformFraction,hit,decide_eq_true_eq,halfProbability]

omit [Module 𝔽 V] in
private theorem near_top_torsion {d : ℕ} {Q : V → 𝕋}
    (hd : HasDegreeLE d (fun x => Q x+Q x)) (v : Fin (d+1) → V) :
    cubeDiff (List.ofFn v) Q 0 + cubeDiff (List.ofFn v) Q 0 = 0 := by
  have h := hasDegreeLE_iff_cubeDiff.mp hd (List.ofFn v) (by simp) 0
  rw [cubeDiff_add] at h
  exact h

private noncomputable def quarter (d : ℕ) := dyadicPhase (d+2) ((-2 : ℤ)^d)

private theorem double_quarter (d : ℕ) : quarter d + quarter d=half := by
  rw [quarter, ← map_add]
  convert dyadicPhase_odd d 1 1 (by decide) using 2
  push_cast
  ring

private theorem lift_at_near_top {d : ℕ} (L : V →ₗ[𝔽] 𝔽) {e : V} (he : L e=1)
    (v : Fin (d+1) → V) :
    cubeDiff (List.ofFn v) (lift L.toAddMonoidHom (d+2)) 0 =
      if ones (rowForm L (d+1)) v then quarter d else 0 := by
  let ds := List.ofFn (fun i : Fin d => v i.succ)
  have hv : List.ofFn v = v 0 :: ds := List.ofFn_succ
  have hall : allOne L.toAddMonoidHom (v 0::ds) = true ↔ ∀ i, L (v i)=1 := by
    rw [← hv]; simp [allOne,List.all_eq_true,List.mem_ofFn,-List.ofFn_succ]
    exact forall_congr' fun _ => decide_eq_true_iff
  rw [hv,cube_lift L.toAddMonoidHom he]
  simp only [ones,decide_eq_true_eq,rowForm_one_iff,hall,map_zero,ite_true,ds,List.length_ofFn]
  split_ifs <;> simp [quarter]

/-- One removed pure power deletes precisely the all-one row, equation (14). -/
theorem hit_one_row {d : ℕ} (L : V →ₗ[𝔽] 𝔽) {e : V} (he : L e=1)
    (Q : V → 𝕋) (hd : HasDegreeLE d (fun x => Q x+Q x)) :
    hit (d+1) (fun x => Q x+lift L.toAddMonoidHom (d+2) x) =
      clip (hit (d+1) Q) (ones (rowForm L (d+1))) := by
  funext v
  have hq : quarter d ≠ 0 := fun h => half_ne_zero (by simpa [h] using (double_quarter d).symm)
  have hqh : quarter d ≠ half := fun h => half_ne_zero
    (by simpa [h,half_add_half] using (double_quarter d).symm)
  rcases TopForm.torsion_cases (near_top_torsion hd v) with hz | hz <;>
    cases hL : ones (rowForm L (d+1)) v <;>
    simp [hit,clip,cubeDiff_add,lift_at_near_top L he,hz,hL,hqh,hq,half_ne_zero.symm,-List.ofFn_succ]

/-- Two independent rows yield the signed inclusion–exclusion event (15).
The pointwise formula holds before any rank assumption on the rows. -/
theorem hit_two_rows {d : ℕ} (L K : V →ₗ[𝔽] 𝔽) {e : V} (hL : L e=1) (hK : K e=1)
    (Q : V → 𝕋) (hd : HasDegreeLE d (fun x => Q x+Q x)) :
    hit (d+1) (fun x => Q x+lift L.toAddMonoidHom (d+2) x+lift K.toAddMonoidHom (d+2) x) =
      twoRows (hit (d+1) Q) (ones (rowForm L (d+1))) (ones (rowForm K (d+1))) := by
  funext v
  have hq : quarter d ≠ 0 := fun h => half_ne_zero (by simpa [h] using (double_quarter d).symm)
  have hqh : quarter d ≠ half := fun h => half_ne_zero
    (by simpa [h,half_add_half] using (double_quarter d).symm)
  rcases TopForm.torsion_cases (near_top_torsion hd v) with hz | hz <;>
    cases hl : ones (rowForm L (d+1)) v <;> cases hk : ones (rowForm K (d+1)) v <;>
    simp [hit,twoRows,joint,symDiff,cubeDiff_add,lift_at_near_top L hL,lift_at_near_top K hK,
      hz,hl,hk,hqh,hq,half_ne_zero.symm,add_assoc,double_quarter,half_add_half,-List.ofFn_succ]

theorem lower_degree_event {d : ℕ} (Q : V → 𝕋) (hQ : HasDegreeLE (d+1) Q) :
    hit (d+1) Q = ones (TopForm.multilinear hQ) := by
  funext v
  rcases TopForm.torsion_cases (TopForm.rooted_add_self hQ v) with h | h <;>
    change cubeDiff (List.ofFn v) Q 0 = _ at h <;>
    change decide (cubeDiff (List.ofFn v) Q 0=half) = decide (TopForm.bit (cubeDiff (List.ofFn v) Q 0)=1) <;>
    rw [h] <;> simp [half_ne_zero.symm]

theorem lower_degree_half [Fintype V] {d : ℕ} (Q : V → 𝕋) (hQ : HasDegreeLE (d+1) Q) :
    halfProbability (d+1) Q ≤ 1/2 := by
  rw [halfProbability_eq_mass,lower_degree_event Q hQ]
  exact ones_le_half _

private theorem eq_of_bit_eq {x y : 𝕋} (hx : x+x=0) (hy : y+y=0) (h : TopForm.bit x = TopForm.bit y) :
    x=y := by
  rcases TopForm.torsion_cases hx with rfl|rfl <;> rcases TopForm.torsion_cases hy with rfl|rfl <;>
    simp_all

/-- A simple top form leaves, below its kernel-indicator component, a
lower-degree circle-valued polynomial and hence a genuine multilinear
perturbation at order r−1. -/
theorem simple_event [FiniteDimensional 𝔽 V] {d : ℕ} {P : V → 𝕋}
    (hp : HasDegreeLE (d+2) P) (hd : HasDegreeLE d (fun x => P x+P x))
    (hs : AlternatingForms.IsSimple (TopForm.alternating hp hd)) :
    ∃ (π : V →ₗ[𝔽] Point (d+2)), Function.Surjective π ∧
      ∃ G : ScalarForm V (d+1), hit (d+1) P = symDiff (rankEvent π (d+1)) (ones G) := by
  let F := TopForm.alternating hp hd
  obtain ⟨π,hπ,hker⟩ := quotient_with_kernel (AlternatingForms.radical F) hs.2
  let C := fun x => embed (kernelIndicator π x)
  have hC : HasDegreeLE (d+2) C := SmallSupport.degree_map (kernel_degree π) embed
  obtain ⟨hsπ,hKπ⟩ := kernel_form_properties π hπ
  have hF := AlternatingForms.eq_of_simple_radical_eq F _ hs hsπ (hKπ.trans hker).symm
  have htop (v : Fin (d+2) → V) : cubeDiff (List.ofFn v) P 0 = cubeDiff (List.ofFn v) C 0 := by
    apply eq_of_bit_eq (TopForm.rooted_add_self hp v) (TopForm.rooted_add_self hC v)
    have h := congrArg (fun f : AlternatingForms.Form V (d+2) => f v) hF
    change TopForm.bit (cubeDiff (List.ofFn v) P 0) = bitForm (kernel_degree π) v at h
    rw [bitForm_apply] at h
    simpa only [TopForm.rooted,C,cubeDiff_map,bit_embed] using h
  let Q := fun x => P x-C x
  have hQ : HasDegreeLE (d+1) Q := by
    apply (TopForm.multilinear_eq_zero_iff (hp.sub hC)).mp
    ext v
    change TopForm.bit (cubeDiff (List.ofFn v) (fun x => P x-C x) 0)=0
    rw [cubeDiff_sub]
    exact TopForm.bit_eq_zero_iff.mpr (sub_eq_zero.mpr (htop v))
  refine ⟨π,hπ,TopForm.multilinear hQ,?_⟩
  rw [← lower_degree_event Q hQ]
  funext v
  have hbit := TopForm.torsion_cases (TopForm.rooted_add_self hQ v)
  change cubeDiff (List.ofFn v) Q 0=0 ∨ cubeDiff (List.ofFn v) Q 0=half at hbit
  have hP : cubeDiff (List.ofFn v) P 0 =
      cubeDiff (List.ofFn v) Q 0 + embed (if projected π v then 1 else 0) := by
    change _ = cubeDiff _ (fun x => P x-C x) 0 + _
    rw [cubeDiff_sub]
    have hcv : cubeDiff (List.ofFn v) C 0 = embed (if projected π v then 1 else 0) := by
      unfold C; rw [cubeDiff_map]; exact congrArg embed (kernel_cube π v)
    simp only [← hcv, sub_add_cancel]
  simp only [hit,rankEvent,symDiff]
  rw [hP]
  rcases hbit with h | h <;> by_cases hπv : projected π v <;>
    simp [h,hπv,embed_one,half_add_half,half_ne_zero.symm,-List.ofFn_succ]

theorem basis_one_less (c : ℕ) : RankProducts.basisProbability (c+1) c = target (c+1) := by
  rw [Nat.add_comm c 1,RankProducts.basisProbability_eq_block,target,RankProducts.factorBlock_append]
  norm_num [RankProducts.factorBlock]
  ring

private theorem row_dyadic (m : ℕ) : dyadic (m+3) = 2*dyadic (m+4) := by
  rw [dyadic_succ (m+3)]; ring

private theorem joint_hit_lower [Fintype V] [FiniteDimensional 𝔽 V] {d : ℕ} (L : V →ₗ[𝔽] 𝔽)
    {e : V} (hL : L e=1) {Q : V → 𝕋} (hp : HasDegreeLE (d+2) Q)
    (hd : HasDegreeLE d (fun x => Q x+Q x)) (hz : Q 0=0) (he : ∀ x, Q (x+e)=Q e-Q x)
    (hn : TopForm.alternating hp hd ≠ 0) :
    dyadic (d+1) * (target (d+2)/3) ≤ mass (joint (hit (d+1) Q) (ones (rowForm L (d+1)))) := by
  simp only [mass_eq_uniformFraction,joint,hit,ones,Bool.and_eq_true,decide_eq_true_eq,rowForm_one_iff]
  simpa only [and_comm] using conditional_quadratic_joint d L e hL Q hp hd hz he hn

private theorem simple_one [Fintype V] {m : ℕ} {Q : V → 𝕋} (hp : HasDegreeLE (m+4) Q)
    (hd : HasDegreeLE (m+2) (fun x => Q x+Q x)) (hs : AlternatingForms.IsSimple (TopForm.alternating hp hd))
    (L : V →ₗ[𝔽] 𝔽) (hL : L ≠ 0) :
    mass (clip (hit (m+3) Q) (ones (rowForm L (m+3)))) ≤ target (m+4) * (1 - dyadic (m+3)) := by
  obtain ⟨π,hπ,G,hG⟩ := simple_event hp hd hs
  have hr : Module.finrank 𝔽 (Point (m+4)) = m+4 := Module.finrank_fin_fun 𝔽
  have hβ : RankProducts.basisProbability (Module.finrank 𝔽 (Point (m+4))) (m+3) = target (m+4) := by
    rw [hr]; exact basis_one_less (m+3)
  have hpt := target_gt_nine_sixteenths (r := m+4) (by omega)
  rw [hG,← hβ]
  exact one_row_bound π hπ (by rw [hr]; omega) G L hL (by rw [hβ]; linarith)

private theorem simple_two [Fintype V] {m : ℕ} {Q : V → 𝕋} (hp : HasDegreeLE (m+4) Q)
    (hd : HasDegreeLE (m+2) (fun x => Q x+Q x)) (hs : AlternatingForms.IsSimple (TopForm.alternating hp hd))
    (L K : V →ₗ[𝔽] 𝔽) (hL : L ≠ 0) (hK : K ≠ 0) (hLK : Function.Surjective (L.prod K)) :
    mass (twoRows (hit (m+3) Q) (ones (rowForm L (m+3))) (ones (rowForm K (m+3)))) ≤
      target (m+4) * (1 - 2*dyadic (m+3) + 2*(dyadic (m+3))^2) := by
  obtain ⟨π,hπ,G,hG⟩ := simple_event hp hd hs
  have hr : Module.finrank 𝔽 (Point (m+4)) = m+4 := Module.finrank_fin_fun 𝔽
  have hβ : RankProducts.basisProbability (Module.finrank 𝔽 (Point (m+4))) (m+3) = target (m+4) := by
    rw [hr]; exact basis_one_less (m+3)
  have hpt := target_gt_nine_sixteenths (r := m+4) (by omega)
  rw [hG,← hβ]
  exact two_row_bound π hπ (by rw [hr]; omega) G L K hL hK hLK (by rw [hβ]; linarith)

/-- Rank-one residual branch of §5.2. Only the nonsimple alternating
bias estimate from Proposition 2.1 is needed externally. -/
theorem one_row_envelope [Fintype V] {m : ℕ} {Q : V → 𝕋} (hp : HasDegreeLE (m+4) Q)
    (hd : HasDegreeLE (m+2) (fun x => Q x+Q x)) (hz : Q 0=0)
    {e : V} (he : ∀ x, Q (x+e)=Q e-Q x) (L : V →ₗ[𝔽] 𝔽) (hL : L e=1)
    (hb : TopForm.alternating hp hd ≠ 0 → ¬ AlternatingForms.IsSimple (TopForm.alternating hp hd) →
      biasFloor m ≤ 1-2*halfProbability (m+3) Q) :
    LowRankEnvelope m (halfProbability (m+3) (fun x => Q x+lift L.toAddMonoidHom (m+4) x)) := by
  have hLn : L ≠ 0 := by intro h; simp [h] at hL
  rw [halfProbability_eq_mass,hit_one_row L hL Q hd]
  by_cases hzero : TopForm.alternating hp hd=0
  · right; right; right
    have hl := lower_degree_half Q ((TopForm.alternating_eq_zero_iff hp hd).mp hzero)
    rw [halfProbability_eq_mass] at hl
    rw [clip_mass]
    nlinarith [mass_nonneg (joint (hit (m+3) Q) (ones (rowForm L (m+3)))),sq_nonneg (2*dyadic (m+4))]
  by_cases hs : AlternatingForms.IsSimple (TopForm.alternating hp hd)
  · right; left; rw [← row_dyadic]; exact simple_one hp hd hs L hLn
  · left
    have h₁ := hb hzero hs
    have h₂ := joint_hit_lower L hL hp hd hz he hzero
    rw [halfProbability_eq_mass] at h₁
    rw [clip_mass,← row_dyadic]
    linarith

/-- Rank-two residual branch, including the exact independent-row overlap
and the second joint lower bound in the nonsimple case. -/
theorem two_row_envelope [Fintype V] {m : ℕ} {Q : V → 𝕋} (hp : HasDegreeLE (m+4) Q)
    (hd : HasDegreeLE (m+2) (fun x => Q x+Q x)) (hz : Q 0=0)
    {e : V} (he : ∀ x, Q (x+e)=Q e-Q x) (L K : V →ₗ[𝔽] 𝔽) (hL : L e=1) (hK : K e=1)
    (hLK : Function.Surjective (L.prod K))
    (hb : TopForm.alternating hp hd ≠ 0 → ¬ AlternatingForms.IsSimple (TopForm.alternating hp hd) →
      biasFloor m ≤ 1-2*halfProbability (m+3) Q) :
    LowRankEnvelope m (halfProbability (m+3)
      (fun x => Q x+lift L.toAddMonoidHom (m+4) x+lift K.toAddMonoidHom (m+4) x)) := by
  have hLn : L ≠ 0 := by intro h; simp [h] at hL
  have hKn : K ≠ 0 := by intro h; simp [h] at hK
  rw [halfProbability_eq_mass,hit_two_rows L K hL hK Q hd]
  by_cases hzero : TopForm.alternating hp hd=0
  · right; right; right
    have hl := lower_degree_half Q ((TopForm.alternating_eq_zero_iff hp hd).mp hzero)
    rw [halfProbability_eq_mass] at hl
    rw [twoRows_mass,joint_row_mass L K hLK,← row_dyadic]
    linarith [mass_nonneg (joint (hit (m+3) Q) (ones (rowForm L (m+3)))),
      mass_nonneg (joint (hit (m+3) Q) (ones (rowForm K (m+3))))]
  by_cases hs : AlternatingForms.IsSimple (TopForm.alternating hp hd)
  · right; right; left; rw [← row_dyadic]; exact simple_two hp hd hs L K hLn hKn hLK
  · left
    have h₁ := hb hzero hs
    have h₂ := joint_hit_lower L hL hp hd hz he hzero
    have h₃ := joint_hit_lower K hK hp hd hz he hzero
    have hq : dyadic (m+3) ≤ 1/8 :=
      (dyadic_antitone (show 3 ≤ m+3 by omega)).trans (by norm_num [dyadic])
    have hp' := target_gt_nine_sixteenths (r := m+4) (by omega)
    have hmul := mul_le_mul_of_nonneg_left
      (show dyadic (m+3) ≤ target (m+4)/3 by linarith) (dyadic_pos (m+3)).le
    rw [halfProbability_eq_mass] at h₁
    rw [twoRows_mass,joint_row_mass L K hLK,← row_dyadic]
    linarith

end AffineEvenCounts.ValuationOne.SmallRank
