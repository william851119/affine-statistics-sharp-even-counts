module

public import NonclassicalReduction
public import RankOneRows
public import RowEstimates
public import PurePowerLift
public import ClassicalInduction
import Mathlib.Tactic.Linarith

/-! The hyperplane-radical branch of the nonclassical induction. -/

@[expose] public section
namespace AffineEvenCounts.Nonclassical
open scoped Classical
open HyperplaneRows RankOneRows ClassicalPhases
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

private theorem beta_union_bound (r c : ℕ) (hc : c ≤ r) :
    1-((2:ℚ)^c-1)/2^r ≤ beta r c := by
  induction c with
  | zero => simp [beta]
  | succ c ih =>
    have hstep : beta r (c+1) = beta r c * (1-(2:ℚ)^c/2^r) := by
      simp only [beta,Finset.prod_range_succ]
    rw [hstep,pow_succ]
    have hpos : 0 ≤ 1-(2:ℚ)^c/2^r :=
      sub_nonneg.mpr ((div_le_one (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) (by omega)))
    have ha : 0 ≤ ((2:ℚ)^c-1)/2^r := by
      apply div_nonneg _ (by positivity)
      exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have hb : 0 ≤ (2:ℚ)^c/2^r := by positivity
    have he : 1-((2:ℚ)^c*2-1)/2^r =
        1-((2:ℚ)^c-1)/2^r-(2:ℚ)^c/2^r := by ring
    rw [he]
    exact (show _ ≤ (1-((2:ℚ)^c-1)/2^r)*(1-(2:ℚ)^c/2^r) by
      nlinarith only [mul_nonneg ha hb]).trans (mul_le_mul_of_nonneg_right (ih (by omega)) hpos)

private theorem parameter_bounds {r c : ℕ} (hcr : c+2 ≤ r) :
    3/4 ≤ beta r c ∧ 4 * (1/(2:ℚ)^r) ≤ 1/(2:ℚ)^c := by
  have hp : (2:ℚ)^c*4 ≤ 2^r := by
    simpa only [pow_add, show (2:ℚ)^2=4 by norm_num] using
      (pow_le_pow_right₀ (show (1:ℚ)≤2 by norm_num) hcr)
  constructor
  · apply le_trans _ (beta_union_bound r c (by omega))
    have h : ((2:ℚ)^c-1)/2^r ≤ 1/4 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      linarith
    linarith
  · rw [mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith

private theorem row_bounds {r c : ℕ} (hc : 2≤c) (hcr : c+2≤r)
    (L : V →ₗ[𝔽] 𝔽) {e : V} (he : L e=1) (f : V → 𝔽) (hf : HasDegreeLE r f) :
    uniformFraction (fun u : Fin c → V => tag L u ≠ 1 ∧ successes f u) ≤ beta r c * (1-2/2^r) ∧
    uniformFraction (fun u : Fin c → V => if tag L u=1 then ¬successes f u else successes f u)
      ≤ beta r c * (1-2/2^r) := by
  have hB := sharp_hitFraction hc hcr hf
  have hK := sharp_hitFraction hc hcr (SmallSupport.degree_comp hf L.ker.subtype.toAddMonoidHom)
  have hn := clip_toggle hc L he f hB hK
  have htag (u : Fin c → V) : tag L u = 1 ↔ ∀ i, L (u i)=1 := funext_iff
  have hclip (u : Fin c → V) : (tag L u ≠ 1 ∧ successes f u) ↔
      (successes f u ∧ ¬∀ i, L (u i)=1) :=
    (and_congr_left (fun _ => not_congr (htag u))).trans and_comm
  have htog (u : Fin c → V) : (if tag L u=1 then ¬successes f u else successes f u) ↔
      (successes f u ↔ ¬∀ i, L (u i)=1) := by
    by_cases h : tag L u=1
    · simp [h, (htag u).mp h]
    · have hh : ¬∀ i, L (u i)=1 := fun z => h ((htag u).mpr z)
      simp [h,hh]
  simp_rw [hclip,htog]
  obtain ⟨hp,hscale⟩ := parameter_bounds hcr
  have hh : 0 ≤ 1/(2:ℚ)^r := by positivity
  constructor
  · apply hn.1.trans
    have hsmall : 2*(1/(2:ℚ)^r) ≤ 1/(2:ℚ)^c := by linarith
    rw [mul_comm (1-_)]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply sub_le_sub_left
    simpa only [mul_one_div] using hsmall
  · apply hn.2.trans
    have h₁ := mul_nonneg (show 0 ≤ 2*beta r c-1 by linarith) (sub_nonneg.mpr hscale)
    have h₂ := mul_nonneg hh (show 0 ≤ 6*beta r c-4 by linarith)
    simp only [div_eq_mul_inv, one_mul] at h₁ h₂ ⊢
    nlinarith only [h₁,h₂]

/-- Fully discharged codimension-one step, for every binary vector space. -/
theorem rank_one_step : RankOneStep V := by
  intro c t r P hcr hct h0 hp hd hn K hcod hmem ih
  obtain ⟨L,e,Q,he,_,hq0,hq,hqd,hP⟩ := HyperplaneLift.split_rank_one hp h0 hd hn K hcod
    (ker_eq_of_low_directions hd K hmem)
  unfold strongBound
  rw [show P = _ from funext hP]
  by_cases ht : c=t
  · subst t
    obtain ⟨f,hf,_,h⟩ := low_probability_toggled (d := c+1) L he Q hq hq0 hqd (by omega)
    rw [h]
    exact (row_bounds (by omega) (by omega) L he f hf).2
  · have hhigh : c+3 ≤ t+2 := by omega
    by_cases hl : HasDegreeLE (c+1) (double Q)
    · obtain ⟨f,hf,_,h⟩ := high_probability_clipped (d := c+1) hhigh L he Q hq hq0 hl (by omega)
      rw [h]
      exact (row_bounds (by omega) (by omega) L he f hf).1
    · have hhi := high_probability_le_residual hhigh L he Q
        (show HasDegreeLE (t+2-1) (fun x => Q x+Q x) from hqd)
      exact hhi.trans (ih Q hq0 hq hqd hl)

end AffineEvenCounts.Nonclassical
