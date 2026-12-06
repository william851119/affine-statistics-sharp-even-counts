module

public import ValuationOneSmallRank
public import ValuationOneCubic
public import ValuationOneContractionRank
public import CharacteristicResidual

/-! The valuation-one reduction for the finite affine intersection statistic. -/

@[expose] public section
namespace AffineEvenCounts.ValuationOne

open Residuals RankDomination SmallRank

local notation "𝔽" => ZMod 2

/-- The nonsimple alternating case of Proposition 2.1, for complementary phases. -/
def NonsimpleBias (V : Type*) [AddCommGroup V] [Module 𝔽 V] [Fintype V] : Prop :=
  ∀ (m : ℕ) (P : Phase V) (hp : HasDegreeLE (m+4) P)
    (hd : HasDegreeLE (m+2) (fun x => P x+P x)), P 0=0 →
    (∃ e : V, e ≠ 0 ∧ ∀ x, P (x+e)=P e-P x) →
    TopForm.alternating hp hd ≠ 0 → ¬ AlternatingForms.IsSimple (TopForm.alternating hp hd) →
    biasFloor m ≤ 1-2*halfProbability (m+3) P

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

theorem admissible_cubic_upper {P : Phase V} (hP : Admissible 3 P) :
    halfProbability 2 P ≤ 21/32 := by
  classical
  by_cases hn : Nonalternating 3 P
  · by_cases hs : uniformFraction
        (fun a => Nonalternating 2 (Complementarity.normalizedDerivative P a)) < 3/4
    · exact (Cubic.cubic_low hP.degree hP.at_zero hn hs).trans (by norm_num)
    · exact (cubic_high_rank TopForm.binary_add_self P hP (le_of_not_gt hs)).trans (by norm_num)
  · exact (Cubic.alternating_cubic hP.degree hP.at_zero (Classical.not_not.mp hn)).1

private theorem alternating_upper (hb : NonsimpleBias V) (m : ℕ) (P : Phase V)
    (hP : Admissible (m+3) P) (hAlt : ¬Nonalternating (m+3) P) :
    halfProbability (m+2) P ≤ target (m+3) := by
  classical
  cases m with
  | zero =>
    exact (admissible_cubic_upper hP).trans
      (by norm_num [target,RankProducts.factorBlock,Finset.prod_range_succ])
  | succ m =>
    have hd : HasDegreeLE (m+2) (fun x => P x+P x) := Classical.not_not.mp hAlt
    let F := TopForm.alternating hP.degree hd
    by_cases hz : F=0
    · have hl := lower_degree_half P ((TopForm.alternating_eq_zero_iff _ _).mp hz)
      exact hl.trans (by linarith [target_gt_nine_sixteenths (r:=m+4) (by omega)])
    by_cases hs : AlternatingForms.IsSimple F
    · obtain ⟨π,hπ,G,hG⟩ := simple_event hP.degree hd hs
      have hr : Module.finrank 𝔽 (Point (m+4)) = m+4 := Module.finrank_fin_fun 𝔽
      have h := perturbation_bound π hπ (show m+3 ≤ Module.finrank 𝔽 (Point (m+4)) by rw [hr]; omega) G
      dsimp only at h
      rw [hr,basis_one_less (m+3)] at h
      rw [halfProbability_eq_mass,hG]
      apply h.trans
      exact sub_le_self _ (mul_nonneg (by linarith [target_gt_nine_sixteenths (r:=m+4) (by omega)])
        (mass_nonneg _))
    · have h := hb m P hP.degree hd hP.at_zero hP.complementary hz hs
      have hl := surplus_lower m
      have hn : 0 ≤ 2*dyadic (m+4)*(1-2*target (m+4)/3) :=
        mul_nonneg (mul_nonneg (by norm_num) (dyadic_pos _).le)
          (by linarith [target_le_three_quarters (r:=m+4) (by omega)])
      unfold surplus at hl
      change halfProbability (m+3) P ≤ target (m+4)
      linarith

/-- The low-density branches use characteristic rank one or two and the corresponding row bounds. -/
theorem inputs_of_nonsimple_bias (hb : NonsimpleBias V) : NearTopInputs V := by
  classical
  refine ⟨alternating_upper hb,fun P hP => Cubic.cubic_low hP.degree hP.at_zero,?_⟩
  intro m P hP hn hs
  have hd := hP.degree.double TopForm.binary_add_self
  have hpos := positive_contraction_rank (m:=m+1) hP.degree hn
  have hle := contraction_rank_le_two (m:=m+1) hP.degree hs
  obtain ⟨e,he,hc⟩ := hP.complementary
  by_cases hr : AlternatingForms.codim (TopForm.multilinear hd).curryLeft.ker=1
  · obtain ⟨L,Q,hL,h0,hcQ,hQ,hdQ,hPQ⟩ := CharacteristicTensor.rank_one_residual
      hP.at_zero e hc hP.degree hd hn hr
    rw [hPQ]
    exact one_row_envelope hQ hdQ h0 hcQ L hL (hb m Q hQ hdQ h0 ⟨e,he,hcQ⟩)
  · have hr₂ : AlternatingForms.codim (TopForm.multilinear hd).curryLeft.ker=2 := by omega
    obtain ⟨L,M,Q,hL,hM,hLM,h0,hcQ,hQ,hdQ,hPQ⟩ := CharacteristicTensor.rank_two_residual
      hP.at_zero e hc hP.degree hd hn hr₂
    rw [hPQ]
    exact two_row_envelope hQ hdQ h0 hcQ L M hL hM hLM (hb m Q hQ hdQ h0 ⟨e,he,hcQ⟩)

theorem valuation_one_of_nonsimple_bias (hb : NonsimpleBias V) {c : ℕ} (hc : 0<c)
    (P : Phase V) (hP : Admissible (c+1) P) :
    halfProbability c P ≤ RankProducts.basisProbability (c+1) c := by
  rw [basis_one_less]
  exact nearTop_all_degrees_of_inputs TopForm.binary_add_self (inputs_of_nonsimple_bias hb)
    (c+1) (by omega) P hP

end AffineEvenCounts.ValuationOne
