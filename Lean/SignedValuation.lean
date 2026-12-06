module

public import FlatSampling
public import EquationPhase
public import RankProducts
public import RankOneStep
public import NonclassicalInduction
public import ValuationOneAssembly

/-! The signed-weight valuation event in Theorem 1.1, equation (1). -/

@[expose] public section
namespace AffineEvenCounts.SignedValuation
open Complementarity

/-- An integer has finite two-adic valuation `k` when its odd part is integral and odd. -/
def hasValuation (k : ℕ) (z : ℤ) : Prop := ∃ j : ℤ, Odd j ∧ z = j * 2^k

/-- Uniform probability that the signed sum on a genuine affine flat has valuation `k`. -/
noncomputable def probability {n : ℕ} (d k : ℕ) (f : Point n → ℤ) : ℚ := by
  classical
  exact (((affineFlats n d).filter (fun F => hasValuation k (∑ x ∈ F, f x))).card : ℚ) / ((affineFlats n d).card : ℚ)

theorem dyadic_odd (c k : ℕ) (j : ℤ) (hj : Odd j) :
    dyadicPhase (c+1+k) ((-2 : ℤ)^c*(j*2^k))=half := by
  cases j with
  | ofNat m => exact dyadicPhase_odd c k m ((Int.odd_natCast m).mp hj)
  | negSucc m =>
    have ht : Int.negSucc m= -((m+1 : ℕ) : ℤ) := rfl
    rw [ht,neg_mul,mul_neg,map_neg]
    rw [ht,odd_neg] at hj
    rw [dyadicPhase_odd c k (m+1) (by exact_mod_cast hj)]
    exact (eq_neg_of_add_eq_zero_left half_add_half).symm

theorem cube_signed {n c : ℕ} (r : ℕ) (f : Point n → ℤ) (y : Fin (c+1) → Equation n) :
    cubeDiff (List.ofFn y) (phase r f) 0 = dyadicPhase r ((-2 : ℤ)^c * ∑ x ∈ equationCell y, f x) := by
  classical
  rw [List.ofFn_succ,cubeDiff_phase,←List.ofFn_succ]
  simp only [List.length_ofFn,evaluate_zero,ite_true]
  congr 2
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (fun x : Point n => allOne (evaluateHom x) (List.ofFn y)=true)=equationCell y := by
    ext x; simp only [Finset.mem_filter,Finset.mem_univ,true_and,allOne_ofFn]
  rw [he]

theorem scaled_probability {n d c k : ℕ} (hn : d+(c+1)=n) (f : Point n → ℤ) :
    beta n (c+1)*probability d k f ≤ halfProbability (c+1) (phase (c+1+k) f) := by
  classical
  let T := (affineFlats n d).filter (fun F => hasValuation k (∑ x ∈ F, f x))
  change beta n (c+1)*((T.card : ℚ)/((affineFlats n d).card : ℚ)) ≤ _
  rw [independent_cell_uniform hn T (Finset.filter_subset _ _)]
  unfold halfProbability uniformFraction
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (show ((independentSystems n (c+1)).filter (fun y => equationCell y∈T)) ⊆
    (Finset.univ.filter (fun y : Fin (c+1)→Equation n => cubeDiff (List.ofFn y) (phase (c+1+k) f) 0=half)) from by
    intro y hy
    obtain ⟨j,hj,he⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).2).2
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    rw [cube_signed,he]; exact dyadic_odd c k j hj)

private theorem upper_one {n d : ℕ} (hdn : d≤n) (k : ℕ) (f : Point n→ℤ) : probability d k f≤1 := by
  classical
  unfold probability
  have hpos : 0<((affineFlats n d).card:ℚ) := by exact_mod_cast Finset.card_pos.mpr (affineFlats_nonempty hdn)
  rw [div_le_one₀ hpos]; exact_mod_cast Finset.card_filter_le _ _

/-- The codimension product bound follows from the half-value estimate for the
given signed equation phase. -/
theorem upper_of_phase {n d k : ℕ} (hdn : d≤n) (f : Point n→ℤ)
    (H : 0<n-d → halfProbability (n-d) (phase (n-d+k) f)≤beta (n-d+k) (n-d)) :
    probability d k f≤beta (n-d+k) (n-d)/beta n (n-d) := by
  cases h : n-d with
  | zero => simpa [beta] using upper_one hdn k f
  | succ c =>
    have hc : c+1≤n := by omega
    have hpos : 0<beta n (c+1) := by
      apply Finset.prod_pos; intro i hi; apply sub_pos.mpr
      exact (div_lt_one₀ (by positivity)).mpr (pow_lt_pow_right₀ (by norm_num) ((Finset.mem_range.mp hi).trans_le hc))
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    have ha := H (by omega); rw [h] at ha
    exact (scaled_probability (k:=k) (by omega : d+(c+1)=n) f).trans ha

/-- The signed-weight estimate at every even valuation, with the valuation-one
analytic input stated on the actual space of affine equations. -/
theorem upper_of_nonsimple_bias (n d k : ℕ) (hdn : d ≤ n) (hkd : k ≤ d) (hk : 1 ≤ k) (f : Point n → ℤ)
    (hb : ValuationOne.NonsimpleBias (Equation n)) : probability d k f ≤ beta d (d-k) / beta n (d-k) := by
  have hs := RankProducts.codimension_quotient_eq hkd hdn
  rw [← RankProducts.basisProbability_eq_block k (d-k)] at hs
  have hratio : beta (n-d+k) (n-d)/beta n (n-d)=beta d (d-k)/beta n (d-k) := by
    simpa only [show k+(d-k)=d by omega,RankProducts.basisProbability,beta] using hs
  rw [←hratio]; apply upper_of_phase hdn f; intro hc
  rcases eq_or_lt_of_le hk with hk|hk
  · subst k; exact ValuationOne.valuation_one_of_nonsimple_bias hb hc _
      ⟨phase_degree _ _,phase_zero _ _,(phase_is_complementary _ _).2⟩
  · exact Nonclassical.sharp_of_rank_one Nonclassical.rank_one_step (by omega) (phase_zero _ _) (phase_degree _ _)

end AffineEvenCounts.SignedValuation
