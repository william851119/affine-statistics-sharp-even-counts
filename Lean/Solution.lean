module

public import AffineModel
public import RankProducts
public import FlatSampling
public import EquationPhase
public import Attainment
public import RankOneStep
public import NonclassicalInduction
public import ValuationOneAssembly
public import CubicAssembly
public import QuarticAssembly
public import SignedValuation

/-!
# Finite affine intersection statistics

The finite rank-product ratio bounds the valuation event for integer weights
and gives the attained maximum for each positive even intersection count.
-/

@[expose] public section

namespace AffineEvenCounts

open Complementarity

theorem beta_ratio_swap {n d k : ℕ} (hkd : k ≤ d) (hdn : d ≤ n) :
    beta (n-d+k) (n-d) / beta n (n-d) = beta d (d-k) / beta n (d-k) := by
  have hs := RankProducts.codimension_quotient_eq hkd hdn
  rw [← RankProducts.basisProbability_eq_block k (d-k)] at hs
  simpa only [show k + (d-k) = d by omega, RankProducts.basisProbability, beta] using hs

/-- The upper-bound reduction at fixed dimensions. The only remaining premise
is an analytic estimate for the signed-weight phase of the input set. -/
theorem affine_upper_of_halfProbability {n d k j : ℕ} (hdn : d ≤ n) (hj : Odd j)
    (A : Finset (Point n))
    (estimate : 0 < n-d → halfProbability (n-d) (phase (n-d+k) (setWeight A)) ≤
      beta (n-d+k) (n-d)) :
    intersectionProbability d (j*2^k) A ≤ beta (n-d+k) (n-d) / beta n (n-d) := by
  cases h : n-d with
  | zero => simpa [beta] using (intersectionProbability_mem_unitInterval d (j*2^k) A).2
  | succ c =>
    rw [← h]
    apply intersection_upper_of_equation_count hdn
    have he := equationCountProbability_le_half (c := c) (k := k) hj A
    rw [← h] at he
    exact he.trans (estimate (by omega))

/-- For any positive admissible even count, the analytic upper estimate
closes both directions of the exact finite formula. -/
theorem even_count_exact_of_halfProbability {n d k j : ℕ} (hdn : d ≤ n) (hkd : k ≤ d)
    (hj : Odd j) (hsize : j ≤ 2^(d-k))
    (estimate : ∀ A : Finset (Point n), 0 < n-d →
      halfProbability (n-d) (phase (n-d+k) (setWeight A)) ≤ beta (n-d+k) (n-d)) :
    IsGreatest (Set.range (fun A : Finset (Point n) => intersectionProbability d (j*2^k) A))
      (beta d (d-k) / beta n (d-k)) := by
  rw [← beta_ratio_swap hkd hdn]
  have hub (A : Finset (Point n)) := affine_upper_of_halfProbability hdn hj A (estimate A)
  obtain ⟨A, hA⟩ := Attainment.exists_rank_product_lower hkd hdn hsize
  exact ⟨⟨A, le_antisymm (hub A) hA⟩, fun _ ⟨B, hB⟩ => hB ▸ hub B⟩

/-- In ambient codimension one the one-direction support estimate supplies
the analytic upper bound, giving the exact finite extremum. -/
theorem even_count_exact_codimension_one (d k j : ℕ) (hkd : k ≤ d) (hj : Odd j)
    (hsize : j ≤ 2^(d-k)) :
    IsGreatest (Set.range (fun A : Finset (Point (d+1)) => intersectionProbability d (j*2^k) A))
      (beta d (d-k) / beta (d+1) (d-k)) := by
  apply even_count_exact_of_halfProbability (by omega) hkd hj hsize
  intro A _
  simp only [Nat.add_sub_cancel_left]
  simpa [beta] using halfProbability_one_le (phase_degree (1+k) (setWeight A))

/-- At every valuation at least two, arbitrary binary phases of degree
at most c+k satisfy the required half-value estimate. -/
theorem higher_valuation_phase {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {c k : ℕ} (hk : 2 ≤ k) (P : V → AddCircle (1 : ℝ)) (h0 : P 0=0)
    (hp : HasDegreeLE (c+k) P) : halfProbability c P ≤ beta (c+k) c :=
  Nonclassical.sharp_of_rank_one Nonclassical.rank_one_step (by omega) h0 hp

/-- The parallel-flat construction is sharp in finite ambient dimension for
every admissible intersection count divisible by four. -/
theorem divisible_by_four_exact (n d k j : ℕ) (hdn : d ≤ n) (hkd : k ≤ d)
    (hk : 2 ≤ k) (hj : Odd j) (hsize : j ≤ 2^(d-k)) :
    IsGreatest (Set.range (fun A : Finset (Point n) => intersectionProbability d (j*2^k) A))
      (beta d (d-k) / beta n (d-k)) := by
  apply even_count_exact_of_halfProbability hdn hkd hj hsize
  intro A _
  exact higher_valuation_phase hk _ (phase_zero _ _) (phase_degree _ _)

/-- For ambient dimension two above the flat dimension, the unconditional
cubic estimate completes the valuation-one case. -/
theorem even_count_exact_codimension_two (d k j : ℕ) (hkd : k ≤ d) (hk : 1 ≤ k) (hj : Odd j)
    (hsize : j ≤ 2^(d-k)) :
    IsGreatest (Set.range (fun A : Finset (Point (d+2)) => intersectionProbability d (j*2^k) A))
      (beta d (d-k) / beta (d+2) (d-k)) := by
  rcases eq_or_lt_of_le hk with hk | hk
  · subst k
    apply even_count_exact_of_halfProbability (by omega) hkd hj hsize
    intro A _
    simp only [Nat.add_sub_cancel_left]
    let P := phase 3 (setWeight A)
    have hP : ValuationOne.Admissible 3 P :=
      ⟨phase_degree _ _,phase_zero _ _,(phase_is_complementary _ _).2⟩
    exact (ValuationOne.admissible_cubic_upper hP).trans
      (by norm_num [beta,Finset.prod_range_succ])
  · exact divisible_by_four_exact _ _ _ _ (by omega) hkd (by omega) hj hsize

/-- The finite extremum follows from the nonsimple alternating polarization
bound on the binary space of affine equations. -/
theorem even_count_exact_of_nonsimple_bias (n d k j : ℕ) (hdn : d ≤ n) (hkd : k ≤ d)
    (hk : 1 ≤ k) (hj : Odd j) (hsize : j ≤ 2^(d-k))
    (hb : ValuationOne.NonsimpleBias (Equation n)) :
    IsGreatest (Set.range (fun A : Finset (Point n) => intersectionProbability d (j*2^k) A))
      (beta d (d-k) / beta n (d-k)) := by
  rcases eq_or_lt_of_le hk with hk | hk
  · subst k
    apply even_count_exact_of_halfProbability hdn hkd hj hsize
    intro A hc
    exact ValuationOne.valuation_one_of_nonsimple_bias hb hc _
      ⟨phase_degree _ _,phase_zero _ _,(phase_is_complementary _ _).2⟩
  · exact divisible_by_four_exact _ _ _ _ hdn hkd (by omega) hj hsize

/-- Theorem 1.1(2). At every positive even count the
finite upper bound is attained by a union of parallel affine flats. -/
theorem even_count_exact
    (n d k j : ℕ) (hdn : d ≤ n) (hkd : k ≤ d) (hk : 1 ≤ k) (hj : Odd j)
    (hsize : j ≤ 2 ^ (d - k)) :
    IsGreatest (Set.range (fun A : Finset (Point n) => intersectionProbability d (j * 2 ^ k) A))
      (beta d (d - k) / beta n (d - k)) :=
  even_count_exact_of_nonsimple_bias n d k j hdn hkd hk hj hsize
    (ClassicalQuartic.nonsimple_bias_of_nonbasic ClassicalCubic.nonbasic (Equation n))

/-- Theorem 1.1(1) for arbitrary integer weights, including negative sums. -/
theorem signed_valuation_upper_bound (n d k : ℕ) (hdn : d ≤ n) (hkd : k ≤ d) (hk : 1 ≤ k)
    (f : Point n → ℤ) :
    SignedValuation.probability d k f ≤ beta d (d-k) / beta n (d-k) :=
  SignedValuation.upper_of_nonsimple_bias n d k hdn hkd hk f
    (ClassicalQuartic.nonsimple_bias_of_nonbasic ClassicalCubic.nonbasic (Equation n))

/-- The signed-weight bound and the maxima attained by unions of parallel flats in Theorem 1.1. -/
theorem sharp_affine_statistics (n d k : ℕ) (hdn : d ≤ n) (hkd : k ≤ d) (hk : 1 ≤ k) :
    (∀ f : Point n → ℤ,
      SignedValuation.probability d k f ≤ beta d (d - k) / beta n (d - k)) ∧
    (∀ j : ℕ, Odd j → j ≤ 2 ^ (d - k) →
      IsGreatest (Set.range (fun A : Finset (Point n) => intersectionProbability d (j * 2 ^ k) A))
        (beta d (d - k) / beta n (d - k)) ∧
      ∃ (π : Point n →ₗ[ZMod 2] Point (d - k)) (T : Finset (Point (d - k)))
        (A : Finset (Point n)), Function.Surjective π ∧ T.card = j ∧
        (∀ x, x ∈ A ↔ π x ∈ T) ∧
        intersectionProbability d (j * 2 ^ k) A = beta d (d - k) / beta n (d - k)) := by
  refine ⟨signed_valuation_upper_bound n d k hdn hkd hk, ?_⟩
  intro j hj hsize
  have hmax := even_count_exact n d k j hdn hkd hk hj hsize
  obtain ⟨b, T, hb, hT, hlower⟩ := Attainment.exists_parallel_lower hdn (Nat.sub_le d k) hsize
  let A := Attainment.parallelUnion b T
  refine ⟨hmax, LinearMap.pi b, T, A, Attainment.rows_surjective b hb, hT, ?_, ?_⟩
  · intro x
    simp [A, Attainment.parallelUnion]
  · apply le_antisymm (hmax.2 ⟨A, rfl⟩)
    simpa only [show d - (d - k) = k by omega] using hlower

/-- The divisible-by-sixteen upper bound follows by specializing the attained maximum. -/
theorem affine_intersection_upper_bound
    (n d k j : ℕ) (hdn : d ≤ n) (_hd : 4 ≤ d) (hk : 4 ≤ k) (hj : Odd j)
    (_hsize : j * 2 ^ k ≤ 2 ^ d) (A : Finset (Point n)) :
    intersectionProbability d (j * 2 ^ k) A ≤ beta (n - d + k) (n - d) / beta n (n - d) := by
  have hjpos : 1 ≤ j := by obtain ⟨i, hi⟩ := hj; omega
  have hpow : 2 ^ k ≤ (2 : ℕ) ^ d := by
    calc 2 ^ k = 1 * 2 ^ k := (one_mul _).symm
         _ ≤ j * 2 ^ k := Nat.mul_le_mul_right _ hjpos
         _ ≤ 2 ^ d := _hsize
  have hkd := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hsize : j ≤ 2 ^ (d - k) := by
    apply Nat.le_of_mul_le_mul_right (c := 2 ^ k) _ (by positivity)
    rwa [← pow_add, Nat.sub_add_cancel hkd]
  have hmax := ((sharp_affine_statistics n d k hdn hkd (by omega)).2 j hj hsize).1
  rw [beta_ratio_swap hkd hdn]
  exact hmax.2 ⟨A, rfl⟩

end AffineEvenCounts
