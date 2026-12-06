module

public import AttainmentGeometry
public import NormalCounts
public import RankProducts
import Mathlib.Tactic.Positivity

/-!
# Finite-dimensional parallel-flat lower bound

For each fixed affine flat, restrict an ambient family of linear forms to its
direction. Uniform ambient forms restrict uniformly. A family whose restriction
is independent is independent globally and meets the flat in the prescribed
number of points. Summing first over flats and then over ambient families gives
a single union of parallel fibers realizing at least the finite rank quotient.
-/

@[expose] public section

namespace AffineEvenCounts.Attainment

local notation "𝔽" => ZMod 2

/-- An ordered list of `m` binary linear forms in `n` variables. -/
abbrev Rows (n m : ℕ) := Fin m → Module.Dual 𝔽 (Point n)

local instance finiteDual {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Finite V] :
    Finite (Module.Dual 𝔽 V) :=
  Finite.of_injective (fun f : Module.Dual 𝔽 V => (f : V → 𝔽)) DFunLike.coe_injective

/-- Restriction preserves the uniform distribution on families of linear forms. -/
theorem count_independent_restrictions {n m d : ℕ} (W : Submodule 𝔽 (Point n))
    (hd : Module.finrank 𝔽 W = d) (hm : m ≤ d) :
    (Nat.card {b : Rows n m // LinearIndependent 𝔽 (restrictRows W b)} : ℚ) =
      beta d m * (Nat.card (Rows n m) : ℚ) := by
  let r := restrictRows (m := m) W
  have hr := restrictRows_surjective (m := m) W
  have hdim : Module.finrank 𝔽 (Module.Dual 𝔽 W) = d := Subspace.dual_finrank_eq.trans hd
  have hcount := card_independent_eq_beta_mul (V := Module.Dual 𝔽 W) (hm.trans_eq hdim.symm)
  rw [hdim] at hcount
  have hkernel : (Nat.card (Fin m → Module.Dual 𝔽 W) : ℚ) * Nat.card r.ker =
      Nat.card (Rows n m) := by
    exact_mod_cast (Nat.mul_comm _ _).trans (AddSubgroup.card_ker_mul_card_of_surjective hr)
  rw [card_pullback r hr (fun u => LinearIndependent 𝔽 u), Nat.cast_mul, hcount, mul_assoc, hkernel]

private theorem card_independent_ambient {n m : ℕ} (hm : m ≤ n) :
    (Nat.card {b : Rows n m // LinearIndependent 𝔽 b} : ℚ) =
      beta n m * (Nat.card (Rows n m) : ℚ) := by
  have hdim : Module.finrank 𝔽 (Module.Dual 𝔽 (Point n)) = n := by
    rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]
  simpa only [hdim] using
    card_independent_eq_beta_mul (V := Module.Dual 𝔽 (Point n)) (hm.trans_eq hdim.symm)

/-- Some union of `j` projection fibers has at least the indicated fraction
of exact intersections. This counts finite ambient spaces, and includes every
`0 ≤ m ≤ d ≤ n`. -/
theorem exists_parallel_lower {n d m j : ℕ} (hdn : d ≤ n) (hmd : m ≤ d)
    (hj : j ≤ 2 ^ m) :
    ∃ (b : Fin m → Module.Dual 𝔽 (Point n)) (T : Finset (Point m)),
      LinearIndependent 𝔽 b ∧ T.card = j ∧
        beta d m / beta n m ≤ intersectionProbability d (j * 2 ^ (d - m)) (parallelUnion b T) := by
  classical
  let _ : Fintype (Rows n m) := Fintype.ofFinite _
  have hcard : (Finset.univ : Finset (Point m)).card = 2 ^ m := by
    simp [Point, Fintype.card_pi, ZMod.card]
  obtain ⟨T, _, hjT⟩ := Finset.exists_subset_card_eq (hj.trans_eq hcard.symm)
  let families : Finset (Rows n m) := Finset.univ.filter (fun u => LinearIndependent 𝔽 u)
  let flats := affineFlats n d
  let hits := fun (b : Rows n m) (F : Finset (Point n)) =>
    (parallelUnion b T ∩ F).card = j * 2 ^ (d - m)
  have hfam : (families.card : ℚ) = beta n m * (Nat.card (Rows n m) : ℚ) := by
    have heq := Nat.subtype_card (p := fun u => LinearIndependent 𝔽 u) families (by simp [families])
    rw [← heq, card_independent_ambient (hmd.trans hdn)]
  have hbeta : 0 < beta n m := RankProducts.basisProbability_pos (hmd.trans hdn)
  have hall : (0 : ℚ) < Nat.card (Rows n m) := by exact_mod_cast Nat.card_pos
  have hfampos : (0 : ℚ) < families.card := by rw [hfam]; positivity
  have hflatspos : (0 : ℚ) < flats.card := by
    exact_mod_cast Finset.card_pos.mpr (affineFlats_nonempty hdn)
  have perFlat (F) (hF : F ∈ flats) :
      beta d m * Nat.card (Rows n m) ≤ ∑ b ∈ families, (if hits b F then (1 : ℚ) else 0) := by
    obtain ⟨W, v, hW, hv⟩ : IsAffineFlat d F := (Finset.mem_filter.mp hF).2
    let restricted : Finset (Rows n m) :=
      Finset.univ.filter (fun b => LinearIndependent 𝔽 (restrictRows W b))
    have hcount := count_independent_restrictions W hW hmd
    have hc := Nat.subtype_card (p := fun b : Rows n m => LinearIndependent 𝔽 (restrictRows W b))
      restricted (by simp [restricted])
    rw [hc] at hcount
    rw [← hcount, Finset.sum_boole]
    exact_mod_cast Finset.card_le_card (show restricted ⊆ families.filter (fun b => hits b F) by
      intro b hb
      have hi := (Finset.mem_filter.mp hb).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        LinearIndependent.of_comp W.dualRestrict hi⟩, ?_⟩
      exact (card_inter_parallelUnion b T F W v hW hv hi).trans (by rw [hjT]))
  let score := fun b => (flats.filter (hits b)).card
  obtain ⟨b, hb, hmax⟩ := families.exists_max_image score
    (Finset.card_pos.mp (by exact_mod_cast hfampos))
  have htotal : (flats.card : ℚ) * (beta d m * Nat.card (Rows n m)) ≤
      (families.card : ℚ) * (score b : ℚ) := calc
    _ = ∑ _F ∈ flats, (beta d m * Nat.card (Rows n m) : ℚ) := by simp
    _ ≤ ∑ F ∈ flats, ∑ t ∈ families, (if hits t F then (1 : ℚ) else 0) :=
      Finset.sum_le_sum perFlat
    _ = ∑ t ∈ families, (score t : ℚ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_boole _ _
    _ ≤ ∑ _t ∈ families, (score b : ℚ) :=
      Finset.sum_le_sum fun t ht => by exact_mod_cast hmax t ht
    _ = _ := by simp
  refine ⟨b, T, (Finset.mem_filter.mp hb).2, hjT, ?_⟩
  change beta d m / beta n m ≤ (score b : ℚ) / (flats.card : ℚ)
  apply (div_le_div_iff₀ hbeta hflatspos).mpr
  apply (le_of_mul_le_mul_right _ hall)
  rw [hfam] at htotal
  simpa only [mul_assoc, mul_left_comm, mul_comm] using htotal

/-- The parallel-flat construction supplies the lower direction of Theorem 1.1(2)
in the exact finite-dimensional normalization of the challenge. The lower bound
also holds for even values of `j`. -/
theorem exists_rank_product_lower {n d k j : ℕ} (hkd : k ≤ d) (hdn : d ≤ n)
    (hj : j ≤ 2 ^ (d - k)) :
    ∃ A : Finset (Point n), beta (n - d + k) (n - d) / beta n (n - d) ≤
      intersectionProbability d (j * 2 ^ k) A := by
  obtain ⟨b, T, _, _, h⟩ := exists_parallel_lower hdn (Nat.sub_le d k) hj
  refine ⟨parallelUnion b T, ?_⟩
  have hswap := RankProducts.codimension_quotient_eq hkd hdn
  rw [← RankProducts.basisProbability_eq_block k (d - k)] at hswap
  have ha : k + (d - k) = d := by omega
  rw [ha] at hswap
  change RankProducts.basisProbability (n - d + k) (n - d) /
      RankProducts.basisProbability n (n - d) ≤ _
  rw [hswap]
  simpa only [RankProducts.basisProbability, beta, show d - (d - k) = k by omega] using h

end AffineEvenCounts.Attainment
