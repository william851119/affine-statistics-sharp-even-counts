module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Boundary cases of the affine subspace statistics challenge

These proofs use the same point-set representation and rational probabilities
as the challenge. They establish universal probability bounds and the exact
maximum in full ambient dimension.
-/

@[expose] public section

namespace AffineEvenCounts

/-- The binary vector space with `n` coordinates. -/
abbrev Point (n : ℕ) := Fin n → ZMod 2

/-- A point set is an affine `d`-flat if it is a translate of a linear subspace of
dimension `d`. -/
def IsAffineFlat {n : ℕ} (d : ℕ) (F : Finset (Point n)) : Prop :=
  ∃ (W : Submodule (ZMod 2) (Point n)) (v : Point n),
    Module.finrank (ZMod 2) W = d ∧ ∀ x : Point n, x ∈ F ↔ x - v ∈ W

/-- The set of all distinct affine `d`-flats in the binary `n`-space. -/
noncomputable def affineFlats (n d : ℕ) : Finset (Finset (Point n)) := by
  classical
  exact Finset.univ.filter (IsAffineFlat d)

/-- The fraction of affine `d`-flats that meet `A` in exactly `s` points. -/
noncomputable def intersectionProbability {n : ℕ} (d s : ℕ) (A : Finset (Point n)) : ℚ := by
  classical
  let flats := affineFlats n d
  exact ((flats.filter (fun F => (A ∩ F).card = s)).card : ℚ) / (flats.card : ℚ)

/-- For `c ≤ r`, the probability that `c` independent uniform vectors in binary
`r`-space form a linearly independent list. The empty product is one. -/
def beta (r c : ℕ) : ℚ :=
  ∏ i ∈ Finset.range c, (1 - (2 : ℚ) ^ i / (2 : ℚ) ^ r)

/-- Filtering the finite family of flats always gives a fraction between zero and one. -/
theorem intersectionProbability_mem_unitInterval {n : ℕ} (d s : ℕ) (A : Finset (Point n)) :
    0 ≤ intersectionProbability d s A ∧ intersectionProbability d s A ≤ 1 := by
  classical
  unfold intersectionProbability
  dsimp only
  constructor
  · apply div_nonneg <;> exact_mod_cast Nat.zero_le _
  · by_cases h : (affineFlats n d).card = 0
    · simp [h]
    · apply (div_le_one₀ (by exact_mod_cast Nat.pos_of_ne_zero h)).2
      exact_mod_cast Finset.card_filter_le _ _

/-- A full-dimensional affine flat is the entire ambient binary space. -/
theorem isAffineFlat_full_iff {n : ℕ} (F : Finset (Point n)) :
    IsAffineFlat n F ↔ F = Finset.univ := by
  classical
  have hdim : Module.finrank (ZMod 2) (Point n) = n := by
    simp [Point]
  constructor
  · rintro ⟨W, v, hW, hF⟩
    have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq (S := W) (hW.trans hdim.symm)
    ext x
    simp [hF, htop]
  · rintro rfl
    refine ⟨⊤, 0, ?_, ?_⟩
    · simp [Point]
    · simp

/-- Exactly one affine flat has the full ambient dimension. -/
theorem affineFlats_full (n : ℕ) : affineFlats n n = {Finset.univ} := by
  classical
  ext F
  simp [affineFlats, isAffineFlat_full_iff]

/-- In full dimension, the intersection has cardinality exactly the size of the set. -/
theorem intersectionProbability_full {n : ℕ} (s : ℕ) (A : Finset (Point n)) :
    intersectionProbability n s A = if A.card = s then 1 else 0 := by
  classical
  by_cases h : A.card = s <;>
    simp [intersectionProbability, affineFlats_full, Finset.filter_singleton, h]

/-- For every admissible count there is an attaining set in full ambient dimension. -/
theorem full_dimension_exact (n k s : ℕ) (hs : s ≤ 2 ^ n) :
    IsGreatest (Set.range (fun A : Finset (Point n) => intersectionProbability n s A))
      (beta (n - n + k) (n - n) / beta n (n - n)) := by
  classical
  have hcard : (Finset.univ : Finset (Point n)).card = 2 ^ n := by
    simp [Point, Fintype.card_pi, ZMod.card]
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq (hs.trans_eq hcard.symm)
  have hone : beta (n - n + k) (n - n) / beta n (n - n) = 1 := by simp [beta]
  rw [hone]
  constructor
  · exact ⟨A, by simp [intersectionProbability_full, hA]⟩
  · rintro _ ⟨B, rfl⟩
    exact (intersectionProbability_mem_unitInterval n s B).2

/-- Translating a binary subspace preserves its number of points. -/
theorem card_of_isAffineFlat {n d : ℕ} {F : Finset (Point n)} (hF : IsAffineFlat d F) :
    F.card = 2 ^ d := by
  classical
  obtain ⟨W, v, hW, hv⟩ := hF
  let : Fintype W := Fintype.ofFinite W
  let e : F ≃ W := {
    toFun := fun x => ⟨x.val - v, (hv x.val).mp x.property⟩
    invFun := fun w => ⟨w.val + v, (hv _).mpr (by simp)⟩
    left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
    right_inv := fun w => Subtype.ext (add_sub_cancel_right _ _) }
  calc
    F.card = Fintype.card W := by simpa using Fintype.card_congr e
    _ = (Fintype.card (ZMod 2)) ^ Module.finrank (ZMod 2) W := Module.card_eq_pow_finrank
    _ = 2 ^ d := by rw [ZMod.card, hW]

/-- Coordinate vectors supply a flat in every admissible dimension. -/
theorem affineFlats_nonempty {n d : ℕ} (hdn : d ≤ n) : (affineFlats n d).Nonempty := by
  classical
  let b := Pi.basisFun (ZMod 2) (Fin n)
  let vectors : Fin d → Point n := fun i => b (Fin.castLE hdn i)
  have hi : LinearIndependent (ZMod 2) vectors :=
    b.linearIndependent.comp _ (Fin.castLE_injective hdn)
  let W := Submodule.span (ZMod 2) (Set.range vectors)
  have hd : Module.finrank (ZMod 2) W = d := by simpa [W] using finrank_span_eq_card hi
  refine ⟨Finset.univ.filter (fun x => x ∈ W), ?_⟩
  simp only [affineFlats, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨W, 0, hd, by simp⟩

/-- The entire ambient set attains probability one at the full intersection count. -/
theorem full_count_exact {n d : ℕ} (hdn : d ≤ n) :
    IsGreatest (Set.range (fun A : Finset (Point n) => intersectionProbability d (2 ^ d) A)) 1 := by
  classical
  have hfilter : (affineFlats n d).filter
      (fun F => ((Finset.univ : Finset (Point n)) ∩ F).card = 2 ^ d) = affineFlats n d := by
    apply Finset.filter_true_of_mem
    intro F hF
    simp only [affineFlats, Finset.mem_filter, Finset.mem_univ, true_and] at hF
    simpa using card_of_isAffineFlat hF
  constructor
  · refine ⟨Finset.univ, ?_⟩
    unfold intersectionProbability
    dsimp only
    rw [hfilter, div_self]
    exact_mod_cast (Finset.card_pos.mpr (affineFlats_nonempty hdn)).ne'
  · rintro _ ⟨A, rfl⟩
    exact (intersectionProbability_mem_unitInterval _ _ A).2

/-- At valuation `k = d` the full count attains the challenge's rank-product quotient. -/
theorem full_count_rank_product_exact {n d : ℕ} (hdn : d ≤ n) :
    IsGreatest (Set.range (fun A : Finset (Point n) => intersectionProbability d (2 ^ d) A))
      (beta (n - d + d) (n - d) / beta n (n - d)) := by
  have hpos : 0 < beta n (n - d) := by
    refine Finset.prod_pos fun i hi => sub_pos.mpr ?_
    apply (div_lt_one₀ (by positivity)).mpr
    exact pow_lt_pow_right₀ (by norm_num)
      ((Finset.mem_range.mp hi).trans_le (Nat.sub_le n d))
  simpa [Nat.sub_add_cancel hdn, hpos.ne'] using full_count_exact hdn

end AffineEvenCounts
