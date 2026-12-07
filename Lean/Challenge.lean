module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Sharp affine-subspace statistics at every even count

Theorem 1.1 of *Sharp affine-subspace statistics at every even count* gives a
signed-weight upper bound and the exact maximum for each positive even count.
The probabilities use uniform affine `d`-flats of binary `n`-space, counted
once by their point sets.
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

namespace SignedValuation

/-- An integer has exact valuation `k` when it is an odd integer times `2^k`.
This convention includes signed weights and excludes a zero sum. -/
def hasValuation (k : ℕ) (z : ℤ) : Prop := ∃ j : ℤ, Odd j ∧ z = j * 2^k

/-- Fraction of flats whose total integer weight has the given exact valuation. -/
noncomputable def probability {n : ℕ} (d k : ℕ) (f : Point n → ℤ) : ℚ := by
  classical
  exact (((affineFlats n d).filter (fun F => hasValuation k (∑ x ∈ F, f x))).card : ℚ) /
    ((affineFlats n d).card : ℚ)

end SignedValuation

/-- The finite rank-product ratio bounds the valuation event for every integer
weight. At each admissible count `j * 2^k`, a union of `j` fibers of a
surjective linear map onto binary `(d-k)`-space attains the maximum. -/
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
  sorry

end AffineEvenCounts
