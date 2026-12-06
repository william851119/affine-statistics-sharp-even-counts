module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Sharp affine-subspace statistics at every even count

Ting-Wei Chao's *Sharp affine-subspace statistics at every even count*, Theorem 1.1,
gives a signed-weight upper bound and the exact maximum for individual even counts.
The companion *Affine intersections divisible by sixteen* gives an upper bound
when the prescribed count is divisible by sixteen. All three statements concern
uniform affine `d`-flats of the binary `n`-space, counted once by their point sets.
-/

@[expose] public section

namespace AffineSixteen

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

/-- Theorem 1.1. For `n ≥ d ≥ 4`, let `s = j * 2^k ≤ 2^d` with `j` odd and `k ≥ 4`.
For every set of points `A`, the probability of exactly `s` intersections is at most
`beta (c + k) c / beta n c`, where `c = n - d`. -/
theorem affine_intersection_upper_bound
    (n d k j : ℕ) (hdn : d ≤ n) (hd : 4 ≤ d) (hk : 4 ≤ k) (hj : Odd j)
    (hsize : j * 2 ^ k ≤ 2 ^ d) (A : Finset (Point n)) :
    intersectionProbability d (j * 2 ^ k) A ≤ beta (n - d + k) (n - d) / beta n (n - d) := by
  sorry

/-- Theorem 1.1, equation (2), of the every-even-count manuscript. Given
`n ≥ d ≥ k ≥ 1` and a positive odd `j ≤ 2^(d-k)`, the displayed fraction is the
greatest achievable probability of exactly `j * 2^k` intersections. In particular,
some point set `A` attains this value. The numerator is the manuscript's
`C(d,k)` and the denominator is its finite-ambient correction `η(n,d-k)`. -/
theorem even_count_exact
    (n d k j : ℕ) (hdn : d ≤ n) (hkd : k ≤ d) (hk : 1 ≤ k) (hj : Odd j)
    (hsize : j ≤ 2 ^ (d - k)) :
    IsGreatest (Set.range (fun A : Finset (Point n) => intersectionProbability d (j * 2 ^ k) A))
      (beta d (d - k) / beta n (d - k)) := by
  sorry

/-- Theorem 1.1, equation (1). The same upper bound controls the entire
valuation event simultaneously for every integer weight. -/
theorem signed_valuation_upper_bound (n d k : ℕ) (hdn : d ≤ n) (hkd : k ≤ d) (hk : 1 ≤ k)
    (f : Point n → ℤ) :
    SignedValuation.probability d k f ≤ beta d (d-k) / beta n (d-k) := by
  sorry

end AffineSixteen
