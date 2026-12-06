module

public import EquationCells
public import Polarization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Section 6 of *Sharp affine-subspace statistics at every even count*.
The signed integral mass of an affine one-cell gives a torus-valued phase.
Ordinary differences measure the mass of the simultaneous one-cell. -/

@[expose] public section

namespace AffineEvenCounts

open Complementarity

/-- Evaluation at an ambient point is additive in the coefficients and offset
of the affine equation. -/
def evaluateHom {n : ℕ} (x : Point n) : Equation n →+ ZMod 2 where
  toFun y := evaluate y x
  map_zero' := evaluate_zero x
  map_add' y z := by
    change (∑ i, (y.1 i + z.1 i) * x i) + (y.2 + z.2) = _
    simp only [evaluate, add_mul, Finset.sum_add_distrib]
    abel

noncomputable def dyadicPhase (r : ℕ) : ℤ →+ AddCircle (1 : ℝ) where
  toFun z := ((z : ℝ) / 2 ^ r : ℝ)
  map_zero' := by simp
  map_add' a b := by simp only [Int.cast_add, add_div, AddCircle.coe_add]

theorem dyadicPhase_multiple (r : ℕ) (z : ℤ) :
    dyadicPhase r ((-2 : ℤ) ^ r * z) = 0 := by
  apply (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr
  refine ⟨(-1 : ℤ)^r * z, ?_⟩
  push_cast
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_one]
  rw [show (-2 : ℝ) = -1 * 2 by norm_num, mul_pow]
  field_simp

/-- An odd multiple of one half gives the same class in the circle. -/
private theorem odd_int_half (j : ℤ) (hj : Odd j) :
    (((j : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) = half := by
  obtain ⟨m, rfl⟩ := hj
  unfold half
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub]
  apply (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr
  refine ⟨m, ?_⟩
  push_cast
  simp only [zsmul_eq_mul, mul_one]
  ring

theorem dyadicPhase_odd (c k j : ℕ) (hj : Odd j) :
    dyadicPhase (c+1+k) ((-2 : ℤ)^c * ((j : ℤ) * 2^k)) = half := by
  change (((((-2 : ℤ)^c * (j * 2^k) : ℤ) : ℝ) / 2^(c+1+k) : ℝ) :
    AddCircle (1 : ℝ)) = half
  have hj' : Odd ((-1 : ℤ)^c * j) := odd_neg_one.pow.mul (hj.map (Nat.castRingHom ℤ))
  rw [← odd_int_half _ hj']
  congr 1
  push_cast
  rw [show (-2 : ℝ) = -1 * 2 by norm_num, mul_pow, pow_add, pow_succ]
  field_simp

theorem cubeDiff_phase {n : ℕ} (r : ℕ) (f : Point n → ℤ)
    (a : Equation n) (ds : List (Equation n)) (base : Equation n) :
    cubeDiff (a :: ds) (phase r f) base =
      dyadicPhase r ((-2 : ℤ)^ds.length * ∑ x : Point n,
        if allOne (evaluateHom x) (a :: ds) then (if evaluate base x = 0 then f x else -f x)
        else 0) := by
  change cubeDiff (a :: ds) (fun y => dyadicPhase r (cellWeight f y)) base = _
  rw [cubeDiff_map]
  dsimp only
  rw [cubeDiff_integer]
  apply congrArg (dyadicPhase r)
  exact weighted_equation_difference Finset.univ f evaluateHom (constantOne n)
    evaluate_constantOne a ds base

/-- The normalized affine-equation phase for signed weights has degree at most
`r`, including systems with no rank or independence hypothesis. -/
theorem phase_degree {n : ℕ} (r : ℕ) (f : Point n → ℤ) : HasDegreeLE r (phase r f) := by
  apply hasDegreeLE_iff_cubeDiff.mpr
  intro ds hlen x
  cases ds with
  | nil => simp at hlen
  | cons a rest =>
    have hr : rest.length = r := by simpa using hlen
    rw [cubeDiff_phase, hr, dyadicPhase_multiple]

def setWeight {n : ℕ} (A : Finset (Point n)) (x : Point n) : ℤ := if x ∈ A then 1 else 0

theorem allOne_ofFn {n c : ℕ} (x : Point n) (y : Fin c → Equation n) :
    allOne (evaluateHom x) (List.ofFn y) = true ↔ x ∈ equationCell y := by
  simp [allOne, List.all_eq_true, List.mem_ofFn, equationCell, evaluateHom]
  exact ⟨fun h i => of_decide_eq_true (h i), fun h i => decide_eq_true (h i)⟩

theorem cubeDiff_phase_set {n c : ℕ} (r : ℕ) (A : Finset (Point n))
    (y : Fin (c+1) → Equation n) :
    cubeDiff (List.ofFn y) (phase r (setWeight A)) 0 =
      dyadicPhase r ((-2 : ℤ)^c * ((A ∩ equationCell y).card : ℤ)) := by
  classical
  rw [List.ofFn_succ, cubeDiff_phase, ← List.ofFn_succ]
  simp only [List.length_ofFn, evaluate_zero, ite_true]
  congr 2
  rw [← Finset.filter_mem_eq_inter, Finset.natCast_card_filter]
  simp only [← Finset.sum_filter]
  -- Every ambient point contributes one exactly on the intersection.
  simp [setWeight, Finset.filter_mem_eq_inter, Finset.inter_comm]
  rw [← List.ofFn_succ]
  have hfilter : (Finset.univ.filter (fun x : Point n =>
      allOne (evaluateHom x) (List.ofFn y) = true)) = equationCell y := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, allOne_ofFn]
  rw [hfilter]

/-- Exact count implies half-value even for a dependent tuple of affine
equations. Full rank is imposed only by the later flat-sampling step. -/
theorem equationCountProbability_le_half {n c k j : ℕ} (hj : Odd j)
    (A : Finset (Point n)) :
    equationCountProbability (c+1) (j*2^k) A ≤
      halfProbability (c+1) (phase (c+1+k) (setWeight A)) := by
  classical
  unfold equationCountProbability halfProbability uniformFraction
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ (by
    intro y _ hy
    rw [cubeDiff_phase_set, hy]
    push_cast
    exact dyadicPhase_odd c k j hj))

end AffineEvenCounts
