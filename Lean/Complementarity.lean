module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic.Abel

/-! The normalized affine-equation phase in Section 6, equation (16), of
*Sharp affine-subspace statistics at every even count*. Its constant-one
direction certifies the complementarity hypothesis in the valuation-one case. -/

@[expose] public section

namespace AffineEvenCounts.Complementarity

abbrev BinaryPoint (n : ℕ) := Fin n → ZMod 2

/-- An affine equation represented by its coefficient vector and constant. -/
abbrev Equation (n : ℕ) := BinaryPoint n × ZMod 2

def evaluate {n : ℕ} (y : Equation n) (x : BinaryPoint n) : ZMod 2 :=
  (∑ i, y.1 i * x i) + y.2

def constantOne (n : ℕ) : Equation n := (0, 1)

theorem constantOne_ne_zero (n : ℕ) : constantOne n ≠ 0 := by
  intro he
  have he' : (1 : ZMod 2) = 0 := congrArg Prod.snd he
  exact one_ne_zero he'

@[simp] theorem evaluate_zero {n : ℕ} (x : BinaryPoint n) :
    evaluate 0 x = 0 := by simp [evaluate]

@[simp] theorem evaluate_constantOne {n : ℕ} (x : BinaryPoint n) :
    evaluate (constantOne n) x = 1 := by simp [evaluate, constantOne]

theorem evaluate_add_constantOne {n : ℕ} (y : Equation n) (x : BinaryPoint n) :
    evaluate (y + constantOne n) x = evaluate y x + 1 := by
  simp [evaluate, constantOne, add_assoc]

/-- The signed weight of the points where an affine equation takes value one. -/
def cellWeight {n : ℕ} (f : BinaryPoint n → ℤ) (y : Equation n) : ℤ :=
  ∑ x, if evaluate y x = 1 then f x else 0

@[simp] theorem cellWeight_zero {n : ℕ} (f : BinaryPoint n → ℤ) :
    cellWeight f 0 = 0 := by simp [cellWeight]

@[simp] theorem cellWeight_constantOne {n : ℕ} (f : BinaryPoint n → ℤ) :
    cellWeight f (constantOne n) = ∑ x, f x := by simp [cellWeight]

private theorem signedBit_complement (b : ZMod 2) (w : ℤ) :
    (if b + 1 = 1 then w else 0) = w - (if b = 1 then w else 0) := by
  have flip : ∀ z : ZMod 2, (z + 1 = 1 ↔ z ≠ 1) := by decide
  by_cases hb : b = 1 <;> simp [flip b, hb]

theorem cellWeight_complement {n : ℕ} (f : BinaryPoint n → ℤ) (y : Equation n) :
    cellWeight f (y + constantOne n) = cellWeight f (constantOne n) - cellWeight f y := by
  rw [cellWeight_constantOne]
  unfold cellWeight
  simp_rw [evaluate_add_constantOne, signedBit_complement]
  rw [Finset.sum_sub_distrib]

/-- Equation (16) in the real circle group ℝ/ℤ. -/
noncomputable def phase {n : ℕ} (r : ℕ) (f : BinaryPoint n → ℤ) (y : Equation n) :
    AddCircle (1 : ℝ) :=
  ((cellWeight f y : ℝ) / (2 : ℝ) ^ r : ℝ)

@[simp] theorem phase_zero {n : ℕ} (r : ℕ) (f : BinaryPoint n → ℤ) :
    phase r f 0 = 0 := by simp [phase]

theorem phase_complement {n : ℕ} (r : ℕ) (f : BinaryPoint n → ℤ) (y : Equation n) :
    phase r f (y + constantOne n) = phase r f (constantOne n) - phase r f y := by
  unfold phase
  rw [cellWeight_complement, Int.cast_sub, sub_div, AddCircle.coe_sub]

/-- The normalization and distinguished-direction hypotheses of Theorem 5.1
hold for equation (16), including arbitrary signed integer weights. -/
theorem phase_is_complementary {n : ℕ} (r : ℕ) (f : BinaryPoint n → ℤ) :
    phase r f 0 = 0 ∧ ∃ e : Equation n, e ≠ 0 ∧
      ∀ y, phase r f (y + e) = phase r f e - phase r f y :=
  ⟨phase_zero r f, constantOne n, constantOne_ne_zero n, phase_complement r f⟩

/-- The normalized derivative used in the near-top induction of Theorem 5.1. -/
def normalizedDerivative {V G : Type*} [AddCommGroup V] [AddCommGroup G]
    (P : V → G) (a y : V) : G := P (y + a) - P y - P a

/-- Normalized derivatives preserve both normalization and the same
complementary direction, as required in Lemma A.2. -/
theorem normalizedDerivative_complementary {V G : Type*} [AddCommGroup V] [AddCommGroup G]
    {P : V → G} {e : V} (hzero : P 0 = 0) (he : ∀ y, P (y + e) = P e - P y) (a : V) :
    normalizedDerivative P a 0 = 0 ∧ ∀ y, normalizedDerivative P a (y + e) =
      normalizedDerivative P a e - normalizedDerivative P a y := by
  constructor
  · simp [normalizedDerivative, hzero]
  · intro y
    unfold normalizedDerivative
    rw [show y + e + a = (y + a) + e by abel, he, he, add_comm e a, he]
    abel

end AffineEvenCounts.Complementarity
