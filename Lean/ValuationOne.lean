module

public import Polarization
public import ValuationOneEstimates
public import ValuationOneQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Theorem 5.1: the induction for complementary phases with nonalternating top.
The remaining analytical inputs are stated in `NearTopInputs`. -/

@[expose] public section
namespace AffineEvenCounts.ValuationOne

variable {V : Type*} [AddCommGroup V]

abbrev Phase (V : Type*) := V → AddCircle (1 : ℝ)

/-- The three hypotheses on the phase in Theorem 5.1. -/
structure Admissible (r : ℕ) (P : Phase V) : Prop where
  degree : HasDegreeLE r P
  at_zero : P 0 = 0
  complementary : ∃ e : V, e ≠ 0 ∧ ∀ x, P (x + e) = P e - P x

/-- For a binary phase of degree at most `r`, this says that the top
form is nonalternating: the doubled phase has degree strictly above `r−2`. -/
def Nonalternating (r : ℕ) (P : Phase V) : Prop :=
  ¬ HasDegreeLE (r-2) (fun x => P x + P x)

theorem Admissible.normalizedDerivative {r : ℕ} {P : Phase V}
    (hp : Admissible (r+1) P) (a : V) :
    Admissible r (Complementarity.normalizedDerivative P a) := by
  obtain ⟨e, he, hc⟩ := hp.complementary
  have hd := Complementarity.normalizedDerivative_complementary hp.at_zero hc a
  exact ⟨(hp.degree a).sub_const (P a), hd.1, e, he, hd.2⟩

variable [Fintype V]

/-- Expected value bound with a quantified deficit on selected directions. -/
private theorem mean_le_sub_density (F : V → ℚ) (S : V → Prop) (p ε : ℚ)
    (hF : ∀ a, F a ≤ p) (hS : ∀ a, S a → F a ≤ p-ε) :
    (∑ a, F a) / (Fintype.card V : ℚ) ≤ p - uniformFraction S * ε := by
  classical
  have hn : (0 : ℚ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  calc
    _ ≤ (∑ a : V, (p - (if S a then (1 : ℚ) else 0) * ε)) / Fintype.card V := by
      apply div_le_div_of_nonneg_right _ hn.le
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : S a
      · simpa [ha] using hS a ha
      · simpa [ha] using hF a
    _ = _ := by
      unfold uniformFraction
      simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, Finset.natCast_card_filter]
      field_simp

/-- The four bounds obtained from the three possible residual top types
in §5.2, after treating rank one and rank two separately. The degree is `m+4`. -/
def LowRankEnvelope (m : ℕ) (a : ℚ) : Prop :=
  let r := m+4
  let q := 2 * dyadic r
  a ≤ (1 - biasFloor m)/2 - q * target r/3 ∨
  a ≤ target r * (1-q) ∨
  a ≤ target r * (1-2*q+2*q^2) ∨
  a ≤ 1/2 + q^2

theorem lowRankEnvelope_gap {m : ℕ} {a : ℚ} (ha : LowRankEnvelope m a) :
    a ≤ target (m+4) - dyadic (m+4) := by
  have hp := target_gt_nine_sixteenths (show 2 ≤ m+4 by omega)
  have he := dyadic_pos (m+4)
  have he' : dyadic (m+4) ≤ 1/16 :=
    (dyadic_antitone (show 4 ≤ m+4 by omega)).trans (by norm_num [dyadic])
  rcases ha with h | h | h | h
  · exact h.trans (bias_after_deletion m)
  · nlinarith [mul_nonneg he.le (sub_nonneg.mpr hp.le)]
  · have hprod := mul_nonneg he.le (sub_nonneg.mpr he')
    have hcoef : 2 * dyadic (m+4) - 4 * dyadic (m+4)^2 ≥ (7/4) * dyadic (m+4) := by
      nlinarith
    have hprod' := mul_le_mul_of_nonneg_left hcoef (target_pos (m+4)).le
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr hp.le)]
  · cases m with
    | zero =>
      norm_num [dyadic, target, RankProducts.factorBlock, Finset.prod_range_succ] at h ⊢
      linarith
    | succ m =>
      have he'' : dyadic (m+1+4) ≤ 1/32 :=
        (dyadic_antitone (show 5 ≤ m+1+4 by omega)).trans (by norm_num [dyadic])
      nlinarith [mul_nonneg he.le (sub_nonneg.mpr he'')]

/-- Analytical inputs for the nonalternating induction, explicitly separated
from the statements proved here. The last field is the projection-and-residual
reduction at contraction rank at most two. It is used only when fewer than 7/8
of the normalized derivatives have nonalternating top. -/
structure NearTopInputs (V : Type*) [AddCommGroup V] [Fintype V] : Prop where
  alternating : ∀ (m : ℕ) (P : Phase V), Admissible (m+3) P →
    ¬ Nonalternating (m+3) P → halfProbability (m+2) P ≤ target (m+3)
  cubicLow : ∀ P : Phase V, Admissible 3 P → Nonalternating 3 P →
    uniformFraction (fun a => Nonalternating 2 (Complementarity.normalizedDerivative P a)) <
      3/4 → halfProbability 2 P ≤ 63/128
  lowRank : ∀ (m : ℕ) (P : Phase V), Admissible (m+4) P → Nonalternating (m+4) P →
    uniformFraction (fun a => Nonalternating (m+3) (Complementarity.normalizedDerivative P a)) <
      7/8 → LowRankEnvelope m (halfProbability (m+3) P)

/-- The rank-at-least-two branch of the nonclassical cubic base in Lemma A.5.
Three quarters of the directions have the stronger quadratic upper bound
`3/8`, and the remaining directions have the unconditional upper bound `3/4`. -/
theorem cubic_high_rank (hbin : ∀ a : V, a+a=0) (P : Phase V) (hP : Admissible 3 P)
    (hmajor : 3/4 ≤ uniformFraction
      (fun a => Nonalternating 2 (Complementarity.normalizedDerivative P a))) :
    halfProbability 2 P ≤ 15/32 := by
  let F := fun a : V => halfProbability 1 (Complementarity.normalizedDerivative P a)
  let S := fun a : V => Nonalternating 2 (Complementarity.normalizedDerivative P a)
  have hF (a : V) : F a ≤ 3/4 := quadratic_upper (hP.normalizedDerivative a).degree
  have hS (a : V) (ha : S a) : F a ≤ 3/4 - 3/8 := by
    have h := nonclassical_quadratic_upper hbin (hP.normalizedDerivative a).degree
      (hP.normalizedDerivative a).at_zero ha
    norm_num at h ⊢
    exact h
  have havg := mean_le_sub_density F S _ _ hF hS
  rw [halfProbability_normalized_succ 0]
  change (∑ a, F a) / Fintype.card V ≤ 15/32
  change 3/4 ≤ uniformFraction S at hmajor
  linarith

/-- Equation (11) in every degree ≥3 follows from the alternating and
small-rank inputs. In the high-rank branch the 7/8 proportion is the actual
uniform proportion of qualifying directions of the given phase. -/
theorem nonalternating_gap (hbin : ∀ a : V, a+a=0) (I : NearTopInputs V) (m : ℕ) (P : Phase V)
    (hP : Admissible (m+3) P) (hn : Nonalternating (m+3) P) :
    halfProbability (m+2) P ≤ target (m+3) - dyadic (m+3) := by
  induction m generalizing P with
  | zero =>
    have hc : halfProbability 2 P ≤ 63/128 := by
      by_cases h : uniformFraction
          (fun a => Nonalternating 2 (Complementarity.normalizedDerivative P a)) < 3/4
      · exact I.cubicLow P hP hn h
      · exact (cubic_high_rank hbin P hP (le_of_not_gt h)).trans (by norm_num)
    exact hc.trans
      (by norm_num [target, RankProducts.factorBlock, dyadic, Finset.prod_range_succ])
  | succ m ih =>
    let S := fun a : V => Nonalternating (m+3) (Complementarity.normalizedDerivative P a)
    by_cases hsmall : uniformFraction S < 7/8
    · exact lowRankEnvelope_gap (I.lowRank m P hP hn hsmall)
    have hlarge : (7/8 : ℚ) ≤ uniformFraction S := le_of_not_gt hsmall
    let F := fun a : V => halfProbability (m+2) (Complementarity.normalizedDerivative P a)
    have hS : ∀ a, S a → F a ≤ target (m+3) - dyadic (m+3) :=
      fun a h => ih _ (hP.normalizedDerivative a) h
    have hF : ∀ a, F a ≤ target (m+3) := by
      intro a
      by_cases h : S a
      · exact (hS a h).trans (sub_le_self _ (dyadic_pos _).le)
      · exact I.alternating m _ (hP.normalizedDerivative a) h
    have hmean := mean_le_sub_density F S _ _ hF hS
    rw [halfProbability_normalized_succ (m+1)]
    change (∑ a, F a) / Fintype.card V ≤ target ((m+3)+1) - dyadic ((m+3)+1)
    rw [target_succ (m+3), dyadic_succ (m+3)]
    have ht := target_le_three_quarters (show 2 ≤ m+3 by omega)
    have he := (dyadic_pos (m+3)).le
    nlinarith only [hmean, mul_nonneg (sub_nonneg.mpr hlarge) he,
      mul_nonneg (sub_nonneg.mpr ht) he]

theorem nearTop_upper_of_inputs (hbin : ∀ a : V, a+a=0) (I : NearTopInputs V) (m : ℕ) (P : Phase V)
    (hP : Admissible (m+3) P) : halfProbability (m+2) P ≤ target (m+3) := by
  by_cases hn : Nonalternating (m+3) P
  · exact (nonalternating_gap hbin I m P hP hn).trans (sub_le_self _ (dyadic_pos _).le)
  · exact I.alternating m P hP hn

/-- Equation (10) for all `r ≥ 2`, reduced to the alternating and low-rank
inputs. The degree-two case is unconditional. -/
theorem nearTop_all_degrees_of_inputs (hbin : ∀ a : V, a+a=0) (I : NearTopInputs V)
    (r : ℕ) (hr : 2 ≤ r) (P : Phase V) (hP : Admissible r P) :
    halfProbability (r-1) P ≤ target r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  cases m with
  | zero =>
    exact (quadratic_upper hP.degree).trans
      (by norm_num [target, RankProducts.factorBlock, Finset.prod_range_succ])
  | succ m =>
    have heq : 2 + (m+1) = m+3 := by omega
    rw [heq] at hP ⊢
    exact nearTop_upper_of_inputs hbin I m P hP

end AffineEvenCounts.ValuationOne
