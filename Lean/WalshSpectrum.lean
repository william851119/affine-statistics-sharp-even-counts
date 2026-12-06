module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rational Walsh coefficients on a finite binary vector space. -/

@[expose] public section
open scoped BigOperators
namespace AffineEvenCounts.Walsh

local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

abbrev Dual (V : Type*) [AddCommGroup V] [Module 𝔽 V] := Module.Dual 𝔽 V

def sign (z : 𝔽) : ℚ := if z = 0 then 1 else -1

theorem sign_add (a b : 𝔽) : sign (a+b) = sign a * sign b := by
  rcases (show ∀ z : 𝔽, z=0 ∨ z=1 by decide) a with rfl | rfl <;>
    rcases (show ∀ z : 𝔽, z=0 ∨ z=1 by decide) b with rfl | rfl <;>
    simp [sign, show (1:𝔽)+1=0 by decide]

theorem sign_sq (a : 𝔽) : sign a * sign a = 1 := by
  unfold sign; split <;> norm_num

def char (u : Dual V) (x : V) : ℚ := sign (u x)

theorem char_add (u : Dual V) (x y : V) : char u (x+y) = char u x * char u y := by
  simp only [char, map_add, sign_add]

theorem char_dual_add (u v : Dual V) (x : V) : char (u+v) x = char u x * char v x :=
  sign_add _ _

variable [Fintype V]
noncomputable local instance : Fintype (Dual V) := by
  classical exact Fintype.ofInjective (fun u : Dual V => (u : V → 𝔽)) DFunLike.coe_injective

noncomputable def coeff (g : V → ℚ) (u : Dual V) : ℚ := 𝔼 x, g x * char u x

theorem dual_card : Fintype.card (Dual V) = Fintype.card V := by
  rw [Module.card_eq_pow_finrank (K := 𝔽) (V := Dual V),
    Module.card_eq_pow_finrank (K := 𝔽) (V := V), Subspace.dual_finrank_eq]

theorem orthogonal (x : V) [DecidableEq V] :
    (∑ u : Dual V, char u x) = if x = 0 then (Fintype.card V : ℚ) else 0 := by
  classical
  by_cases hx : x=0
  · simp [hx, char, sign, dual_card]
  · simp only [hx, ↓reduceIte]
    obtain ⟨v, hv⟩ := Module.Projective.exists_dual_eq_one 𝔽 hx
    have hc : char v x = -1 := by simp [char, hv, sign]
    have h := Equiv.sum_comp (Equiv.addRight v) (fun u : Dual V => char u x)
    simp only [Equiv.coe_addRight, char_dual_add, hc, mul_neg, mul_one, Finset.sum_neg_distrib] at h
    linarith

theorem inverse (g : V → ℚ) (x : V) : (∑ u : Dual V, coeff g u * char u x) = g x := by
  classical
  simp_rw [coeff, Finset.expect_mul, mul_assoc, ← char_add]
  rw [← Finset.expect_sum_comm]
  simp_rw [← Finset.mul_sum, orthogonal]
  have h (y : V) : y+x=0 ↔ y=x := by
    have hxx : x+x=0 := by
      calc
        _ = ((1:𝔽)+1) • x := by rw [add_smul, one_smul]
        _ = 0 := by rw [show (1:𝔽)+1=0 by decide, zero_smul]
    exact ⟨fun h => add_right_cancel (h.trans hxx.symm), fun h => h ▸ hxx⟩
  simp_rw [h, mul_comm (g _)]
  exact Finset.expect_boole_mul' _ _

theorem parseval (g : V → ℚ) :
    (∑ u : Dual V, coeff g u ^ 2) = 𝔼 x, g x ^ 2 := by
  calc
    _ = ∑ u : Dual V, 𝔼 x, g x * (coeff g u * char u x) := by
      apply Finset.sum_congr rfl
      intro u _
      conv_lhs => rw [pow_two]; lhs; unfold coeff
      rw [Finset.expect_mul]
      apply Finset.expect_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [← Finset.expect_sum_comm]
      simp_rw [← Finset.mul_sum, inverse, pow_two]

theorem third_moment (g : V → ℚ) :
    (∑ u : Dual V, coeff g u ^ 3) = 𝔼 x, 𝔼 y, g x * g y * g (x+y) := by
  calc
    _ = ∑ u : Dual V, 𝔼 x, 𝔼 y, (g x * g y) * (coeff g u * char u (x+y)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [pow_succ, pow_two]
      conv_lhs => lhs; unfold coeff
      rw [Finset.expect_mul_expect, Finset.expect_mul]
      apply Finset.expect_congr rfl
      intro x _
      rw [Finset.expect_mul]
      apply Finset.expect_congr rfl
      intro y _
      rw [char_add]; ring
    _ = _ := by
      rw [← Finset.expect_sum_comm]
      simp_rw [← Finset.expect_sum_comm, ← Finset.mul_sum, inverse]

theorem exists_coeff_le_correlation (g : V → ℚ) (hg : ∀ x, g x * g x = 1) :
    ∃ u : Dual V, coeff g u ≤ 𝔼 x, 𝔼 y, g x * g y * g (x+y) := by
  classical
  let c := 𝔼 x, 𝔼 y, g x * g y * g (x+y)
  obtain ⟨u, _, hmin⟩ := Finset.exists_min_image Finset.univ (coeff g) Finset.univ_nonempty
  refine ⟨u, ?_⟩
  have h2 := parseval g
  simp only [pow_two, hg, Fintype.expect_const] at h2
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Dual V))) fun v hv =>
    mul_le_mul_of_nonneg_right (hmin v hv) (sq_nonneg (coeff g v))
  rw [← Finset.mul_sum] at hsum
  simp_rw [pow_two] at hsum
  rw [h2, mul_one] at hsum
  rw [← third_moment]
  apply hsum.trans_eq
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- On an eight-point group some Walsh coefficient has squared magnitude
larger than 1/16. -/
theorem exists_sq_gt_sixteenth (hcard : Fintype.card V = 8) (g : V → ℚ)
    (hg : ∀ x, g x*g x = 1) : ∃ l : Dual V, 1/16 < (coeff g l)^2 := by
  classical
  by_contra! hh
  have hp := parseval g
  simp only [pow_two,hg,Fintype.expect_const] at hp
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Dual V))) (fun l _ => hh l)
  simp only [pow_two,hp,Finset.sum_const,Finset.card_univ,dual_card,hcard,nsmul_eq_mul] at h
  norm_num at h

end AffineEvenCounts.Walsh
