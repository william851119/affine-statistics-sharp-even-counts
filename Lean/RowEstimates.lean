module

public import HyperplaneRows
public import ValuationOneConditional
import ValuationOneResiduals

/-! Clipping and reversal of the all-one row, the two consequences of (2.7)
used in the inner induction on the degree of the doubled phase. -/

@[expose] public section
namespace AffineEvenCounts.HyperplaneRows

local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

private theorem algebra {m p B H J : ℚ} (hm : 3 ≤ m) (hB : B≤p) (hH : H≤p)
    (hj : (m-1)*J=B-H/m) :
    B-J ≤ (1-1/m)*p ∧ B+1/m-2*J ≤ p-(2*p-1)/m := by
  have hz : 0<m := by linarith
  have hz' : 0<m-1 := by linarith
  constructor
  · apply (mul_le_mul_iff_of_pos_left hz').mp
    calc
      (m-1)*(B-J) = (m-2)*B + H/m := by linarith only [hj]
      _ ≤ (m-2)*p+p/m := add_le_add (mul_le_mul_of_nonneg_left hB (by linarith))
        (div_le_div_of_nonneg_right hH hz.le)
      _ = _ := by field_simp; ring
  · apply (mul_le_mul_iff_of_pos_left hz').mp
    calc
      (m-1)*(B+1/m-2*J) = (m-3)*B + 2*(H/m) + (m-1)*(1/m) := by
        linarith only [hj]
      _ ≤ (m-3)*p + 2*(p/m) + (m-1)*(1/m) := by gcongr
      _ = _ := by field_simp; ring

open scoped Classical in
/-- Removing all successful all-one rows and interchanging success and failure
on that row obey the two bounds asserted after (2.7). -/
theorem clip_toggle [FiniteDimensional 𝔽 V] {c : ℕ} (hc : 2≤c)
    (L : V →ₗ[𝔽] 𝔽) {u : V} (hu : L u=1) (P : V → 𝔽) {p : ℚ}
    (hB : booleanProbability c P ≤ p) (hK : booleanProbability c (fun x : L.ker => P x.val) ≤ p) :
    uniformFraction (fun a : Fin c → V => successes P a ∧ ¬(∀ i, L (a i)=1)) ≤
      (1-1/(2:ℚ)^c)*p ∧
    uniformFraction (fun a : Fin c → V => (successes P a ↔ ¬(∀ i, L (a i)=1))) ≤
      p-(2*p-1)/(2:ℚ)^c := by
  classical
  let b : Point c := fun _ => 1
  let A := fun a : Fin c → V => decide (successes P a)
  let Z := fun a : Fin c → V => decide (∀ i, L (a i)=1)
  have htag (a : Fin c → V) : tag L a=b ↔ ∀ i, L (a i)=1 := funext_iff
  have hb : b≠0 := fun h => one_ne_zero (congrFun h (⟨0, by omega⟩ : Fin c))
  have hm : 3 ≤ (2:ℚ)^c := by
    have h := pow_le_pow_right₀ (show (1:ℚ)≤2 by norm_num) hc
    norm_num at h
    linarith
  have hj := clipped_joint_identity L hu P b hb
  have hA : ValuationOne.Residuals.mass A = booleanProbability c P := by
    simp only [ValuationOne.Residuals.mass_eq_uniformFraction, A, decide_eq_true_eq, booleanProbability]
  have hZ : ValuationOne.Residuals.mass Z = 1/(2:ℚ)^c := by
    have hr := ValuationOne.row_density L u hu c (fun _ => True)
    have hfull : uniformFraction (fun _ : Fin c → L.ker => True) = 1 := by
      unfold uniformFraction
      simp only [Finset.filter_true, Finset.card_univ]
      exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    simpa only [ValuationOne.Residuals.mass_eq_uniformFraction, Z, decide_eq_true_eq,
      and_true, hfull, mul_one, ValuationOne.dyadic, div_pow, one_pow] using hr
  have hJ : ValuationOne.Residuals.mass (ValuationOne.Residuals.joint A Z) =
      uniformFraction (fun a : Fin c → V => tag L a=b ∧ successes P a) := by
    simp only [ValuationOne.Residuals.mass_eq_uniformFraction, ValuationOne.Residuals.joint,
      A,Z,Bool.and_eq_true, decide_eq_true_eq, htag, and_comm]
  have bounds := algebra hm hB hK hj
  constructor
  · have h := ValuationOne.Residuals.clip_mass A Z
    rw [hA,hJ] at h
    rw [ValuationOne.Residuals.mass_eq_uniformFraction] at h
    simp only [ValuationOne.Residuals.clip, A,Z, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq] at h
    rw [h]
    exact bounds.1
  · have h := ValuationOne.Residuals.symDiff_mass A Z
    rw [hA,hZ,hJ,ValuationOne.Residuals.mass_eq_uniformFraction] at h
    have hi (a : Fin c → V) : (ValuationOne.Residuals.symDiff A Z a = true) ↔
        (successes P a ↔ ¬∀ i, L (a i)=1) := by
      by_cases ha : successes P a <;> by_cases hz : ∀ i, L (a i)=1 <;>
        simp [ValuationOne.Residuals.symDiff, A,Z,ha,hz]
    simp_rw [hi] at h
    rw [h]
    exact bounds.2

end AffineEvenCounts.HyperplaneRows
