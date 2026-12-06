module

public import Polarization
public import ValuationOneEstimates
import Mathlib.Tactic.Linarith

/-! Exact probability identities for the one-row and two-row residuals in
Sections 5.1 and 5.2 of *Sharp affine-subspace statistics at every even count*. -/

@[expose] public section
namespace AffineEvenCounts.ValuationOne.Residuals

variable {Ω : Type*} [Fintype Ω]

noncomputable def mean (f : Ω → ℚ) : ℚ := (∑ ω, f ω) / Fintype.card Ω

def bit (b : Bool) : ℚ := if b then 1 else 0

noncomputable def mass (A : Ω → Bool) : ℚ := mean (fun ω => bit (A ω))

theorem mass_eq_uniformFraction (A : Ω → Bool) : mass A = uniformFraction (fun ω => A ω) := by
  classical
  unfold mass mean uniformFraction
  rw [Finset.natCast_card_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  change bit (A ω) = _
  by_cases h : A ω = true <;> simp [bit, h]

theorem mass_nonneg (A : Ω → Bool) : 0 ≤ mass A := by
  rw [mass_eq_uniformFraction]
  unfold uniformFraction
  positivity

private theorem mean_add (f g : Ω → ℚ) :
    mean (fun ω => f ω + g ω) = mean f + mean g := by
  simp [mean, Finset.sum_add_distrib, add_div]

private theorem mean_sub (f g : Ω → ℚ) :
    mean (fun ω => f ω - g ω) = mean f - mean g := by
  simp [mean, Finset.sum_sub_distrib, sub_div]

private theorem mean_mono {f g : Ω → ℚ} (h : ∀ ω, f ω ≤ g ω) : mean f ≤ mean g := by
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω)
  positivity

def joint (A B : Ω → Bool) : Ω → Bool := fun ω => A ω && B ω
def symDiff (A B : Ω → Bool) : Ω → Bool := fun ω => xor (A ω) (B ω)
def clip (A Z : Ω → Bool) : Ω → Bool := fun ω => A ω && !(Z ω)

/-- In the two-row case the event survives on row values (0,0), reverses
on (1,1), and is empty for the two mixed row values. -/
def twoRows (A Z₁ Z₂ : Ω → Bool) : Ω → Bool :=
  joint (symDiff A Z₁) (symDiff A Z₂)

theorem clip_mass (A Z : Ω → Bool) : mass (clip A Z) = mass A - mass (joint A Z) := by
  unfold mass
  rw [← mean_sub]
  congr 1
  funext ω
  cases ha : A ω <;> cases hz : Z ω <;> simp [bit, clip, joint, ha, hz]

theorem twoRows_mass (A Z₁ Z₂ : Ω → Bool) : mass (twoRows A Z₁ Z₂) =
    mass A - mass (joint A Z₁) - mass (joint A Z₂) + mass (joint Z₁ Z₂) := by
  unfold mass
  rw [← mean_sub, ← mean_sub, ← mean_add]
  congr 1
  funext ω
  cases ha : A ω <;> cases h₁ : Z₁ ω <;> cases h₂ : Z₂ ω <;>
    norm_num [bit, twoRows, symDiff, joint, ha, h₁, h₂]

theorem symDiff_mass (A B : Ω → Bool) :
    mass (symDiff A B) = mass A + mass B - 2 * mass (joint A B) := by
  rw [two_mul]
  unfold mass
  simp only [← mean_add, ← mean_sub]
  congr 1
  funext ω
  cases ha : A ω <;> cases hb : B ω <;> norm_num [bit, joint, symDiff, ha, hb]

private theorem symDiff_mass_le (A B : Ω → Bool) : mass (symDiff A B) ≤ mass A + mass B := by
  rw [symDiff_mass]
  linarith [mass_nonneg (joint A B)]

omit [Fintype Ω] in
private theorem symDiff_cancel (J G H : Ω → Bool) :
    symDiff (symDiff J G) (symDiff J H) = symDiff G H := by
  funext ω
  cases hj : J ω <;> cases hg : G ω <;> cases hh : H ω <;>
    simp [symDiff, hj, hg, hh]

/-- The common clipping principle behind (26) and (27). It takes only the
two rank-domination estimates (23) for the perturbations actually used. -/
theorem rankDomination_intersection (J G H : Ω → Bool) (p : ℚ) (hp : 1/2 ≤ p)
    (hG : mass (symDiff J G) ≤ p - (2*p-1) * mass G)
    (hH : mass (symDiff J H) ≤ p - (2*p-1) * mass H) :
    mass (joint (symDiff J G) (symDiff J H)) ≤ p * (1-mass (symDiff G H)) := by
  have hid := symDiff_mass (symDiff J G) (symDiff J H)
  rw [symDiff_cancel] at hid
  have hsupport := symDiff_mass_le G H
  nlinarith only [hG, hH, hid, mul_nonneg (show 0 ≤ 2*p-1 by linarith)
    (sub_nonneg.mpr hsupport)]

theorem rankDomination_clip (J G Z : Ω → Bool) (p : ℚ) (hp : 1/2 ≤ p)
    (hG : mass (symDiff J G) ≤ p - (2*p-1) * mass G)
    (hGZ : mass (symDiff J (symDiff G Z)) ≤ p - (2*p-1) * mass (symDiff G Z)) :
    mass (clip (symDiff J G) Z) ≤ p * (1 - mass Z) := by
  have h := rankDomination_intersection J G (symDiff G Z) p hp hG hGZ
  have hclip : joint (symDiff J G) (symDiff J (symDiff G Z)) = clip (symDiff J G) Z := by
    funext ω
    cases hj : J ω <;> cases hg : G ω <;> cases hz : Z ω <;>
      simp [clip, joint, symDiff, hj, hg, hz]
  have hz : symDiff G (symDiff G Z) = Z := by
    funext ω; cases hg : G ω <;> cases hz : Z ω <;> simp [symDiff, hg, hz]
  rwa [hclip, hz] at h

theorem rankDomination_twoRows (J G Z₁ Z₂ : Ω → Bool) (p q : ℚ) (hp : 1/2 ≤ p)
    (h₁ : mass (symDiff J (symDiff G Z₁)) ≤ p - (2*p-1) * mass (symDiff G Z₁))
    (h₂ : mass (symDiff J (symDiff G Z₂)) ≤ p - (2*p-1) * mass (symDiff G Z₂))
    (hrow₁ : mass Z₁ = q) (hrow₂ : mass Z₂ = q) (hind : mass (joint Z₁ Z₂) = q^2) :
    mass (twoRows (symDiff J G) Z₁ Z₂) ≤ p * (1-2*q+2*q^2) := by
  have h := rankDomination_intersection J (symDiff G Z₁) (symDiff G Z₂) p hp h₁ h₂
  have hassoc (Z : Ω → Bool) : symDiff J (symDiff G Z) = symDiff (symDiff J G) Z := by
    funext ω
    cases hj : J ω <;> cases hg : G ω <;> cases hz : Z ω <;> simp [symDiff, hj, hg, hz]
  rw [symDiff_cancel, symDiff_mass, hrow₁, hrow₂, hind, hassoc, hassoc] at h
  unfold twoRows
  convert h using 2
  ring

end AffineEvenCounts.ValuationOne.Residuals
