module

public import ClassicalBase
public import ClassicalCircle

/-! The sharp classical cubic two-direction bound. A sparse Walsh twist has
many additive triples: for a support point x, the two cubics q(y) and
q(x+y) have a common support of density at least 1/64. -/

@[expose] public section
namespace AffineEvenCounts.ClassicalCubic
open scoped BigOperators Classical
open ClassicalPhases ClassicalTwoPoint
local notation "𝔽" => ZMod 2

variable {V : Type*} [AddCommGroup V]

/-- Pointwise multiplication adds the degree bounds. -/
theorem degree_mul {a b : ℕ} {f g : V → 𝔽} (hf : HasDegreeLE a f) (hg : HasDegreeLE b g) :
    HasDegreeLE (a+b) (fun x => f x*g x) := by
  induction a generalizing b f g with
  | zero =>
    rw [show (fun x => f x*g x) = fun x => f 0*g x from funext (fun x => by rw [hf x])]
    rw [Nat.zero_add]
    exact SmallSupport.degree_map hg (AddMonoidHom.mulLeft (f 0))
  | succ a ih =>
    induction b generalizing g with
    | zero =>
      rw [show (fun x => f x*g x) = fun x => g 0*f x from funext (fun x => by rw [hg x,mul_comm])]
      exact SmallSupport.degree_map hf (AddMonoidHom.mulLeft (g 0))
    | succ b ihb =>
      intro v
      have h₁ := ih (hf v) (hg.translate v)
      have h₂ := ihb (hg v)
      have eqn : diff v (fun x => f x*g x) = fun x =>
          diff v f x * g (x+v) + f x * diff v g x := by funext x; simp [diff]; ring
      rw [eqn]
      rw [show a+1+b = a+(b+1) by omega] at h₂
      rw [show (a+1).add b = a+(b+1) by change a+1+b=a+(b+1); omega]
      exact h₁.add h₂

variable [Fintype V]

omit [AddCommGroup V] in
theorem density_support (q : V → 𝔽) :
    density q = (supportPoints q).card / (Fintype.card V : ℚ) := by
  unfold density uniformFraction
  congr 2
  apply congrArg Finset.card
  ext x
  simp

theorem min_density {r : ℕ} {q : V → 𝔽} (hq : HasDegreeLE r q)
    (hne : ∃ x, q x≠0) : 1/(2:ℚ)^r ≤ density q := by
  rw [density_support]
  apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast Fintype.card_pos)).mpr
  rw [one_mul,mul_comm]
  exact_mod_cast minimumSupport hq hne

/-- An intersection of two translates of the cubic support contains a
point at zero whenever the translating vector is in the support. -/
theorem cubic_triples {q : V → 𝔽} (hq : HasDegreeLE 3 q) (h0 : q 0≠0) :
    density q / 64 ≤ triples q := by
  have hi (x : V) : TwoPoint.bit (q x≠0)/64 ≤
      𝔼 y, TwoPoint.bit (q x≠0 ∧ q y≠0 ∧ q (x+y)≠0) := by
    by_cases hx : q x≠0
    · have hp := degree_mul hq (hq.translate x)
      have hne : ∃ y, q y*q (y+x)≠0 := ⟨0,by simpa using mul_ne_zero h0 hx⟩
      have hbound := min_density hp hne
      rw [density, TwoPoint.fraction_eq_expect] at hbound
      norm_num only [show (3:ℕ)+3=6 by decide, show (2:ℚ)^6=64 by norm_num] at hbound
      simpa [hx,TwoPoint.bit, mul_ne_zero_iff,add_comm x] using hbound
    · simp [hx,TwoPoint.bit]
  have h := Finset.expect_le_expect (s := Finset.univ) (fun x _ => hi x)
  rw [density, TwoPoint.fraction_eq_expect, div_eq_mul_inv, Finset.expect_mul]
  unfold triples
  rw [TwoPoint.fraction_eq_expect]
  change _ ≤ TwoPoint.pairMean (fun x y z => TwoPoint.bit (q x≠0 ∧ q y≠0 ∧ q z≠0))
  rw [TwoPoint.pairMean_iter]
  simpa only [div_eq_mul_inv] using h

variable [Module 𝔽 V]

private theorem normalized_two_le {f : V → 𝔽} (h0 : f 0=0) (hf : HasDegreeLE 3 f) :
    hitFraction 2 f ≤ 21/32 := by
  classical
  by_cases he : Exceptional 3 2 f
  · rw [exceptional_hitFraction he (by decide)]
    norm_num [beta,Finset.prod_range_succ]
  obtain ⟨u,hu⟩ := exists_sparse_twist f
  let q := twist f u
  have hq : HasDegreeLE 3 q := twist_degree (by decide) hf u
  have hq0 : q 0≠0 := by simp [q,twist,h0]
  have hn : 0 < (Fintype.card V : ℚ) := by exact_mod_cast Fintype.card_pos
  have hfloor : 3/16 ≤ density q := by
    rw [density_support]
    apply (div_le_div_iff₀ (by norm_num) hn).mpr
    by_contra! hl
    have hh : 4*(2^3*(supportPoints q).card) < 7*Fintype.card V := by
      exact_mod_cast (show (4:ℚ)*(2^3*(supportPoints q).card) < 7*Fintype.card V by linarith)
    rcases SmallSupport.small_support_gap (by decide : 0<3) hq ⟨0,hq0⟩ hh with h | h
    · exact he (exceptional_of_fiber h0 u h.1)
    · have hcount : (2:ℚ)*(2^3*(supportPoints q).card) = 3*Fintype.card V := by exact_mod_cast h.1
      linarith
  rw [hitFraction_two h0]
  by_contra! hbad
  have hceil : density q < 11/32 := by change density q ≤ _ at hu; linarith
  have hpar : parityFraction f = 1-3*density q+6*(density q)^2-4*triples q :=
    parity_eq_density_triples f u
  have htri := cubic_triples hq hq0
  nlinarith [mul_nonneg (sub_nonneg.mpr hfloor) (sub_nonneg.mpr hceil.le)]

/-- The sharp classical cubic bound, including unnormalized cubics. -/
theorem binary_two_le {f : V → 𝔽} (hf : HasDegreeLE 3 f) : hitFraction 2 f ≤ 21/32 := by
  rw [← hitFraction_sub_const 1 f (f 0)]
  exact normalized_two_le (sub_self _) (hf.sub_const (f 0))

theorem circle_two_le {P : V → TopForm.Circle} (hp : HasDegreeLE 3 P) (h₂ : ∀ x, P x+P x=0) :
    halfProbability 2 P ≤ 21/32 := by
  rw [halfProbability_eq_hitFraction h₂]
  exact binary_two_le (binaryPhase_degree hp h₂)

end AffineEvenCounts.ClassicalCubic
