module

public import NegativeRankTwo
public import NoNegativeRankTwo
public import CubicPairing
public import CubicSimpleCore

/-! The two possible signs of the quadratic-derivative test in the
estimate for a nonbasic cubic. -/

@[expose] public section
namespace AffineEvenCounts.ClassicalCubic
open ClassicalPhases BasicCubic CubicEight CubicAnchor AlternatingForms
local notation "𝔽" => ZMod 2
universe u

theorem nonbasic_of_simple_core (S : NegativeRankTwo.SimpleCore.{u}) (V : Type u)
    [AddCommGroup V] [Module 𝔽 V] [Fintype V] : CubicPairing.NonbasicBound V := by
  intro f hf hz hr
  have h : -35/256≤correlation f f f := by
    by_cases h : ∃ a, bias (test f a)= -1/2
    · obtain ⟨a,ha⟩ := h
      exact NegativeRankTwo.bound_of_simple S hf hz hr a ha
    · exact NoNegativeRankTwo.nonbasic_lower hf hz hr (fun a ha => h ⟨a,ha⟩)
  rwa [CubicRows.corr_parity,←hitFraction_two hz] at h

/-- A normalized binary cubic with essential dimension at least six has
signed two-direction average at least −35/256. -/
theorem nonbasic (V : Type u) [AddCommGroup V] [Module 𝔽 V] [Fintype V] :
    CubicPairing.NonbasicBound V := by
  apply nonbasic_of_simple_core
  intro W _ _ _ g hg hz hs a b hzero hnon
  exact CubicSimpleCore.simple_core hg hz hs hzero hnon

end AffineEvenCounts.ClassicalCubic
