module

public import ClassicalCircle
public import ClassicalInduction

/-! Sharp higher-valuation cube bound for classical (two-torsion) phases. -/

@[expose] public section
namespace AffineEvenCounts.ClassicalPhases

variable {V : Type*} [AddCommGroup V] [Module Bit V] [Fintype V]

/-- The classical case of the sharp bound, including orders zero and one. -/
theorem classical_halfProbability_le {r c : ℕ} {P : V → TopForm.Circle}
    (hcr : c+2 ≤ r) (hp : HasDegreeLE r P) (h₂ : ∀ x, P x+P x=0) :
    halfProbability c P ≤ RankProducts.basisProbability r c := by
  rcases c with _ | _ | c
  · change uniformFraction _ ≤ _
    rw [uniform_eq_card]
    simp only [RankProducts.basisProbability, Finset.range_zero, Finset.prod_empty]
    apply (div_le_one (by exact_mod_cast Fintype.card_pos)).mpr
    exact_mod_cast (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq
      (Nat.card_eq_fintype_card (α := Fin 0 → V))
  · simpa [RankProducts.basisProbability] using halfProbability_one_le hp
  · rw [halfProbability_eq_hitFraction h₂]
    exact sharp_hitFraction (by omega) hcr (binaryPhase_degree hp h₂)

theorem classical_halfProbability_robust {r c : ℕ} {P : V → TopForm.Circle}
    (hc : 2 ≤ c) (hcr : c+2 ≤ r) (hp : HasDegreeLE r P) (h₂ : ∀ x, P x+P x=0)
    (hn : ¬ Exceptional r c (binaryPhase P)) :
    halfProbability c P ≤ RankProducts.basisProbability r c * (1-(1/(2:ℚ)^r)*(1+1/(2:ℚ)^c)) := by
  rw [halfProbability_eq_hitFraction h₂]
  exact robust_hitFraction hc hcr (binaryPhase_degree hp h₂) hn

end AffineEvenCounts.ClassicalPhases
