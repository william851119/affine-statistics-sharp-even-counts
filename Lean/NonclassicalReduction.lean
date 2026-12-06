module

public import AlternatingForms
public import ClassicalExceptions
public import HyperplaneLift
public import Mathlib.LinearAlgebra.Multilinear.Curry

/-! The doubled polynomial and the radical used to distinguish the two cases
in the nonclassical degree induction. -/

@[expose] public section
namespace AffineEvenCounts.Nonclassical
local notation "𝔽" => ZMod 2
abbrev Circle := TopForm.Circle
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

def double (P : V → Circle) (x : V) : Circle := P x+P x

def strongBound [Fintype V] (r c : ℕ) (P : V → Circle) : Prop :=
  halfProbability c P ≤ beta r c * (1-2/(2:ℚ)^r)

/-- The sole induction step for a doubled polynomial with a hyperplane radical.
The tested order is c+3, and the exact degree of the doubled polynomial is t+2. -/
def RankOneStep (V : Type*) [AddCommGroup V] [Module 𝔽 V] [Fintype V] : Prop :=
  ∀ (c t r : ℕ) (P : V → Circle), c+5 ≤ r → c ≤ t → P 0=0 → HasDegreeLE r P →
    HasDegreeLE (t+2) (double P) → ¬HasDegreeLE (t+1) (double P) →
    ∀ K : Submodule 𝔽 V, AlternatingForms.codim K = 1 →
      (∀ a, a ∈ K ↔ HasDegreeLE t (diff a (double P))) →
      (∀ Q : V → Circle, Q 0=0 → HasDegreeLE r Q → HasDegreeLE (t+1) (double Q) →
        ¬HasDegreeLE (c+1) (double Q) → strongBound r (c+3) Q) →
      strongBound r (c+3) P

theorem mem_top_kernel_iff {t : ℕ} {D : V → Circle} (hD : HasDegreeLE (t+2) D) (a : V) :
    a ∈ (TopForm.multilinear hD).curryLeft.ker ↔ HasDegreeLE t (diff a D) := by
  rw [LinearMap.mem_ker, ← TopForm.multilinear_eq_zero_iff (hD a)]
  have he : (TopForm.multilinear hD).curryLeft a = TopForm.multilinear (hD a) := by
    ext v
    exact TopForm.multilinear_cons hD a v
  rw [he]

theorem ker_eq_of_low_directions {t : ℕ} {D : V → Circle} (hD : HasDegreeLE (t+2) D)
    (K : Submodule 𝔽 V) (hK : ∀ a, a∈K ↔ HasDegreeLE t (diff a D)) :
    K = (TopForm.multilinear hD).curryLeft.ker := by
  ext a
  exact (hK a).trans (mem_top_kernel_iff hD a).symm

end AffineEvenCounts.Nonclassical
