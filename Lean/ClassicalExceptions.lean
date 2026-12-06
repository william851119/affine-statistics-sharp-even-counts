module

public import SmallSupportCubes
public import NormalCounts

/-! The exceptional binary polynomials in the classical derivative induction. -/

@[expose] public section
namespace AffineEvenCounts.ClassicalPhases
open scoped Classical
abbrev Bit := ZMod 2
variable {V : Type*} [AddCommGroup V] [Module Bit V]

/-- A kernel indicator, with values in the field of two elements. -/
noncomputable def kernelIndicator {r : ℕ} (L : V →ₗ[Bit] Point r) (x : V) : Bit :=
  if L x = 0 then 1 else 0

/-- A binary polynomial agrees with a minimal subspace indicator up to terms
of degree below the tested order. Constants are allowed in those terms. -/
def Exceptional (r c : ℕ) (f : V → Bit) : Prop :=
  ∃ L : V →ₗ[Bit] Point r, Function.Surjective L ∧
    HasDegreeLE (c-1) (fun x => f x - kernelIndicator L x)

/-- Probability of the rooted binary cube taking its nonzero value. -/
noncomputable def hitFraction [Fintype V] (c : ℕ) (f : V → Bit) : ℚ :=
  uniformFraction (fun v : Fin c → V => cubeDiff (List.ofFn v) f 0 = 1)

end AffineEvenCounts.ClassicalPhases
