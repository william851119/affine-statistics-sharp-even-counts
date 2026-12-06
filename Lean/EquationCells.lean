module

public import AffineModel
public import Complementarity

/-! The simultaneous one-cell of a tuple of binary affine equations. Sampling
here runs over all tuples, including dependent and inconsistent systems. -/

@[expose] public section

namespace AffineEvenCounts

open Complementarity

def equationCell {n c : ℕ} (y : Fin c → Equation n) : Finset (Point n) :=
  Finset.univ.filter (fun x => ∀ i, evaluate (y i) x = 1)

noncomputable def equationCountProbability {n : ℕ} (c s : ℕ) (A : Finset (Point n)) : ℚ :=
  ((Finset.univ.filter (fun y : Fin c → Equation n => (A ∩ equationCell y).card = s)).card : ℚ) /
    (Fintype.card (Fin c → Equation n) : ℚ)

end AffineEvenCounts
