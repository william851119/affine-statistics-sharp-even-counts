module

public import AffineModel
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FieldSimp

/-! The fraction of ordered independent normals over a finite binary vector
space, including the empty list. The cardinality of ordered independent
vectors is mathlib's `card_linearIndependent`. -/

@[expose] public section

namespace AffineEvenCounts

theorem card_independent_eq_beta_mul {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] {m : ℕ} (hm : m ≤ Module.finrank (ZMod 2) V) :
    (Nat.card {u : Fin m → V // LinearIndependent (ZMod 2) u} : ℚ) =
      beta (Module.finrank (ZMod 2) V) m * (Nat.card (Fin m → V) : ℚ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let n := Module.finrank (ZMod 2) V
  have hV : Nat.card V = 2 ^ n := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  rw [card_linearIndependent hm, ZMod.card, Nat.card_fun, Nat.card_fin, hV]
  change (↑(∏ i : Fin m, (2 ^ n - 2 ^ (i : ℕ) : ℕ)) : ℚ) =
    beta n m * (↑((2 ^ n : ℕ) ^ m) : ℚ)
  push_cast
  rw [beta, ← Fin.prod_univ_eq_prod_range,
    show ((2 : ℚ) ^ n) ^ m = ∏ _ : Fin m, (2 : ℚ) ^ n by simp]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide) (i.isLt.le.trans hm))]
  push_cast
  field_simp
  rfl

end AffineEvenCounts
