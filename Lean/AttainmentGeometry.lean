module

public import AffineModel
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.GroupTheory.Index
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Parallel fibers in a binary affine flat

The attaining examples are inverse images of point sets under lists of binary
linear forms. A surjective restriction of the forms to the direction of a flat
makes all fibers in that flat have the same cardinality.
-/

@[expose] public section

namespace AffineEvenCounts.Attainment

local notation "𝔽" => ZMod 2

/-- Surjective homomorphisms give equally sized fibers over every selected value. -/
theorem card_pullback {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Finite G] [Finite H] (f : G →+ H) (hf : Function.Surjective f) (p : H → Prop) :
    Nat.card {x : G // p (f x)} = Nat.card {y : H // p y} * Nat.card f.ker := by
  classical
  let sectionOf : H → G := Function.surjInv hf
  have hsection (y : H) : f (sectionOf y) = y := Function.surjInv_eq hf y
  let e : {x : G // p (f x)} ≃ {y : H // p y} × f.ker := {
    toFun := fun x => (⟨f x, x.property⟩,
      ⟨x - sectionOf (f x), by simp [AddMonoidHom.mem_ker, hsection]⟩)
    invFun := fun ⟨y, z⟩ => ⟨z + sectionOf y, by
      rw [map_add, (show f z = 0 from z.property), zero_add, hsection]
      exact y.property⟩
    left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
    right_inv := by
      rintro ⟨y, z⟩
      apply Prod.ext
      · apply Subtype.ext
        exact (map_add ..).trans (by simp [show f z = 0 from z.property, hsection])
      · apply Subtype.ext
        change (z : G) + sectionOf y - sectionOf (f (z + sectionOf y)) = z
        rw [map_add, (show f z = 0 from z.property), zero_add, hsection, add_sub_cancel_right] }
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)

/-- Simultaneous restriction of a tuple of linear forms to a subspace. -/
def restrictRows {n m : ℕ} (W : Submodule 𝔽 (Point n)) :
    (Fin m → Module.Dual 𝔽 (Point n)) →+ (Fin m → Module.Dual 𝔽 W) where
  toFun b i := W.dualRestrict (b i)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem restrictRows_surjective {n m : ℕ} (W : Submodule 𝔽 (Point n)) :
    Function.Surjective (restrictRows (m := m) W) := by
  intro b
  exact ⟨fun i => Subspace.dualLift W (b i),
    funext (fun i => Subspace.dualRestrict_leftInverse W (b i))⟩

/-- Evaluating independent linear forms maps onto the entire target space. -/
theorem rows_surjective {V : Type*} [AddCommGroup V] [Module 𝔽 V] {m : ℕ}
    (b : Fin m → Module.Dual 𝔽 V) (hi : LinearIndependent 𝔽 b) :
    Function.Surjective (LinearMap.pi b) := by
  apply LinearMap.dualMap_injective_iff.mp
  let e := (Pi.basisFun 𝔽 (Fin m)).dualBasis
  apply LinearMap.injective_of_linearIndependent e.span_eq
  convert hi using 1
  ext i x
  simp [e]

/-- The union of those simultaneous fibers whose values belong to `T`. -/
noncomputable def parallelUnion {n m : ℕ} (b : Fin m → Module.Dual 𝔽 (Point n))
    (T : Finset (Point m)) : Finset (Point n) := by
  classical
  exact Finset.univ.filter fun x => (LinearMap.pi b) x ∈ T

/-- For a flat `v + W` on which the chosen forms are independent, every selected
value contributes exactly `2^(d-m)` points to the intersection. -/
theorem card_inter_parallelUnion {n m d : ℕ} (b : Fin m → Module.Dual 𝔽 (Point n))
    (T : Finset (Point m)) (F : Finset (Point n)) (W : Submodule 𝔽 (Point n))
    (v : Point n) (hd : Module.finrank 𝔽 W = d)
    (hF : ∀ x : Point n, x ∈ F ↔ x - v ∈ W)
    (hi : LinearIndependent 𝔽 (restrictRows W b)) :
    (parallelUnion b T ∩ F).card = T.card * 2 ^ (d - m) := by
  classical
  let f := LinearMap.pi b
  let g := LinearMap.pi (restrictRows W b)
  have hg : Function.Surjective g := rows_surjective _ hi
  have hg_apply (w : W) : g w = f (w : Point n) := rfl
  have hker_rank : Module.finrank 𝔽 (LinearMap.ker g) = d - m := by
    have h := g.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hg, finrank_top, Module.finrank_fin_fun, hd] at h
    omega
  have hker : Nat.card g.toAddMonoidHom.ker = 2 ^ (d - m) := by
    change Nat.card (LinearMap.ker g) = _
    rw [Module.natCard_eq_pow_finrank (K := 𝔽), Nat.card_zmod, hker_rank]
  let p := fun y : Point m => y + f v ∈ T
  let shiftTarget : {y : Point m // p y} ≃ T := {
    toFun := fun y => ⟨y + f v, y.property⟩
    invFun := fun t => ⟨t - f v, by simp [p]⟩
    left_inv := fun y => Subtype.ext (add_sub_cancel_right _ _)
    right_inv := fun t => Subtype.ext (sub_add_cancel _ _) }
  let shiftFlat : ↥(parallelUnion b T ∩ F) ≃ {w : W // p (g w)} := {
    toFun := fun x =>
      let w : W := ⟨x - v, (hF x).mp (Finset.mem_inter.mp x.property).2⟩
      ⟨w, by
        change g w + f v ∈ T
        rw [hg_apply, ← map_add, sub_add_cancel]
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp x.property).1).2⟩
    invFun := fun w => ⟨(w.val : Point n) + v, Finset.mem_inter.mpr ⟨by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change f ((w.val : Point n) + v) ∈ T
      rw [map_add, ← hg_apply]
      exact w.property,
      (hF _).mpr (by simp)⟩⟩
    left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
    right_inv := fun w => Subtype.ext (Subtype.ext (add_sub_cancel_right _ _)) }
  calc
    _ = Nat.card {w : W // p (g w)} := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_congr shiftFlat
    _ = Nat.card {y : Point m // p y} * Nat.card g.toAddMonoidHom.ker :=
      card_pullback g.toAddMonoidHom hg p
    _ = _ := by
      rw [Nat.card_congr shiftTarget, hker]
      simp

end AffineEvenCounts.Attainment
