module

public import EquationCells
public import NormalCounts
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Conditioning a random system of binary affine equations on independent
normal rows gives the uniform distribution on distinct affine flats. -/

@[expose] public section

namespace AffineEvenCounts

open Complementarity

abbrev IndependentNormals {n c : ℕ} (y : Fin c → Equation n) : Prop :=
  LinearIndependent (ZMod 2) (fun i => (y i).1)

private noncomputable def rowDual (n : ℕ) :
    Point n ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (Point n) :=
  (Pi.basisFun (ZMod 2) (Fin n)).constr (ZMod 2)

private theorem evaluate_rowDual {n : ℕ} (y : Equation n) (x : Point n) :
    evaluate y x = rowDual n y.1 x + y.2 := by
  simp [evaluate, rowDual, mul_comm]

private theorem mem_cell {n c : ℕ} (y : Fin c → Equation n) (x : Point n) :
    x ∈ equationCell y ↔ ∀ i, evaluate (y i) x = 1 := by simp [equationCell]

/-- An independent tuple cuts out a translate of the kernel of its normal matrix. -/
theorem equationCell_isAffineFlat {n c : ℕ} (y : Fin c → Equation n)
    (hy : IndependentNormals y) : IsAffineFlat (n - c) (equationCell y) := by
  let M : Matrix (Fin c) (Fin n) (ZMod 2) := fun i => (y i).1
  have hi : LinearIndependent (ZMod 2) M.row := hy
  let L := M.mulVecLin
  let target : Point c := fun i => 1 - (y i).2
  have hsurj : Function.Surjective L := hi.mulVec_surjective
  obtain ⟨v, hv⟩ := hsurj target
  refine ⟨LinearMap.ker L, v, ?_, ?_⟩
  · have hd := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hd
    apply Nat.eq_sub_of_add_eq
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Nat.add_comm] using hd
  · intro x
    rw [mem_cell, LinearMap.mem_ker, map_sub, sub_eq_zero, hv]
    change (∀ i, (∑ j, (y i).1 j * x j) + (y i).2 = 1) ↔ L x = target
    change _ ↔ (fun i => ∑ j, (y i).1 j * x j) = target
    simp only [funext_iff, eq_sub_iff_add_eq, target]

private noncomputable def annRows {n : ℕ} (W : Submodule (ZMod 2) (Point n)) :=
  W.dualAnnihilator.comap (rowDual n).toLinearMap

private theorem annRows_dim {n : ℕ} (W : Submodule (ZMod 2) (Point n)) :
    Module.finrank (ZMod 2) (annRows W) = n - Module.finrank (ZMod 2) W := by
  have ha := (rowDual n).ofSubmodule' W.dualAnnihilator
  rw [annRows, ha.finrank_eq]
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  apply Nat.eq_sub_of_add_eq
  simpa only [Point, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Nat.add_comm] using h

private theorem contains_flat_iff {n c : ℕ} {F : Finset (Point n)}
    {W : Submodule (ZMod 2) (Point n)} {v : Point n}
    (hF : ∀ x : Point n, x ∈ F ↔ x - v ∈ W) (y : Fin c → Equation n) :
    F ⊆ equationCell y ↔
      (∀ i, (y i).1 ∈ annRows W) ∧ ∀ i, (y i).2 = 1 - rowDual n (y i).1 v := by
  constructor
  · intro h
    have atv := (mem_cell y v).mp (h ((hF v).mpr (by simp)))
    simp only [evaluate_rowDual] at atv
    refine ⟨?_, fun i => eq_sub_of_add_eq' (atv i)⟩
    intro i
    apply (W.mem_dualAnnihilator _).mpr
    intro w hw
    have hwv := (mem_cell y (w + v)).mp (h ((hF _).mpr (by simpa using hw))) i
    rw [evaluate_rowDual, map_add, add_assoc, atv] at hwv
    exact add_right_cancel (show rowDual n (y i).1 w + 1 = 0 + 1 by simpa using hwv)
  · rintro ⟨hn, hb⟩ x hx
    apply (mem_cell y x).mpr
    intro i
    have hz := (W.mem_dualAnnihilator _).mp (hn i) _ ((hF x).mp hx)
    rw [map_sub, sub_eq_zero] at hz
    change rowDual n (y i).1 x = rowDual n (y i).1 v at hz
    rw [evaluate_rowDual, hb, hz, add_sub_cancel]

private theorem eq_cell_iff_contains {n c d : ℕ} {F : Finset (Point n)} {y : Fin c → Equation n}
    (hF : IsAffineFlat d F) (hd : n - c = d) (hy : IndependentNormals y) :
    equationCell y = F ↔ F ⊆ equationCell y := by
  constructor
  · rintro rfl
    exact Finset.Subset.rfl
  · intro h
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le h
    rw [card_of_isAffineFlat (equationCell_isAffineFlat y hy), card_of_isAffineFlat hF, hd]

private noncomputable def flatFiberEquiv {n c d : ℕ} (F : Finset (Point n))
    (W : Submodule (ZMod 2) (Point n)) (v : Point n)
    (hd : n - c = d) (hW : Module.finrank (ZMod 2) W = d)
    (hF : ∀ x : Point n, x ∈ F ↔ x - v ∈ W) :
    {y : Fin c → Equation n // IndependentNormals y ∧ equationCell y = F} ≃
    {u : Fin c → annRows W // LinearIndependent (ZMod 2) u} := by
  let Fflat : IsAffineFlat d F := ⟨W, v, hW, hF⟩
  have info (y : Fin c → Equation n) (hy : IndependentNormals y) (hc : equationCell y = F) :=
    (contains_flat_iff hF y).mp ((eq_cell_iff_contains Fflat hd hy).mp hc)
  let project (y : {y : Fin c → Equation n // IndependentNormals y ∧ equationCell y = F}) :
      Fin c → annRows W := fun i => ⟨(y.val i).1, (info y.val y.property.1 y.property.2).1 i⟩
  let make (u : Fin c → annRows W) : Fin c → Equation n :=
    fun i => ((u i).val, 1 - rowDual n (u i).val v)
  refine {
    toFun := fun y => ⟨project y, LinearIndependent.of_comp (annRows W).subtype y.property.1⟩
    invFun := fun u => ?_
    left_inv := ?_
    right_inv := ?_ }
  · have hind : IndependentNormals (make u.val) := u.property.map' _ (Submodule.ker_subtype _)
    exact ⟨make u.val, hind, (eq_cell_iff_contains Fflat hd hind).mpr
      ((contains_flat_iff hF _).mpr ⟨fun i => (u.val i).property, fun _ => rfl⟩)⟩
  · intro y
    apply Subtype.ext
    funext i
    exact Prod.ext rfl ((info y.val y.property.1 y.property.2).2 i).symm
  · intro u
    apply Subtype.ext
    funext i
    exact Subtype.ext rfl

/-- Ordered equation systems whose normal rows are linearly independent. -/
noncomputable def independentSystems (n c : ℕ) : Finset (Fin c → Equation n) := by
  classical
  exact Finset.univ.filter IndependentNormals

private def splitIndependent (n c : ℕ) :
    {y : Fin c → Equation n // IndependentNormals y} ≃
      {u : Fin c → Point n // LinearIndependent (ZMod 2) u} × (Fin c → ZMod 2) where
  toFun y := (⟨fun i => (y.val i).1, y.property⟩, fun i => (y.val i).2)
  invFun z := ⟨fun i => (z.1.val i, z.2 i), z.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The full-rank event has probability exactly `beta n c` in the space of all
affine equation tuples, as the offsets are unrestricted. -/
theorem independentSystems_card {n c : ℕ} (hc : c ≤ n) :
    ((independentSystems n c).card : ℚ) = beta n c * (Fintype.card (Fin c → Equation n) : ℚ) := by
  classical
  have hs : (independentSystems n c).card = Nat.card {y : Fin c → Equation n // IndependentNormals y} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  have hdim : Module.finrank (ZMod 2) (Point n) = n := by simp [Point]
  have independent := card_independent_eq_beta_mul (V := Point n) (m := c) (hdim.symm ▸ hc)
  rw [hdim] at independent
  have total : Nat.card (Fin c → Equation n) =
      Nat.card (Fin c → Point n) * Nat.card (Fin c → ZMod 2) := by
    simp [Equation, mul_pow, Point, BinaryPoint]
  rw [hs, Nat.card_congr (splitIndependent n c), Nat.card_prod, Nat.cast_mul, independent,
    ← Nat.card_eq_fintype_card, total, Nat.cast_mul, mul_assoc]

private def listsPerFlat (c : ℕ) := ∏ i : Fin c, (2 ^ c - 2 ^ (i : ℕ) : ℕ)

private theorem card_for_one_flat {n c d : ℕ} (hn : d + c = n) (F : Finset (Point n))
    (hf : IsAffineFlat d F) :
    ((independentSystems n c).filter (fun y => equationCell y = F)).card = listsPerFlat c := by
  classical
  obtain ⟨W, v, hw, hv⟩ := hf
  have hdim : Module.finrank (ZMod 2) (annRows W) = c := by rw [annRows_dim, hw]; omega
  calc
    _ = Nat.card {y : Fin c → Equation n // IndependentNormals y ∧ equationCell y = F} := by
      simp [independentSystems, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
    _ = _ := Nat.card_congr (flatFiberEquiv F W v (by omega) hw hv)
    _ = _ := by rw [card_linearIndependent (hdim.ge), ZMod.card, hdim]; rfl

/-- Every specified family of genuine flats has precisely the same number of
full-rank ordered presentations per member. -/
theorem independentSystems_card_over {n c d : ℕ} (hn : d + c = n)
    (T : Finset (Finset (Point n))) (hT : T ⊆ affineFlats n d) :
    ((independentSystems n c).filter (fun y => equationCell y ∈ T)).card =
      T.card * ∏ i : Fin c, (2 ^ c - 2 ^ (i : ℕ) : ℕ) := by
  classical
  rw [← Finset.sum_card_fiberwise_eq_card_filter]
  apply Finset.sum_const_nat
  intro F hF
  apply card_for_one_flat hn
  have h := hT hF
  simpa [affineFlats] using h

/-- Uniformity in unconditioned coordinates. The mass of the full-rank
systems with cell in `T` is the normalizing product times the uniform flat mass. -/
theorem independent_cell_uniform {n c d : ℕ} (hn : d + c = n)
    (T : Finset (Finset (Point n))) (hT : T ⊆ affineFlats n d) :
    beta n c * ((T.card : ℚ) / ((affineFlats n d).card : ℚ)) =
      (((independentSystems n c).filter (fun y => equationCell y ∈ T)).card : ℚ) /
        (Fintype.card (Fin c → Equation n) : ℚ) := by
  classical
  have hall : (independentSystems n c).filter (fun y => equationCell y ∈ affineFlats n d) =
      independentSystems n c := by
    apply Finset.filter_true_of_mem
    intro y hy
    have hi : IndependentNormals y := by simpa [independentSystems] using hy
    have hf := equationCell_isAffineFlat y hi
    rw [show n - c = d by omega] at hf
    simpa [affineFlats] using hf
  have htotal := independentSystems_card_over hn (affineFlats n d) (by rfl)
  rw [hall] at htotal
  have hnormalize : beta n c * (Fintype.card (Fin c → Equation n) : ℚ) =
      ((affineFlats n d).card : ℚ) * (listsPerFlat c : ℚ) := by
    rw [← independentSystems_card (by omega : c ≤ n)]
    exact_mod_cast htotal
  have hgood : (((independentSystems n c).filter (fun y => equationCell y ∈ T)).card : ℚ) =
      (T.card : ℚ) * (listsPerFlat c : ℚ) := by
    exact_mod_cast independentSystems_card_over hn T hT
  have hfpos : ((affineFlats n d).card : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (affineFlats_nonempty (by omega : d ≤ n))).ne'
  have htpos : (Fintype.card (Fin c → Equation n) : ℚ) ≠ 0 := by positivity
  rw [hgood]
  apply (eq_div_iff htpos).2
  calc
    _ = (T.card : ℚ) * (beta n c * (Fintype.card (Fin c → Equation n) : ℚ)) /
          ((affineFlats n d).card : ℚ) := by ring
    _ = _ := by rw [hnormalize]; field_simp

/-- Discarding dependent affine systems can only lower the probability of an
exact intersection count. This is the geometric inequality in Section 6. -/
theorem scaled_intersectionProbability_le_equationCountProbability
    {n d : ℕ} (hdn : d ≤ n) (s : ℕ) (A : Finset (Point n)) :
    beta n (n - d) * intersectionProbability d s A ≤ equationCountProbability (n - d) s A := by
  classical
  let T := (affineFlats n d).filter fun F => (A ∩ F).card = s
  have he := independent_cell_uniform (c := n - d) (d := d) (by omega : d + (n - d) = n)
    T (Finset.filter_subset _ _)
  unfold intersectionProbability
  dsimp only
  rw [← show T.card = ((affineFlats n d).filter fun F => (A ∩ F).card = s).card from rfl, he]
  unfold equationCountProbability
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (show
    ((independentSystems n (n - d)).filter fun y => equationCell y ∈ T) ⊆
    Finset.univ.filter (fun y : Fin (n - d) → Equation n => (A ∩ equationCell y).card = s) from by
      intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp
        (Finset.mem_filter.mp hy).2).2⟩)

/-- A bound for all, possibly dependent, affine equation tuples yields the
manuscript's geometric upper bound after division by the full-rank probability. -/
theorem intersection_upper_of_equation_count {n d k s : ℕ} (hdn : d ≤ n) (A : Finset (Point n))
    (hcount : equationCountProbability (n - d) s A ≤ beta (n - d + k) (n - d)) :
    intersectionProbability d s A ≤ beta (n - d + k) (n - d) / beta n (n - d) := by
  have hpos : 0 < beta n (n - d) := by
    refine Finset.prod_pos fun i hi => sub_pos.mpr ?_
    exact (div_lt_one₀ (by positivity)).mpr
      (pow_lt_pow_right₀ (by norm_num) ((Finset.mem_range.mp hi).trans_le (Nat.sub_le n d)))
  apply (le_div_iff₀ hpos).2
  rw [mul_comm]
  exact (scaled_intersectionProbability_le_equationCountProbability hdn s A).trans hcount

end AffineEvenCounts
