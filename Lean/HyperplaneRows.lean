module

public import SmallSupportCubes
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-! Row conditioning in a binary cube. A change of basis on the cube labels
preserves its Boolean difference and permutes the nonzero hyperplane rows. -/

@[expose] public section
namespace AffineEvenCounts.HyperplaneRows
open SmallSupport (vertexMap cube_sum)

local notation "𝔽" => ZMod 2
variable {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]

private theorem field_cases (x : 𝔽) : x=0 ∨ x=1 := (show ∀ t : 𝔽, t=0 ∨ t=1 by decide) x
private theorem binary (x : V) : x+x=0 := by
  rw [← two_smul 𝔽 x, show (2:𝔽)=0 by decide, zero_smul]

/-- Any two nonzero binary functionals are identified by an involution. -/
theorem exists_row_equiv {l m : W →ₗ[𝔽] 𝔽} (hl : l ≠ 0) (hm : m ≠ 0) :
    ∃ e : W ≃ₗ[𝔽] W, l.comp e.toLinearMap = m := by
  have reaches {f : W →ₗ[𝔽] 𝔽} (hn : f ≠ 0) : ∃ x, f x = 1 := by
    by_contra! h
    exact hn (LinearMap.ext fun x => (field_cases (f x)).resolve_right (h x))
  obtain ⟨x,hx⟩ := reaches hl
  obtain ⟨y,hy⟩ := reaches hm
  have both : ∃ w, l w=1 ∧ m w=1 := by
    rcases field_cases (m x) with hm0 | hm1
    · rcases field_cases (l y) with hl0 | hl1
      · exact ⟨x+y, by simp [hx, hl0], by simp [hm0, hy]⟩
      · exact ⟨y, hl1, hy⟩
    · exact ⟨x, hx, hm1⟩
  obtain ⟨w,lw,mw⟩ := both
  let N : W →ₗ[𝔽] W := LinearMap.id + (l+m).smulRight w
  have hN (z : W) : N z = z + (l z + m z) • w := rfl
  have lv (z : W) : l (N z) = m z := by
    simp only [hN, map_add, map_smul, lw, smul_eq_mul, mul_one]
    rw [← add_assoc, binary, zero_add]
  have mv (z : W) : m (N z) = l z := by
    simp only [hN, map_add, map_smul, mw, smul_eq_mul, mul_one]
    rw [add_left_comm, binary, add_zero]
  have inv (z : W) : N (N z) = z := by
    rw [hN (N z), lv, mv, hN, add_comm (m z) (l z), add_assoc, binary, add_zero]
  let e : W ≃ₗ[𝔽] W := { N with invFun := N, left_inv := inv, right_inv := inv }
  exact ⟨e, LinearMap.ext lv⟩

variable {c : ℕ}

theorem vertex_basis (a : Fin c → V) (i : Fin c) :
    vertexMap a ((Pi.basisFun 𝔽 (Fin c)) i) = a i := by
  simp [vertexMap, Pi.basisFun_apply, Fintype.linearCombination_apply_single]

noncomputable def transform (e : Point c ≃ₗ[𝔽] Point c) (a : Fin c → V) (i : Fin c) : V :=
  vertexMap a (e ((Pi.basisFun 𝔽 (Fin c)) i))

theorem vertex_transform (e : Point c ≃ₗ[𝔽] Point c) (a : Fin c → V) :
    vertexMap (transform e a) = (vertexMap a).comp e.toLinearMap := by
  apply (Pi.basisFun 𝔽 (Fin c)).ext
  intro i
  rw [vertex_basis]
  rfl

noncomputable def tupleEquiv (e : Point c ≃ₗ[𝔽] Point c) : (Fin c → V) ≃ (Fin c → V) where
  toFun := transform e
  invFun := transform e.symm
  left_inv a := by
    funext i; change vertexMap (transform e a) _ = _
    rw [vertex_transform]; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, vertex_basis]
  right_inv a := by
    funext i; change vertexMap (transform e.symm a) _ = _
    rw [vertex_transform]; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, vertex_basis]

theorem cube_transform (e : Point c ≃ₗ[𝔽] Point c) (a : Fin c → V) (P : V → 𝔽) :
    cubeDiff (List.ofFn (transform e a)) P 0 = cubeDiff (List.ofFn a) P 0 := by
  simp only [cube_sum, zero_add, vertex_transform, LinearMap.comp_apply,
    LinearEquiv.coe_coe]
  exact e.toEquiv.sum_comp (fun z => P (vertexMap a z))

def tag (L : V →ₗ[𝔽] 𝔽) (a : Fin c → V) : Point c := fun i => L (a i)

theorem vertex_tag (L : V →ₗ[𝔽] 𝔽) (a : Fin c → V) :
    vertexMap (tag L a) = L.comp (vertexMap a) := by
  apply (Pi.basisFun 𝔽 (Fin c)).ext
  intro i
  simp only [LinearMap.comp_apply, vertex_basis, tag]

theorem vertex_injective : Function.Injective (vertexMap (V := V) (r := c)) := by
  intro a b h
  funext i
  simpa only [vertex_basis] using LinearMap.congr_fun h ((Pi.basisFun 𝔽 (Fin c)) i)

theorem nonzero_vertex {b : Point c} (hb : b ≠ 0) : vertexMap b ≠ 0 := by
  intro h
  apply hb
  funext i
  simpa only [vertex_basis, LinearMap.zero_apply, Pi.zero_apply] using
    LinearMap.congr_fun h ((Pi.basisFun 𝔽 (Fin c)) i)

/-- Every nonzero row contributes equally many successful Boolean cubes. -/
theorem row_count_eq [Fintype V] (L : V →ₗ[𝔽] 𝔽) (P : V → 𝔽)
    {b b' : Point c} (hb : b ≠ 0) (hb' : b' ≠ 0) :
    Nat.card {a : Fin c → V // tag L a = b ∧ cubeDiff (List.ofFn a) P 0 = 1} =
    Nat.card {a : Fin c → V // tag L a = b' ∧ cubeDiff (List.ofFn a) P 0 = 1} := by
  obtain ⟨e,he⟩ := exists_row_equiv (nonzero_vertex hb) (nonzero_vertex hb')
  apply Nat.card_congr
  apply (tupleEquiv (V := V) e).subtypeEquiv
  intro a
  change _ ↔ tag L (transform e a) = b' ∧ cubeDiff (List.ofFn (transform e a)) P 0 = 1
  rw [cube_transform]
  apply and_congr_left
  intro _
  have htag : vertexMap (tag L (transform e a)) =
      (vertexMap (tag L a)).comp e.toLinearMap := by
    rw [vertex_tag, vertex_transform, vertex_tag]
    rfl
  constructor
  · intro h
    rw [h] at htag
    exact vertex_injective (htag.trans he)
  · intro h
    apply vertex_injective
    apply LinearMap.ext
    intro z
    have hh : (vertexMap (tag L a)).comp e.toLinearMap = (vertexMap b).comp e.toLinearMap :=
      htag.symm.trans ((congrArg vertexMap h).trans he.symm)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using
      LinearMap.congr_fun hh (e.symm z)

def successes (P : V → 𝔽) (a : Fin c → V) : Prop := cubeDiff (List.ofFn a) P 0 = 1

noncomputable def rowCount (L : V →ₗ[𝔽] 𝔽) (P : V → 𝔽) (b : Point c) : ℕ :=
  Nat.card {a : Fin c → V // tag L a = b ∧ successes P a}

theorem split_rows [Fintype V] (L : V →ₗ[𝔽] 𝔽) (P : V → 𝔽)
    (b : Point c) (hb : b ≠ 0) :
    Nat.card {a : Fin c → V // successes P a} =
      rowCount L P (0 : Point c) + (2^c-1)*rowCount L P b := by
  classical
  let e : {a : Fin c → V // successes P a} ≃
      (Σ t : Point c, {a : Fin c → V // tag L a=t ∧ successes P a}) :=
    { toFun := fun a => ⟨tag L a.val, a.val, rfl, a.property⟩
      invFun := fun t => ⟨t.2.val, t.2.property.2⟩
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨t, a, rfl, ha⟩; rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  change (∑ t : Point c, rowCount L P t) = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Point c))]
  congr 1
  calc
    _ = ∑ _t ∈ (Finset.univ : Finset (Point c)).erase 0, rowCount L P b := by
      apply Finset.sum_congr rfl
      intro t ht
      exact row_count_eq L P (Finset.mem_erase.mp ht).1 hb
    _ = _ := by simp [Finset.card_erase_of_mem, Point, Fintype.card_pi, ZMod.card]

theorem cube_comp (φ : W →ₗ[𝔽] V) (P : V → 𝔽) (a : Fin c → W) :
    cubeDiff (List.ofFn (fun i => φ (a i))) P 0 =
      cubeDiff (List.ofFn a) (fun x => P (φ x)) 0 := by
  have h : vertexMap (fun i => φ (a i)) = φ.comp (vertexMap a) := by
    apply (Pi.basisFun 𝔽 (Fin c)).ext
    intro i
    simp only [LinearMap.comp_apply, vertex_basis]
  simp only [cube_sum, zero_add, h, LinearMap.comp_apply]

theorem zero_row (L : V →ₗ[𝔽] 𝔽) (P : V → 𝔽) :
    rowCount L P (0 : Point c) = Nat.card {w : Fin c → L.ker // successes (fun x => P x.val) w} := by
  let restrictRow (a : Fin c → V) (h : tag L a = 0) (i : Fin c) : L.ker := ⟨a i, congrFun h i⟩
  apply Nat.card_congr
  exact
    { toFun := fun a => ⟨restrictRow a.val a.property.1, by
        exact (cube_comp L.ker.subtype P (restrictRow a.val a.property.1)).symm.trans
          a.property.2⟩
      invFun := fun w => ⟨fun i => (w.val i).val, funext fun i => (w.val i).property, by
        exact (cube_comp L.ker.subtype P w.val).trans w.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

noncomputable def booleanProbability [Fintype V] (c : ℕ) (P : V → 𝔽) : ℚ :=
  uniformFraction (fun a : Fin c → V => successes P a)

private theorem as_card {α : Type*} [Fintype α] (p : α → Prop) :
    uniformFraction p = (Nat.card {a // p a} : ℚ) / Fintype.card α := by
  classical
  unfold uniformFraction
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

open scoped Classical in
/-- The counting identity (2.7) before division by the number of nonzero
rows. The zero row contributes the Boolean event inside the hyperplane. -/
theorem clipped_joint_identity [Fintype V] (L : V →ₗ[𝔽] 𝔽) {u : V} (hu : L u=1)
    (P : V → 𝔽) (b : Point c) (hb : b≠0) :
    ((2:ℚ)^c-1)*uniformFraction (fun a : Fin c → V => tag L a = b ∧ successes P a) =
      booleanProbability c P - booleanProbability c (fun x : L.ker => P x.val)/(2:ℚ)^c := by
  classical
  let e : V ≃ 𝔽 × L.ker :=
    { toFun := fun x => (L x, ⟨x - (L x) • u, by simp [LinearMap.mem_ker, hu]⟩)
      invFun := fun p => (p.2 : V) + p.1 • u
      left_inv := fun x => by simp
      right_inv := by
        rintro ⟨v,w⟩
        have hw : L w.val=0 := w.property
        apply Prod.ext
        · simp [hw, hu]
        · apply Subtype.ext; simp [hw, hu] }
  have hc : Fintype.card V = 2*Fintype.card L.ker := by
    simpa [ZMod.card, Fintype.card_prod] using Fintype.card_congr e
  have hpow : (1:ℕ) ≤ 2^c := Nat.one_le_pow _ _ (by decide)
  have h := split_rows L P b hb
  rw [zero_row] at h
  have he : (Nat.card {a : Fin c → V // successes P a} : ℚ) =
      (Nat.card {a : Fin c → L.ker // successes (fun x => P x.val) a} : ℚ) +
      ((2:ℚ)^c-1)*(rowCount L P b:ℚ) := by
    exact_mod_cast h
  simp only [as_card, booleanProbability, Fintype.card_fun, Fintype.card_fin]
  change _ * ((rowCount L P b : ℚ)/_) = _
  rw [he, hc]
  push_cast
  rw [mul_pow]
  have hK : (Fintype.card L.ker : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp
  ring

end AffineEvenCounts.HyperplaneRows
