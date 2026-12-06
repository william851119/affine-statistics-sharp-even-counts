module

public import ClassicalIndicator

/-! Identifying a two-torsion circle phase with a binary polynomial. -/

@[expose] public section
namespace AffineEvenCounts.ClassicalPhases

variable {V : Type*} [AddCommGroup V]

noncomputable def binaryPhase (P : V → TopForm.Circle) : V → Bit := fun x => TopForm.bit (P x)

omit [AddCommGroup V] in
theorem embed_binaryPhase {P : V → TopForm.Circle} (h₂ : ∀ x, P x+P x=0) (x : V) :
    embed (binaryPhase P x) = P x :=
  congrArg Subtype.val (TopForm.torsionEquiv.symm_apply_apply ⟨P x, h₂ x⟩)

theorem embed_injective : Function.Injective embed :=
  TopForm.twoTorsion.subtype_injective.comp TopForm.torsionEquiv.symm.injective

theorem embed_one : embed 1 = half := by
  have h := embed_binaryPhase (V := Bit) (P := fun _ => half) (fun _ => half_add_half) 0
  simpa [binaryPhase] using h

theorem embed_binary_cube {P : V → TopForm.Circle} (h₂ : ∀ x, P x+P x=0) (ds : List V) (x : V) :
    embed (cubeDiff ds (binaryPhase P) x) = cubeDiff ds P x := by
  have he := congrFun (cubeDiff_map embed ds (binaryPhase P)) x
  rw [show (fun y => embed (binaryPhase P y)) = P from funext (embed_binaryPhase h₂)] at he
  exact he.symm

theorem binaryPhase_degree {r : ℕ} {P : V → TopForm.Circle} (hp : HasDegreeLE r P)
    (h₂ : ∀ x, P x+P x=0) : HasDegreeLE r (binaryPhase P) := by
  apply hasDegreeLE_iff_cubeDiff.mpr
  intro ds hlen x
  apply embed_injective
  rw [embed_binary_cube h₂, embed.map_zero, hasDegreeLE_iff_cubeDiff.mp hp ds hlen x]

theorem circle_cube_eq_half_iff {P : V → TopForm.Circle} (h₂ : ∀ x, P x+P x=0) (ds : List V) (x : V) :
    cubeDiff ds P x = half ↔ cubeDiff ds (binaryPhase P) x = 1 := by
  rw [← embed_binary_cube h₂, ← embed_one, embed_injective.eq_iff]

theorem halfProbability_eq_hitFraction [Fintype V] {P : V → TopForm.Circle}
    (h₂ : ∀ x, P x+P x=0) (c : ℕ) : halfProbability c P = hitFraction c (binaryPhase P) := by
  unfold halfProbability hitFraction
  simp only [circle_cube_eq_half_iff h₂]

end AffineEvenCounts.ClassicalPhases
