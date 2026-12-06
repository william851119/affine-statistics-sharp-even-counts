module

public import AlternatingForms
public import SmallSupportCubes
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.Tactic.Linarith

/-! A quadratic certificate for failure of simplicity of a binary alternating
form, and the resulting density bound on a linear family of forms. -/

@[expose] public section
open scoped BigOperators Classical
namespace AffineEvenCounts.AlternatingForms
local notation "𝔽" => ZMod 2
variable {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]

def slice {r : ℕ} (F : Form V (r+1)) (w : Fin r → V) : V →ₗ[𝔽] 𝔽 where
  toFun v := F.curryLeft v w
  map_add' a b := by simp
  map_smul' k x := by simp

def plucker {r : ℕ} (F : Form V (r+1)) (w : Fin r → V) : Form V (r+2) :=
  AlternatingMap.alternatizeUncurryFin ((slice F w).smulRight F)

theorem plucker_apply {r : ℕ} (F : Form V (r+1)) (w : Fin r → V) (v : Fin (r+2) → V) :
    plucker F w v = ∑ i, F.curryLeft (v i) w * F (i.removeNth v) := by
  simp [plucker, AlternatingMap.alternatizeUncurryFin_apply, LinearMap.smulRight_apply,
    slice, show (-1:𝔽)=1 by decide, smul_eq_mul]

private theorem plucker_cons {r : ℕ} (F : Form V (r+1)) (w : Fin r → V)
    (v : V) (x : Fin (r+1) → V) :
    plucker F w (Fin.cons v x) = F.curryLeft v w * F x +
      ∑ i, F.curryLeft (x i) w * F.curryLeft v (i.removeNth x) := by
  rw [plucker_apply, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.removeNth_zero, Fin.tail_cons, Fin.cons_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change _ * F (Fin.cons v x ∘ i.succ.succAbove) = _
  rw [Fin.cons_comp_succ_succAbove]; rfl

theorem radical_le_plucker {r : ℕ} (F : Form V (r+1)) (w : Fin r → V) :
    radical F ≤ radical (plucker F w) := by
  intro a ha
  apply AlternatingMap.ext
  intro x
  change plucker F w (Fin.cons a x) = 0
  simp [plucker_cons, mem_radical.mp ha]

theorem plucker_simple {r : ℕ} [FiniteDimensional 𝔽 V] {F : Form V (r+1)} (h : IsSimple F)
    (w : Fin r → V) : plucker F w = 0 := by
  by_contra hn
  have hle := (order_le_codim_radical (plucker F w) hn).trans
    (codim_antitone (radical_le_plucker F w))
  rw [h.2] at hle
  omega

/-- A nonzero binary form whose Plücker quadratics all vanish has minimal radical codimension. -/
theorem simple_of_plucker_zero {r : ℕ} [FiniteDimensional 𝔽 V] {F : Form V (r+1)}
    (hn : F ≠ 0) (hz : ∀ w, plucker F w = 0) : IsSimple F := by
  obtain ⟨x, hx⟩ : ∃ x, F x ≠ 0 := by
    by_contra! h
    exact hn (AlternatingMap.ext fun x => h x)
  let L : V →ₗ[𝔽] Point (r+1) := LinearMap.pi fun i : Fin (r+1) => slice F (i.removeNth x)
  have hk : L.ker ≤ radical F := by
    intro a ha
    apply AlternatingMap.ext
    intro w
    have hw := AlternatingMap.congr_fun (hz w) (Fin.cons a x)
    rw [plucker_cons] at hw
    have hall (i : Fin (r+1)) : F.curryLeft a (i.removeNth x) = 0 := congrFun ha i
    simp only [hall, mul_zero, Finset.sum_const_zero, add_zero, zero_apply] at hw
    exact (mul_eq_zero.mp hw).resolve_right hx
  have hr : codim L.ker ≤ r+1 := by
    unfold codim
    rw [L.quotKerEquivRange.finrank_eq]
    simpa [Point] using (Submodule.finrank_le (LinearMap.range L))
  exact ⟨hn, le_antisymm ((codim_antitone hk).trans hr) (order_le_codim_radical F hn)⟩

private def entry {r : ℕ} (A : W →ₗ[𝔽] Form V r) (v : Fin r → V) : W →ₗ[𝔽] 𝔽 where
  toFun x := A x v
  map_add' x y := by simp
  map_smul' k x := by simp

theorem product_degree (f g : W →ₗ[𝔽] 𝔽) :
    HasDegreeLE 2 (fun x => f x*g x) := by
  have hf : HasDegreeLE 1 (fun x => f x) := by
    intro a x
    simp [diff]
  have hh := SmallSupport.degree_map (SmallSupport.degree_smul_id hf) g.toAddMonoidHom
  change HasDegreeLE 2 (fun x => g (f x • x)) at hh
  simpa only [map_smul, smul_eq_mul] using hh

/-- Restricting a Plücker coordinate to an arbitrary linear family gives
a binary polynomial of additive degree at most two. -/
theorem plucker_degree {r : ℕ} (A : W →ₗ[𝔽] Form V (r+1)) (w : Fin r → V) (v : Fin (r+2) → V) :
    HasDegreeLE 2 (fun x => plucker (A x) w v) := by
  simp_rw [plucker_apply]
  have h (s : Finset (Fin (r+2))) : HasDegreeLE 2 (fun x => ∑ i ∈ s,
      (A x).curryLeft (v i) w * A x (i.removeNth v)) := by
    induction s using Finset.induction_on with
    | empty => simpa using SmallSupport.degree_const (V := W) 2 (0:𝔽)
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact SmallSupport.degree_add (product_degree (entry A (Fin.cons (v i) w)) (entry A (i.removeNth v))) ih
  exact h _

/-- Once a linear family contains a nonzero nonsimple form, at least one
quarter of its members are nonzero and nonsimple. -/
theorem family_simple_three_quarters {r : ℕ} [FiniteDimensional 𝔽 V] [Fintype W]
    (A : W →ₗ[𝔽] Form V (r+1)) {b : W} (hn : A b ≠ 0) (hns : ¬ IsSimple (A b)) :
    4 * Nat.card {x : W // A x=0 ∨ IsSimple (A x)} ≤ 3 * Fintype.card W := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, plucker (A b) w ≠ 0 := by
    by_contra! h
    exact hns (simple_of_plucker_zero hn h)
  obtain ⟨v, hv⟩ : ∃ v, plucker (A b) w v ≠ 0 := by
    by_contra! h
    exact hw (AlternatingMap.ext (fun z => h z))
  let Q := fun x => plucker (A x) w v
  have hm := minimumSupport (plucker_degree A w v) (show ∃ x, Q x ≠ 0 from ⟨b,hv⟩)
  change Fintype.card W ≤ 4 * (supportPoints Q).card at hm
  let S := Finset.univ.filter (fun x : W => Q x=0)
  have he (x : W) (hx : A x=0 ∨ IsSimple (A x)) : x ∈ S := by
    rcases hx with hz | hs
    · simp [S, Q, hz, plucker_apply]
    · simp [S, Q, plucker_simple hs w]
  let i (x : {x : W // A x=0 ∨ IsSimple (A x)}) : S := ⟨x.val, he x.val x.property⟩
  have hcard := Nat.card_le_card_of_injective i
    (fun _ _ h => Subtype.ext (congrArg (fun v : S => v.val) h))
  rw [Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe] at hcard
  have hsum : S.card + (supportPoints Q).card = Fintype.card W := by
    convert! Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W)) (fun x => Q x=0) using 1
    simp [S, supportPoints]
  omega

end AffineEvenCounts.AlternatingForms
