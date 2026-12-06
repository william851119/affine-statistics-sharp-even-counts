module

public import ClassicalIndicator
public import ContractionDensity
import Mathlib.Tactic.Positivity

/-! Density of exceptional derivatives of a nonexceptional binary phase. -/

@[expose] public section
namespace AffineEvenCounts.ClassicalPhases
open scoped Classical
open AlternatingForms
variable {V : Type*} [AddCommGroup V] [Module Bit V] [Fintype V]

omit [Module Bit V] in
private theorem fraction_le_of_count (p : V → Prop) {k : ℕ}
    (h : Nat.card {x // p x} * 2^k ≤ Nat.card V) :
    uniformFraction p ≤ 1/(2:ℚ)^k := by
  rw [uniform_eq_card]
  apply (div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by positivity)).mpr
  rw [one_mul, ← Nat.card_eq_fintype_card]
  exact_mod_cast h

omit [Module Bit V] in
private theorem count_le_of_map {T : Type*} [Finite T] {p : V → Prop} {k l : ℕ}
    (i : {x // p x} → T) (hi : Function.Injective i) (hkl : k ≤ l)
    (h : Nat.card T * 2^l ≤ Nat.card V) : uniformFraction p ≤ 1/(2:ℚ)^k :=
  fraction_le_of_count p
    ((Nat.mul_le_mul (Nat.card_le_card_of_injective i hi) (Nat.pow_le_pow_right (by decide) hkl)).trans h)

/-- Directions along which a polynomial of degree at least `c+3` drops to
degree at most `c+1` belong to the radical of its highest nonzero differential. -/
theorem few_low_derivatives {n c : ℕ} {g : V → Bit} (hg : HasDegreeLE n g)
    (hn : ¬HasDegreeLE (c+2) g) (p : V → Prop)
    (h : ∀ a, p a → HasDegreeLE (c+1) (diff a g)) :
    uniformFraction p ≤ 1/(2:ℚ)^(c+3) := by
  classical
  have hex : ∃ s, HasDegreeLE s g := ⟨n,hg⟩
  let s := Nat.find hex
  have hs : HasDegreeLE s g := Nat.find_spec hex
  have hlt : c+2 < s := lt_of_not_ge (fun hle => hn (bit_degree_mono hle hs))
  let t := s-3
  have hst : s = t+3 := by dsimp [t]; omega
  have ht : HasDegreeLE (t+3) g := hst ▸ hs
  have htop : bitForm ht ≠ 0 := by
    intro hz
    have hsm := (bitForm_zero_iff ht).mp hz
    exact Nat.find_min hex (show t+2 < s by omega) hsm
  let R := radical (bitForm ht)
  have hr (a : V) (ha : p a) : a ∈ R := by
    apply mem_radical.mpr
    rw [bitForm_curry, bitForm_zero_iff]
    exact bit_degree_mono (by omega) (h a ha)
  let i (a : {x // p x}) : R := ⟨a.val, hr _ a.property⟩
  exact count_le_of_map i (fun _ _ he => Subtype.ext (congrArg (fun z : R => z.val) he)) (by omega : c+3 ≤ t+3)
    (radical_card_mul_pow_le (bitForm ht) htop)

/-- A nonexceptional classical phase has at most `2^(-c)` exceptional
derivatives at order `c-1` for the smaller degree parameter. -/
theorem few_exceptional_derivatives {m c : ℕ} {f : V → Bit}
    (hmc : c+2 ≤ m) (hf : HasDegreeLE (m+3) f)
    (hn : ¬ Exceptional (m+3) (c+3) f) :
    uniformFraction (fun a => Exceptional (m+2) (c+2) (diff a f)) ≤ 1/(2:ℚ)^(c+3) := by
  classical
  let F := bitForm hf
  let p := fun a => Exceptional (m+2) (c+2) (diff a f)
  change uniformFraction p ≤ _
  have hJ {a : V} {J : V →ₗ[Bit] Point (m+2)}
      (hd : HasDegreeLE (c+1) (fun x => diff a f x - kernelIndicator J x)) :
      F.curryLeft a = bitForm (kernel_degree J) := by
    rw [show F.curryLeft a = _ from bitForm_curry hf a]
    exact (bitForm_eq_iff (hf a) (kernel_degree J)).mpr (bit_degree_mono (by omega) hd)
  have hb (a : V) (ha : p a) : IsSimple (F.curryLeft a) := by
    obtain ⟨J,hjs,hjd⟩ := ha
    rw [hJ hjd]
    exact (kernel_form_properties J hjs).1
  by_cases hs : IsSimple F
  · obtain ⟨L,hL,hK⟩ := quotient_with_kernel (radical F) hs.2
    have hKL := kernel_form_properties L hL
    have hforms := eq_of_simple_radical_eq F (bitForm (kernel_degree L)) hs hKL.1
      (hKL.2.trans hK).symm
    let g := fun x => f x - kernelIndicator L x
    have hg : HasDegreeLE (m+2) g := (bitForm_eq_iff hf (kernel_degree L)).mp hforms
    have hng : ¬HasDegreeLE (c+2) g := fun h => hn ⟨L,hL,h⟩
    apply few_low_derivatives hg hng
    intro a ha
    obtain ⟨J,hjs,hjd⟩ := ha
    have hFJ := hJ hjd
    have hJF := kernel_form_properties J hjs
    have hne : F.curryLeft a ≠ 0 := hFJ ▸ hJF.1.1
    have haK : a ∉ L.ker := hK ▸ hne
    have hker : J.ker = L.ker ⊔ Submodule.span Bit {a} := by
      rw [← hJF.2, ← hFJ, radical_contract_of_simple F hs hne, hK]
    have hd := kernel_diff_of_sup L J haK hker
    have he : diff a g = fun x => diff a f x - kernelIndicator J x := by
      rw [← hd]
      funext x
      simp only [g, diff]
      abel
    rw [he]
    exact hjd
  · by_cases hz : F = 0
    · have hfalse (a : V) (ha : p a) : False := by
        have hne := (hb a ha).1
        rw [hz, AlternatingMap.curryLeft_zero, LinearMap.zero_apply] at hne
        exact hne rfl
      have hp : p = (fun _ => False) := funext (fun a => propext ⟨hfalse a,False.elim⟩)
      rw [hp]
      simp [uniformFraction]
    · let i (a : {x // p x}) : {a // Eligible F a} := ⟨a.val, Or.inr (hb _ a.property)⟩
      exact count_le_of_map i (fun _ _ he => Subtype.ext (congrArg (fun z : {a // Eligible F a} => z.val) he))
        (by omega : c+3 ≤ m+1) (few_simple_contractions F hz hs)

end AffineEvenCounts.ClassicalPhases
