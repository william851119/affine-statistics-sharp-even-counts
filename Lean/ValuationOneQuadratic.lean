module

public import Polarization
public import ValuationOneEstimates
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith

/-! The unconditional quadratic bounds at the bottom of Theorem 5.1 and
Lemma A.5 of *Sharp affine-subspace statistics at every even count*. -/

@[expose] public section
namespace AffineEvenCounts.ValuationOne

variable {V : Type*} [AddCommGroup V] [Fintype V]

private theorem quadratic_card {P : V → AddCircle (1 : ℝ)}
    (hdeg : HasDegreeLE 2 P) :
    4 * (Finset.univ.filter (fun a => diff a P 0 = half)).card ≤ 3 * Fintype.card V := by
  classical
  have h := firstDifference_misses hdeg half_ne_zero
  have htot := Finset.card_filter_add_card_filter_not (fun a : V => diff a P 0 = half)
    (s := Finset.univ)
  simp only [Finset.card_univ] at htot
  have hm : Fintype.card V ≤ 4 *
      (Finset.univ.filter (fun a : V => ¬ diff a P 0 = half)).card := by
    convert h using 4
  omega

/-- The global `A₁ ≤ 3/4` case of Theorem 5.1 in degree two. -/
theorem quadratic_upper {P : V → AddCircle (1 : ℝ)} (hdeg : HasDegreeLE 2 P) :
    halfProbability 1 P ≤ 3/4 := by
  exact (halfProbability_one_le hdeg).trans (by norm_num)

omit [Fintype V] in
private theorem degree_comp_hom {W G : Type*} [AddCommGroup W] [AddCommGroup G]
    (φ : W →+ V) {P : V → G} {r : ℕ} (h : HasDegreeLE r P) :
    HasDegreeLE r (fun x => P (φ x)) := by
  induction r generalizing P with
  | zero =>
    intro x
    simpa using h (φ x)
  | succ r ih =>
    intro a
    have eqf : diff a (fun x => P (φ x)) = fun x => diff (φ a) P (φ x) := by
      funext x; simp [diff]
    rw [eqf]
    exact ih (h (φ a))

omit [Fintype V] in
private def homOfDegreeOne {G : Type*} [AddCommGroup G] (Q : V → G)
    (h : HasDegreeLE 1 Q) (h0 : Q 0 = 0) : V →+ G where
  toFun := Q
  map_zero' := h0
  map_add' a b := by
    have hab := h b a
    change Q (a+b) - Q a = Q (0+b) - Q 0 at hab
    simpa [h0, add_comm] using sub_eq_iff_eq_add.mp hab

/-- A normalized genuinely nonclassical quadratic has `A₁ ≤ 3/8`. Its half-value
points belong to the proper kernel of its doubled linear phase. Restriction
to that kernel preserves the degree bound and gives the `3/4` conditional bound. -/
theorem nonclassical_quadratic_upper {P : V → AddCircle (1 : ℝ)}
    (hbin : ∀ a : V, a+a=0) (hdeg : HasDegreeLE 2 P) (hz : P 0 = 0)
    (hnon : ¬ HasDegreeLE 0 (fun x => P x + P x)) :
    halfProbability 1 P ≤ 3/8 := by
  classical
  let L := homOfDegreeOne (fun x => P x + P x) (hdeg.double hbin) (by simp [hz])
  let K := L.ker
  have hnK : K ≠ ⊤ := by
    intro heq
    apply hnon
    intro x
    have hx : x ∈ K := by rw [heq]; trivial
    change L x = 0 at hx
    simpa [L, homOfDegreeOne, hz] using hx
  let _ := Fintype.ofFinite K
  let good := Finset.univ.filter (fun a : V => diff a P 0 = half)
  let inKernel := Finset.univ.filter (fun a : K => diff a (fun x : K => P x) 0 = half)
  have hmap : inKernel.map (Function.Embedding.subtype (fun x => x ∈ K)) = good := by
    ext x
    change (_ ∈ Finset.map _ _) ↔ _ ∈ Finset.filter _ _
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [inKernel, diff, hz] using hy
    · intro hx
      have hv : P x = half := by simpa [diff, hz] using hx
      have hxK : x ∈ K := by
        change P x + P x = 0
        rw [hv, half_add_half]
      exact ⟨⟨x, hxK⟩, by simpa [inKernel, diff, hz] using hv, rfl⟩
  have hc : 4 * good.card ≤ 3 * Fintype.card K := by
    have h := quadratic_card (degree_comp_hom K.subtype hdeg)
    rwa [← hmap, Finset.card_map]
  have hk : 2 * Fintype.card K ≤ Fintype.card V := by
    have hindex := K.one_lt_index_of_ne_top hnK
    calc
      _ ≤ K.index * Fintype.card K := Nat.mul_le_mul_right _ hindex
      _ = _ := by simpa only [Nat.card_eq_fintype_card] using K.index_mul_card
  rw [halfProbability_one]
  unfold uniformFraction
  rw [Finset.filter_congr_decidable Finset.univ (fun a : V => diff a P 0 = half) _]
  change (good.card : ℚ) / (Fintype.card V : ℚ) ≤ 3/8
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  have hnat : 8 * good.card ≤ 3 * Fintype.card V := by omega
  have hrat : 8 * (good.card : ℚ) ≤ 3 * Fintype.card V := by exact_mod_cast hnat
  linarith

end AffineEvenCounts.ValuationOne
