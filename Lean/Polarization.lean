module

public import MinimumSupport
public import Complementarity
public import Derivatives
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-! Rooted cube differences and the uniform half-value probability of an
additive polynomial. Directions are sampled independently with replacement. -/

@[expose] public section

namespace AffineEvenCounts

variable {V T : Type*} [AddCommGroup V] [AddCommGroup T]

def cubeDiff : List V → (V → T) → V → T
  | [], P => P
  | a :: rest, P => cubeDiff rest (diff a P)

theorem diff_comm (a b : V) (P : V → T) : diff a (diff b P) = diff b (diff a P) := by
  funext x
  simp only [diff, add_right_comm x a b]
  abel

theorem cubeDiff_diff (dirs : List V) (a : V) (P : V → T) :
    cubeDiff dirs (diff a P) = diff a (cubeDiff dirs P) := by
  induction dirs generalizing P with
  | nil => rfl
  | cons b ds ih =>
    change cubeDiff ds (diff b (diff a P)) = diff a (cubeDiff ds (diff b P))
    rw [diff_comm b a, ih]

theorem cubeDiff_sub_const (a : V) (rest : List V) (P : V → T) (b : T) :
    cubeDiff (a :: rest) (fun x => P x - b) = cubeDiff (a :: rest) P := by
  have h : diff a (fun x => P x - b) = diff a P := by
    funext x
    simp only [diff]
    abel
  simp only [cubeDiff, h]

theorem cubeDiff_integer (dirs : List V) (P : V → ℤ) (x : V) :
    cubeDiff dirs P x = iteratedDifference dirs P x := by
  induction dirs generalizing x P with
  | nil => rfl
  | cons a rest ih =>
    change cubeDiff rest (diff a P) x = _
    rw [cubeDiff_diff]
    simp only [diff, ih, iteratedDifference]

/-- Difference-degree expressed by vanishing on every cube of order `r+1`. -/
theorem hasDegreeLE_iff_cubeDiff {r : ℕ} {P : V → T} :
    HasDegreeLE r P ↔ ∀ ds : List V, ds.length = r+1 → ∀ x, cubeDiff ds P x = 0 := by
  induction r generalizing P with
  | zero =>
    constructor
    · intro h ds hlen x
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
      change P (x + a) - P x = 0
      exact sub_eq_zero.mpr ((h _).trans (h x).symm)
    · intro h x
      have hz := h [x] rfl 0
      apply sub_eq_zero.mp
      simpa only [cubeDiff, diff, zero_add] using hz
  | succ r ih =>
    constructor
    · intro h ds hlen x
      cases ds with
      | nil => simp at hlen
      | cons a rest =>
        exact (ih.mp (h a)) rest (by simpa using hlen) x
    · intro h a
      apply ih.mpr
      intro ds hlen x
      exact h (a :: ds) (by simp [hlen]) x

theorem cubeDiff_map {U : Type*} [AddCommGroup U] (f : T →+ U) (dirs : List V)
    (P : V → T) : cubeDiff dirs (fun x => f (P x)) = fun x => f (cubeDiff dirs P x) := by
  induction dirs generalizing P with
  | nil => rfl
  | cons a ds ih =>
    have h : diff a (fun x => f (P x)) = fun x => f (diff a P x) := by
      funext x
      simp [diff]
    simp only [cubeDiff, h, ih]

/-- The class of one half in the additive circle. -/
noncomputable def half : AddCircle (1 : ℝ) := ((1/2 : ℝ) : AddCircle (1 : ℝ))

theorem half_ne_zero : half ≠ 0 := by
  intro h
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
  have hreal : (2 : ℝ) * z = 1 := by
    simp only [zsmul_eq_mul, mul_one] at hz
    linarith
  have hint : (2 : ℤ) * z = 1 := by exact_mod_cast hreal
  omega

theorem half_add_half : half + half = 0 := by
  unfold half
  rw [← AddCircle.coe_add, show (1/2 : ℝ) + 1/2 = 1 by norm_num]
  exact AddCircle.coe_period 1

noncomputable def uniformFraction {α : Type*} [Fintype α] (p : α → Prop) : ℚ := by
  classical exact ((Finset.univ.filter p).card : ℚ) / Fintype.card α

noncomputable def halfProbability [Fintype V] (c : ℕ) (P : V → AddCircle (1 : ℝ)) : ℚ :=
  uniformFraction (fun (a : Fin c → V) => cubeDiff (List.ofFn a) P 0 = half)

/-- Split the first independent direction off a uniform tuple. -/
theorem uniformFraction_succ {α : Type*} [Fintype α] (c : ℕ)
    (p : (Fin (c+1) → α) → Prop) :
    uniformFraction p =
      (∑ a : α, uniformFraction (fun t : Fin c → α => p (Fin.cons a t))) / Fintype.card α := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (c+1) => α)
  have hs : (∑ t : Fin (c+1) → α, if p t then (1 : ℚ) else 0) =
      ∑ a : α, ∑ t : Fin c → α, if p (Fin.cons a t) then 1 else 0 := by
    rw [← Fintype.sum_prod_type']
    exact (e.sum_comp (fun t => if p t then (1 : ℚ) else 0)).symm
  unfold uniformFraction
  simp only [Finset.natCast_card_filter, hs, div_eq_mul_inv, ← Finset.sum_mul]
  simp [Fintype.card_pi, pow_succ, mul_assoc, mul_comm]

theorem halfProbability_succ [Fintype V] (c : ℕ) (P : V → AddCircle (1 : ℝ)) :
    halfProbability (c+1) P =
      (∑ a : V, halfProbability c (diff a P)) / Fintype.card V := by
  unfold halfProbability
  rw [uniformFraction_succ]
  simp only [List.ofFn_cons, cubeDiff]

theorem halfProbability_normalized_succ [Fintype V] (c : ℕ) (P : V → AddCircle (1 : ℝ)) :
    halfProbability (c+2) P =
      (∑ a : V, halfProbability (c+1) (Complementarity.normalizedDerivative P a)) /
        Fintype.card V := by
  rw [halfProbability_succ (c+1)]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  unfold halfProbability
  congr 1
  funext dirs
  rw [List.ofFn_succ]
  change (_ = _) = (cubeDiff (_ :: _) (fun x => diff a P x - P a) 0 = _)
  rw [cubeDiff_sub_const]

theorem halfProbability_one [Fintype V] (P : V → AddCircle (1 : ℝ)) :
    halfProbability 1 P = uniformFraction (fun a : V => diff a P 0 = half) := by
  classical
  have h0 (Q : V → AddCircle (1 : ℝ)) :
      halfProbability 0 Q = if Q 0 = half then 1 else 0 := by
    by_cases h : Q 0 = half <;> simp [halfProbability, uniformFraction, cubeDiff, h]
  rw [halfProbability_succ 0]
  simp_rw [h0]
  simp only [uniformFraction, Finset.natCast_card_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : diff a P 0 = half <;> simp [ha]

/-- Rooted one-direction bound (the minimum-support endpoint). -/
theorem halfProbability_one_le [Fintype V] {r : ℕ} {P : V → AddCircle (1 : ℝ)}
    (hdeg : HasDegreeLE r P) : halfProbability 1 P ≤ 1 - 1 / (2 : ℚ)^r := by
  classical
  rw [halfProbability_one]
  let E := Finset.univ.filter (fun a : V => diff a P 0 = half)
  let M := Finset.univ.filter (fun a : V => diff a P 0 ≠ half)
  have hsum : E.card + M.card = Fintype.card V := by
    simpa only [Finset.card_univ] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset V)) (fun a => diff a P 0 = half)
  have hm : Fintype.card V ≤ 2 ^ r * M.card := by
    convert firstDifference_misses hdeg half_ne_zero using 4
  have hm' : (Fintype.card V : ℚ) ≤ 2^r * (M.card : ℚ) := by exact_mod_cast hm
  have hs' : (E.card : ℚ) + M.card = Fintype.card V := by exact_mod_cast hsum
  unfold uniformFraction
  rw [Finset.filter_congr_decidable Finset.univ (fun a : V => diff a P 0 = half) _]
  change (E.card : ℚ) / Fintype.card V ≤ _
  apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  rw [sub_mul, one_mul, one_div_mul_eq_div]
  have hm'' : (Fintype.card V : ℚ) / 2^r ≤ M.card :=
    (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hm')
  linarith

end AffineEvenCounts
