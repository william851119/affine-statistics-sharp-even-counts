module

public import NonclassicalReduction
public import HigherValuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The nested degree and cube-order inductions for circle-valued phases. -/

@[expose] public section
open scoped BigOperators Classical
namespace AffineEvenCounts.Nonclassical
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

omit [Module 𝔽 V] in
private theorem sharp_of_strong {r c : ℕ} (hcr : c ≤ r) {P : V → Circle} (hs : strongBound r c P) :
    halfProbability c P ≤ beta r c := by
  have hp : 0 ≤ beta r c := (RankProducts.basisProbability_pos hcr).le
  have h := mul_nonneg hp (show 0 ≤ 2/(2:ℚ)^r by positivity)
  unfold strongBound at hs
  linarith

private theorem low_double_sharp {r c : ℕ} (hcr : c+4 ≤ r) (P : V → Circle)
    (hp : HasDegreeLE r P) (h0 : P 0=0) (hd : HasDegreeLE c (double P)) :
    halfProbability (c+2) P ≤ beta r (c+2) := by
  obtain ⟨C,hC,_,h2,hs⟩ := HyperplaneLift.low_double_reduction P hp h0 hd (by omega)
  have he : halfProbability (c+2) P = halfProbability (c+2) C := by
    unfold halfProbability
    simp_rw [hs]
  exact he ▸ ClassicalPhases.classical_halfProbability_le (by omega) hC h2

private def Case (V : Type*) [AddCommGroup V] [Fintype V] (c : ℕ) : Prop :=
  ∀ (r : ℕ) (P : V → Circle), c+4 ≤ r → P 0=0 → HasDegreeLE r P →
    halfProbability (c+2) P ≤ beta r (c+2) ∧
      (¬HasDegreeLE c (double P) → strongBound r (c+2) P)

private theorem base_case : Case V 0 := by
  intro r P hcr h0 hp
  have hs (hn : ¬HasDegreeLE 0 (double P)) : strongBound r 2 P := by
    have hex : ∃ x, P x+P x≠0 := by
      by_contra! hz
      apply hn
      intro x
      exact (hz x).trans (hz 0).symm
    exact TwoPoint.nonclassical_upper TopForm.binary_add_self hcr h0 hp hex
  refine ⟨?_,hs⟩
  by_cases hd : HasDegreeLE 0 (double P)
  · exact low_double_sharp hcr P hp h0 hd
  · exact sharp_of_strong (by omega) (hs hd)

omit [Fintype V] [Module 𝔽 V] in
private theorem restore_double_degree {m : ℕ} (P : V → Circle) (a : V)
    (h : HasDegreeLE m (double (Complementarity.normalizedDerivative P a))) :
    HasDegreeLE m (diff a (double P)) := by
  have he : diff a (double P) = fun x => double (Complementarity.normalizedDerivative P a) x + double P a := by
    funext x
    unfold double Complementarity.normalizedDerivative diff
    abel_nf
    norm_num [smul_smul]
  rw [he]
  exact h.add (HasDegreeLE.const _ _)

private theorem quarter_of_codim {K : Submodule 𝔽 V} (h : 2 ≤ AlternatingForms.codim K) :
    uniformFraction (fun x : V => x∈K) ≤ 1/4 := by
  have hc := AlternatingForms.card_mul_pow_codim K
  have hcount : Nat.card K * 4 ≤ Nat.card V := by
    rw [← hc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) h)
  rw [ClassicalPhases.uniform_eq_card]
  apply (div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by norm_num : (0:ℚ)<4)).mpr
  rw [one_mul, ← Nat.card_eq_fintype_card]
  exact_mod_cast hcount

private theorem high_rank_step {c m t : ℕ} (prev : Case V c) (P : V → Circle)
    (hcr : c+4 ≤ m) (hct : c ≤ t) (h0 : P 0=0) (hp : HasDegreeLE (m+1) P)
    (K : Submodule 𝔽 V) (hk : 2 ≤ AlternatingForms.codim K)
    (hmem : ∀ a, a ∈ K ↔ HasDegreeLE t (diff a (double P))) : strongBound (m+1) (c+3) P := by
  let p := beta m (c+2)
  let δ := 1/(2:ℚ)^(m+1)
  let Q := Complementarity.normalizedDerivative P
  have hp' : 0 ≤ p := (RankProducts.basisProbability_pos (r := m) (c := c+2) (by omega)).le
  have hd : 0 ≤ δ := by dsimp [δ]; positivity
  have hQ (a : V) := prev m (Q a) hcr
    (by simp [Q, Complementarity.normalizedDerivative, h0])
    ((hp a).sub_const (P a))
  have hscale : 2/(2:ℚ)^m = 4*δ := by dsimp [δ]; rw [pow_succ]; field_simp; norm_num
  have hm := ClassicalPhases.weighted_bound (fun a => halfProbability (c+2) (Q a))
    (fun a => a∈K) p (4*δ) (1/4) hp' (by positivity) (quarter_of_codim hk)
    (fun a _ => (hQ a).1) (fun a ha => by
      have hn : ¬HasDegreeLE c (double (Q a)) := fun h =>
        ha ((hmem a).mpr ((restore_double_degree P a h).mono hct))
      have hh := (hQ a).2 hn
      unfold strongBound at hh
      rwa [hscale] at hh)
  unfold strongBound
  rw [halfProbability_normalized_succ (c+1), ← Fintype.expect_eq_sum_div_card,
    ClassicalPhases.beta_succ_succ m (c+2)]
  rw [show 2/(2:ℚ)^(m+1) = 2*δ by simp [δ, div_eq_mul_inv]]
  change _ ≤ ((1-δ)*p)*(1-2*δ)
  change (𝔼 a, halfProbability (c+2) (Q a)) ≤ _
  calc
    _ ≤ _ := hm
    _ ≤ _ := by nlinarith [mul_nonneg hp' (sq_nonneg δ)]

private theorem strong_succ {c r : ℕ} (rankOne : RankOneStep V)
    (prev : Case V c) (hcr : c+5 ≤ r) :
    ∀ T : ℕ, ∀ P : V → Circle, P 0=0 → HasDegreeLE r P → HasDegreeLE T (double P) →
      ¬HasDegreeLE (c+1) (double P) → strongBound r (c+3) P := by
  intro T
  induction T using Nat.strong_induction_on with
  | ind T ih =>
    intro P h0 hp hd hn
    rcases T with _ | _ | t
    · exact False.elim (hn (hd.mono (by omega)))
    · exact False.elim (hn (hd.mono (by omega)))
    by_cases hl : HasDegreeLE (t+1) (double P)
    · exact ih _ (by omega) P h0 hp hl hn
    have hct : c ≤ t := by
      by_contra! h
      exact hn (hd.mono (by omega))
    let K := (TopForm.multilinear hd).curryLeft.ker
    have hmem := mem_top_kernel_iff hd
    have hpos : 0 < AlternatingForms.codim K := by
      by_contra! hz
      have he : K = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hdim := AlternatingForms.codim_add_finrank K
        omega
      apply hl
      intro a
      exact (hmem a).mp (show a∈K by simp [he])
    by_cases h1 : AlternatingForms.codim K=1
    · exact rankOne c t r P hcr hct h0 hp hd hl K h1 hmem
        (fun Q hQ0 hQ hT hN => ih (t+1) (by omega) Q hQ0 hQ hT hN)
    · obtain ⟨m,rfl⟩ : ∃ m, r=m+1 := ⟨r-1, by omega⟩
      exact high_rank_step prev P (by omega) hct h0 hp K (by omega) hmem

private theorem all_cases (rankOne : RankOneStep V) (c : ℕ) : Case V c := by
  induction c with
  | zero => exact base_case
  | succ c ih =>
    intro r P hcr h0 hp
    have hs := strong_succ rankOne ih (r := r) (by omega) r P h0 hp (hp.add hp)
    refine ⟨?_,hs⟩
    by_cases hl : HasDegreeLE (c+1) (double P)
    · exact low_double_sharp hcr P hp h0 hl
    · exact sharp_of_strong (by omega) (hs hl)

/-- The sharp arbitrary-order estimate follows from the hyperplane-radical step. -/
theorem sharp_of_rank_one (rankOne : RankOneStep V) {c r : ℕ} (hcr : c+2 ≤ r)
    {P : V → Circle} (h0 : P 0=0) (hp : HasDegreeLE r P) : halfProbability c P ≤ beta r c := by
  rcases c with _ | _ | c
  · unfold halfProbability
    rw [ClassicalPhases.uniform_eq_card]
    simp only [beta, Finset.range_zero, Finset.prod_empty]
    apply (div_le_one (by exact_mod_cast Fintype.card_pos)).mpr
    exact_mod_cast (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq
      (Nat.card_eq_fintype_card (α := Fin 0 → V))
  · simpa [beta] using halfProbability_one_le hp
  · exact (all_cases rankOne c r P (by omega) h0 hp).1

/-- The stronger deficit in the nonclassical part of the same induction. -/
theorem robust_of_rank_one (rankOne : RankOneStep V) {c r : ℕ} (hcr : c+4 ≤ r)
    {P : V → Circle} (h0 : P 0=0) (hp : HasDegreeLE r P) (hn : ¬HasDegreeLE c (double P)) :
    strongBound r (c+2) P :=
  (all_cases rankOne c r P hcr h0 hp).2 hn

end AffineEvenCounts.Nonclassical
