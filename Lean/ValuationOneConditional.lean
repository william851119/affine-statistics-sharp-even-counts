module

public import TopForm
public import PolynomialLift
public import AlternatingForms
public import ValuationOneEstimates
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith

/-! The conditional quadratic estimate in Section 3 of the every-even-count
manuscript, with conditionally sampled directions parametrized by a coset. -/

@[expose] public section
namespace AffineEvenCounts.ValuationOne

local notation "𝔽" => ZMod 2
local notation "𝕋" => AddCircle (1 : ℝ)
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module 𝔽 V] [Module 𝔽 W]
variable [Fintype W]

/-- Directions are independently uniform on the parametrized coset
`e + range φ`; the outer tuple uses ordinary rooted differences. -/
noncomputable def cosetHalf (φ : W →ₗ[𝔽] V) (e : V) (c : ℕ) (P : V → 𝕋) : ℚ :=
  uniformFraction (fun a : Fin c → W =>
    cubeDiff (List.ofFn (fun i => φ (a i) + e)) P 0 = half)

private theorem cosetHalf_nonneg (φ : W →ₗ[𝔽] V) (e : V) (c : ℕ) (P : V → 𝕋) :
    0 ≤ cosetHalf φ e c P := by unfold cosetHalf uniformFraction; positivity

private theorem cosetHalf_succ (φ : W →ₗ[𝔽] V) (e : V) (c : ℕ) (P : V → 𝕋) :
    cosetHalf φ e (c+1) P =
      (∑ u : W, cosetHalf φ e c (diff (φ u+e) P)) / Fintype.card W := by
  unfold cosetHalf
  rw [uniformFraction_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  funext v
  simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, cubeDiff]

private theorem cosetHalf_succ_normalized (φ : W →ₗ[𝔽] V) (e : V) (c : ℕ) (P : V → 𝕋) :
    cosetHalf φ e (c+2) P =
      (∑ u : W, cosetHalf φ e (c+1) (Complementarity.normalizedDerivative P (φ u+e))) /
        Fintype.card W := by
  rw [cosetHalf_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  unfold cosetHalf
  congr 1
  funext v
  rw [List.ofFn_succ]
  exact congrArg (· = half) (congrFun (cubeDiff_sub_const _ _ (diff (φ u+e) P) (P (φ u+e))) 0).symm

private theorem cosetHalf_one (φ : W →ₗ[𝔽] V) (e : V) (P : V → 𝕋) (hz : P 0=0) :
    cosetHalf φ e 1 P = uniformFraction (fun u : W => P (φ u+e)=half) := by
  classical
  have h0 (Q : V → 𝕋) : cosetHalf φ e 0 Q = if Q 0=half then 1 else 0 := by
    by_cases h : Q 0=half <;> simp [cosetHalf, uniformFraction, cubeDiff, h]
  rw [cosetHalf_succ  _ _ 0]
  simp_rw [h0]
  simp only [uniformFraction, Finset.natCast_card_filter, diff, zero_add, hz, sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : P (φ u+e)=half <;> simp [h]

private theorem quadratic_coset (φ : W →ₗ[𝔽] V) (e : V) (P : V → 𝕋)
    (hp : HasDegreeLE 2 P) (hd : HasDegreeLE 0 (fun x => P x + P x)) (hz : P 0=0)
    (he : ∀ y, P (y+e) = P e - P y) (hn : (TopForm.alternating hp hd).compLinearMap φ ≠ 0) :
    1/4 ≤ cosetHalf φ e 1 P := by
  classical
  let Q := fun u : W => P (φ u+e)
  have degQ : HasDegreeLE 2 Q := (hp.translate e).compHom φ.toAddMonoidHom
  have hnQ : ∃ u, Q u ≠ 0 := by
    by_contra! hc
    apply hn
    have hPφ (u : W) : P (φ u) = P e := by
      have h := hc u
      change P (φ u+e)=0 at h
      rw [he] at h
      exact (sub_eq_zero.mp h).symm
    have h₀ := hPφ 0
    simp only [map_zero, hz] at h₀
    ext v
    change TopForm.bit (cubeDiff (List.ofFn (φ ∘ _)) P 0) = 0
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [List.ofFn_zero, cubeDiff, diff, zero_add, Function.comp_apply, ← map_add,
      hPφ, hz, ← h₀, sub_self, TopForm.bit_zero]
  have hcount := minimumSupport degQ hnQ
  have hs : supportPoints Q = Finset.univ.filter (fun u : W => Q u = half) := by
    ext u
    have ht : Q u+Q u = 0 := by simpa [Q, hz] using hd (φ u+e)
    rcases TopForm.torsion_cases ht with hu | hu <;> simp [hu, half_ne_zero, Ne.symm half_ne_zero]
  rw [hs] at hcount
  rw [cosetHalf_one φ e P hz]
  unfold uniformFraction
  rw [Finset.filter_congr_decidable Finset.univ (fun u : W => P (φ u+e)=half) _]
  have hN : (0 : ℚ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ hN]
  have hc : (Fintype.card W : ℚ) ≤ 4 * ((Finset.univ.filter (fun u : W => Q u=half)).card : ℚ) :=
    by exact_mod_cast hcount
  change 1/4 * ↑(Fintype.card W) ≤ ((Finset.univ.filter (fun u : W => Q u=half)).card : ℚ)
  linarith

/-- Fraction of directions preserving a nonzero contraction of a nonzero
alternating form. This step does not require independence of the tuple prefix. -/
theorem nonzero_contraction_density [FiniteDimensional 𝔽 W] {m : ℕ}
    (F : AlternatingForms.Form W (m+1)) (hn : F ≠ 0) :
    1 - dyadic (m+1) ≤ uniformFraction (fun u : W => F.curryLeft u ≠ 0) := by
  classical
  let S := Finset.univ.filter (fun u : W => F.curryLeft u = 0)
  have hs : S.card = Nat.card (AlternatingForms.radical F) := by
    let _ := Fintype.ofFinite (AlternatingForms.radical F)
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_of_subtype S (by intro u; simp [S])).symm
  have h := AlternatingForms.radical_card_mul_pow_le F hn
  rw [← hs, Nat.card_eq_fintype_card] at h
  let E := Finset.univ.filter (fun u : W => F.curryLeft u ≠ 0)
  have htot : S.card + E.card = Fintype.card W := by
    simpa [S,E] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun u : W => F.curryLeft u=0)
  have hq : (S.card : ℚ) * 2^(m+1) ≤ Fintype.card W := by exact_mod_cast h
  have hN : (0 : ℚ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  have htot' : (S.card : ℚ) + E.card = Fintype.card W := by exact_mod_cast htot
  unfold uniformFraction
  rw [Finset.filter_congr_decidable Finset.univ (fun u : W => F.curryLeft u ≠ 0) _]
  change _ ≤ (E.card : ℚ) / Fintype.card W
  rw [le_div_iff₀ hN, dyadic, one_div_pow]
  have hSp : (S.card : ℚ) ≤ (Fintype.card W : ℚ)/(2:ℚ)^(m+1) :=
    (le_div_iff₀ (by positivity)).mpr hq
  rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
  linarith

/-- All ranks down to the last quadratic contraction. This is equation (6)
when the parametrizing map is the inclusion of the kernel of the conditioning
covector. No bound on the ambient dimensions is imposed. -/
theorem cosetHalf_lower [FiniteDimensional 𝔽 W] (m : ℕ) (φ : W →ₗ[𝔽] V) (e : V)
    (P : V → 𝕋) (hp : HasDegreeLE (m+2) P)
    (hd : HasDegreeLE m (fun x => P x + P x)) (hz : P 0=0)
    (he : ∀ x, P (x+e) = P e - P x) (hn : (TopForm.alternating hp hd).compLinearMap φ ≠ 0) :
    target (m+2) / 3 ≤ cosetHalf φ e (m+1) P := by
  classical
  induction m generalizing P with
  | zero =>
    have h := quadratic_coset φ e P hp hd hz he hn
    exact (by norm_num [target, RankProducts.factorBlock, Finset.prod_range_succ] :
      target 2 / 3 ≤ 1 / 4).trans h
  | succ m ih =>
    let F := TopForm.alternating hp hd
    let S := fun u : W => (F.compLinearMap φ).curryLeft u ≠ 0
    let A := fun u : W => cosetHalf φ e (m+1) (Complementarity.normalizedDerivative P (φ u+e))
    let p := target (m+2) / 3
    have hprob := nonzero_contraction_density (F.compLinearMap φ) hn
    change 1 - dyadic (m+3) ≤ uniformFraction S at hprob
    have hA (u : W) (hu : S u) : p ≤ A u := by
      let a := φ u + e
      let Q := Complementarity.normalizedDerivative P a
      have hpQ : HasDegreeLE (m+2) Q := (hp a).sub_const (P a)
      have hdQ : HasDegreeLE m (fun x => Q x + Q x) := by
        have h := (hd a).sub_const (P a + P a)
        have eqf : (fun x => Q x + Q x) =
            (fun x => diff a (fun y => P y + P y) x - (P a+P a)) := by
          funext x
          simp only [Q, Complementarity.normalizedDerivative, diff]
          abel
        exact eqf ▸ h
      have hf : F.curryLeft a = TopForm.alternating hpQ hdQ := by
        ext v
        exact TopForm.multilinear_cons_normalized hp a _
      have hnQ : (TopForm.alternating hpQ hdQ).compLinearMap φ ≠ 0 := by
        rw [← hf]
        have hrad : F.curryLeft e = 0 := TopForm.complementary_curryLeft_zero hp hd he
        simpa [S, a, map_add, hrad, AlternatingMap.curryLeft_compLinearMap] using hu
      have hcomp := Complementarity.normalizedDerivative_complementary hz he a
      exact ih Q hpQ hdQ hcomp.1 hcomp.2 hnQ
    have hnW : (0 : ℚ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
    have lower : uniformFraction S * p ≤ (∑ u, A u) / Fintype.card W := by
      calc
        _ = (∑ u : W, (if S u then (1 : ℚ) else 0) * p) / Fintype.card W := by
          have hfrac : uniformFraction S =
              (∑ u : W, if S u then (1 : ℚ) else 0) / Fintype.card W := by
            unfold uniformFraction
            rw [Finset.natCast_card_filter]
            congr 1
            apply Finset.sum_congr rfl
            intro u _
            dsimp only [S]
            split_ifs <;> rfl
          rw [hfrac, ← Finset.sum_mul]
          ring
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ hnW.le
          apply Finset.sum_le_sum
          intro u _
          by_cases hu : S u
          · simpa [hu] using hA u hu
          · simpa [hu] using cosetHalf_nonneg φ e (m+1)
              (Complementarity.normalizedDerivative P (φ u+e))
    rw [cosetHalf_succ_normalized]
    change target ((m+2)+1) / 3 ≤ (∑ u, A u) / Fintype.card W
    rw [target_succ (m+2)]
    calc
      _ = (1 - dyadic (m+3)) * p := by unfold p; ring
      _ ≤ uniformFraction S * p :=
        mul_le_mul_of_nonneg_right hprob (div_nonneg (target_pos _).le (by norm_num))
      _ ≤ _ := lower

open scoped Classical in
/-- Lemma 3.1 on the actual hyperplane `ℓ = 1`. Translation by `e` identifies
the uniform points of this hyperplane with the uniform points of its kernel. -/
theorem conditional_quadratic_lower [Fintype V] [FiniteDimensional 𝔽 V] (m : ℕ)
    (ℓ : V →ₗ[𝔽] 𝔽) (e : V) (hℓ : ℓ e=1) (P : V → 𝕋)
    (hp : HasDegreeLE (m+2) P) (hd : HasDegreeLE m (fun x => P x + P x))
    (hz : P 0=0) (he : ∀ x, P (x+e) = P e - P x) (hn : TopForm.alternating hp hd ≠ 0) :
    target (m+2)/3 ≤ cosetHalf ℓ.ker.subtype e (m+1) P := by
  apply cosetHalf_lower m _ e P hp hd hz he
  intro hres
  have hnℓ : ℓ ≠ 0 := by intro h; simp [h] at hℓ
  have hcod : AlternatingForms.codim ℓ.ker=1 := by
    have hc := AlternatingForms.codim_add_finrank ℓ.ker
    have hk := Module.Dual.finrank_ker_add_one_of_ne_zero hnℓ
    omega
  have hsub := AlternatingForms.radical_le_vanishing_hyperplane _ hn ℓ.ker hcod hres
  have hf : e ∈ AlternatingForms.radical (TopForm.alternating hp hd) :=
    TopForm.complementary_curryLeft_zero hp hd he
  have he0 : ℓ e=0 := hsub hf
  rw [hℓ] at he0
  exact one_ne_zero he0

theorem uniformFraction_subtype {A : Type*} [Fintype A] (p : A → Prop) :
    uniformFraction p = (Nat.card {x // p x} : ℚ) / Fintype.card A := by
  classical
  unfold uniformFraction
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

open scoped Classical in
/-- Parameterizing the affine row `ℓ=1` gives an exact factor `2⁻ᶜ`,
for every event on `c` ordered independent directions. -/
theorem row_density [Fintype V] (ℓ : V →ₗ[𝔽] 𝔽) (e : V) (he : ℓ e=1)
    (c : ℕ) (p : (Fin c → V) → Prop) :
    uniformFraction (fun v : Fin c → V => (∀ i, ℓ (v i)=1) ∧ p v) =
      dyadic c * uniformFraction (fun w : Fin c → ℓ.ker => p (fun i => ↑(w i)+e)) := by
  classical
  let σ : V ≃ 𝔽 × ℓ.ker :=
    { toFun := fun x => (ℓ x, ⟨x - (ℓ x) • e, by simp [LinearMap.mem_ker, he]⟩)
      invFun := fun x => (x.2 : V) + x.1 • e
      left_inv := by intro x; simp
      right_inv := by
        rintro ⟨b, v⟩
        have hv : ℓ v = 0 := v.property
        apply Prod.ext
        · simp [hv, he]
        · apply Subtype.ext; simp [hv, he] }
  have hcard : Fintype.card V = 2 * Fintype.card ℓ.ker := by
    simpa [Fintype.card_prod, ZMod.card] using Fintype.card_congr σ
  let toRow (w : Fin c → ℓ.ker) := fun i => (w i : V) + e
  let fromRow (v : Fin c → V) (h : ∀ i, ℓ (v i)=1) : Fin c → ℓ.ker :=
    fun i => ⟨v i - e, by simp [LinearMap.mem_ker, h, he]⟩
  have hback (v : Fin c → V) (h : ∀ i, ℓ (v i)=1) : toRow (fromRow v h) = v := by
    funext i; simp [toRow, fromRow]
  let τ : {v : Fin c → V // (∀ i, ℓ (v i)=1) ∧ p v} ≃
      {w : Fin c → ℓ.ker // p (toRow w)} :=
    { toFun := fun v => ⟨fromRow v v.property.1, (hback v.val v.property.1).symm ▸ v.property.2⟩
      invFun := fun w => ⟨toRow w, ⟨fun i => by
        have h := (w.val i).property
        simpa [toRow, LinearMap.mem_ker] using
          (show ℓ ((w.val i : ℓ.ker) : V) + ℓ e = 1 by rw [show ℓ _=0 from h, he, zero_add]), w.property⟩⟩
      left_inv := fun v => Subtype.ext (hback v v.property.1)
      right_inv := by intro w; apply Subtype.ext; funext i; apply Subtype.ext; simp [fromRow, toRow] }
  rw [uniformFraction_subtype, uniformFraction_subtype, Nat.card_congr τ]
  simp only [Fintype.card_fun, Fintype.card_fin, hcard, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
    dyadic, one_div_pow, mul_pow]
  change _ = _ * ((Nat.card {w : Fin c → ℓ.ker // p (toRow w)} : ℚ) / _)
  ring

open scoped Classical in
/-- The unconditional joint mass in Lemma 3.1, equation (7). -/
theorem conditional_quadratic_joint [Fintype V] [FiniteDimensional 𝔽 V] (m : ℕ)
    (ℓ : V →ₗ[𝔽] 𝔽) (e : V) (hℓ : ℓ e=1) (P : V → 𝕋)
    (hp : HasDegreeLE (m+2) P) (hd : HasDegreeLE m (fun x => P x + P x))
    (hz : P 0=0) (he : ∀ x, P (x+e) = P e - P x) (hn : TopForm.alternating hp hd ≠ 0) :
    dyadic (m+1) * (target (m+2)/3) ≤ uniformFraction (fun v : Fin (m+1) → V =>
      (∀ i, ℓ (v i)=1) ∧ cubeDiff (List.ofFn v) P 0 = half) := by
  rw [row_density ℓ e hℓ]
  exact mul_le_mul_of_nonneg_left (conditional_quadratic_lower m ℓ e hℓ P hp hd hz he hn)
    (dyadic_pos _).le

end AffineEvenCounts.ValuationOne
