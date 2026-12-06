module

public import ValuationOneConditional
public import ValuationOneResiduals
public import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FieldSimp

/-! The rank-domination estimate for scalar multilinear perturbations,
Appendix A, equation (23). -/

@[expose] public section
namespace AffineEvenCounts.ValuationOne.RankDomination

local notation "𝔽" => ZMod 2
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module 𝔽 V] [Module 𝔽 W]
variable [Fintype V] [Fintype W]

/-- A surjective linear image of a uniform vector is uniform. -/
theorem uniform_image (φ : V →ₗ[𝔽] W) (hφ : Function.Surjective φ) (p : W → Prop) :
    uniformFraction (fun v => p (φ v)) = uniformFraction p := by
  classical
  let s := Function.surjInv hφ
  have hs (w : W) : φ (s w) = w := Function.rightInverse_surjInv hφ w
  let e : V ≃ W × φ.ker :=
    { toFun := fun v => (φ v, ⟨v - s (φ v), by simp [LinearMap.mem_ker,hs]⟩)
      invFun := fun w => (w.2 : V) + s w.1
      left_inv := by intro v; simp
      right_inv := by
        rintro ⟨w,u⟩
        have hu : φ u = 0 := u.property
        apply Prod.ext
        · simp [hu,hs]
        · apply Subtype.ext; simp [hu,hs] }
  let ep : {v : V // p (φ v)} ≃ {w : W // p w} × φ.ker :=
    { toFun := fun v => (⟨φ v, v.property⟩, (e v).2)
      invFun := fun w => ⟨e.symm ((w.1 : W), w.2), by
        have h := congrArg Prod.fst (e.apply_symm_apply ((w.1 : W), w.2))
        change φ (e.symm ((w.1 : W), w.2)) = (w.1 : W) at h
        exact h.symm ▸ w.1.property⟩
      left_inv := fun v => Subtype.ext (e.symm_apply_apply v)
      right_inv := by
        rintro ⟨⟨w,hw⟩,u⟩
        have h := e.apply_symm_apply (w,u)
        apply Prod.ext
        · apply Subtype.ext; exact congrArg Prod.fst h
        · change (e (e.symm (w,u))).2 = u
          exact congrArg Prod.snd h }
  rw [uniformFraction_subtype,uniformFraction_subtype,Nat.card_congr ep,
    Fintype.card_congr e,Nat.card_prod,Fintype.card_prod,Nat.card_eq_fintype_card (α := φ.ker)]
  push_cast
  have hk : (Fintype.card φ.ker : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

private theorem linear_one (L : V →ₗ[𝔽] 𝔽) (h : L ≠ 0) :
    uniformFraction (fun v => L v = 1) = 1/2 := by
  have hs : Function.Surjective L :=
    surjective_of_ne_zero_of_finrank_eq_one (K := 𝔽) (by simp) h
  rw [uniform_image L hs (fun x => x=1)]
  classical
  rw [uniformFraction_subtype]
  simp [ZMod.card]

private theorem linear_one_le (L : V →ₗ[𝔽] 𝔽) :
    uniformFraction (fun v => L v = 1) ≤ 1/2 := by
  by_cases h : L=0
  · simp [h,uniformFraction]
  · exact (linear_one L h).le

open scoped Classical in
private theorem restrict_fraction (U : Submodule 𝔽 V) (p : V → Prop) :
    uniformFraction (fun v => v ∈ U ∧ p v) =
      uniformFraction (fun v => v ∈ U) * uniformFraction (fun v : U => p v) := by
  classical
  let e : {v : V // v∈U ∧ p v} ≃ {v : U // p v} :=
    { toFun := fun v => ⟨⟨v,v.property.1⟩,v.property.2⟩
      invFun := fun v => ⟨v.val, v.val.property, v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [uniformFraction_subtype,uniformFraction_subtype,uniformFraction_subtype,Nat.card_congr e]
  change _ = (Nat.card U : ℚ) / _ * _
  rw [Nat.card_eq_fintype_card (α := U)]
  have hu : (Fintype.card U : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

private theorem fraction_partition {A : Type*} [Fintype A] (p q : A → Prop) :
    uniformFraction (fun a => p a ∧ q a) + uniformFraction (fun a => ¬p a ∧ q a) =
      uniformFraction q := by
  classical
  unfold uniformFraction
  simp only [Finset.natCast_card_filter, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : p a <;> by_cases hq : q a <;> simp [h,hq]

private theorem fraction_outside (U : Submodule 𝔽 V) (L : V →ₗ[𝔽] 𝔽) :
    (1 - uniformFraction (fun v => v ∈ U)) * uniformFraction (fun v => L v=1) ≤
      uniformFraction (fun v => v ∉ U ∧ L v=1) := by
  classical
  by_cases h : L=0
  · simp [h,uniformFraction]
  have hpart := fraction_partition (fun v => v ∈ U) (fun v => L v=1)
  rw [restrict_fraction] at hpart
  have hrest := linear_one_le (L.comp U.subtype)
  change uniformFraction (fun v : U => L ↑v=1) ≤ 1/2 at hrest
  have hnn : 0 ≤ uniformFraction (fun v => v ∈ U) := by unfold uniformFraction; positivity
  have hmul := mul_le_mul_of_nonneg_left hrest hnn
  rw [linear_one L h] at *
  linarith

/-- Mass of the forbidden span after an independent tail of length c. -/
theorem span_mass (φ : V →ₗ[𝔽] W) (hφ : Function.Surjective φ) {c : ℕ} (t : Fin c → V)
    (ht : LinearIndependent 𝔽 (φ ∘ t)) :
    uniformFraction (fun v => φ v ∈ Submodule.span 𝔽 (Set.range (φ ∘ t))) =
      (2 : ℚ)^c / 2^(Module.finrank 𝔽 W) := by
  classical
  let U := Submodule.span 𝔽 (Set.range (φ ∘ t))
  rw [uniform_image φ hφ (fun w => w∈U),uniformFraction_subtype]
  change (Nat.card U : ℚ) / Fintype.card W = _
  rw [Nat.card_eq_fintype_card (α := U),Module.card_eq_pow_finrank (K := 𝔽) (V := U),
    Module.card_eq_pow_finrank (K := 𝔽) (V := W),ZMod.card,finrank_span_eq_card ht,Fintype.card_fin]
  push_cast
  rfl

private theorem mean_comm {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℚ) :
    Residuals.mean (fun a => Residuals.mean (f a)) =
      Residuals.mean (fun b => Residuals.mean (fun a => f a b)) := by
  simp only [Residuals.mean,div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

open scoped Classical in
private theorem fraction_mean {A : Type*} [Fintype A] (p : A → Prop) :
    uniformFraction p = Residuals.mean (fun a => if p a then 1 else 0) := by
  simp only [uniformFraction,Residuals.mean,Finset.natCast_card_filter]

private theorem mean_const_mul {A : Type*} [Fintype A] (x : ℚ) (f : A → ℚ) :
    Residuals.mean (fun a => x * f a) = x * Residuals.mean f := by
  simp only [Residuals.mean, ← Finset.mul_sum]
  ring

private theorem mean_le {A : Type*} [Fintype A] {f g : A → ℚ} (h : ∀ a, f a ≤ g a) :
    Residuals.mean f ≤ Residuals.mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

private theorem fraction_cons {A : Type*} [Fintype A] (c : ℕ) (p : (Fin (c+1) → A) → Prop) :
    uniformFraction p = Residuals.mean (fun t : Fin c → A =>
      uniformFraction (fun a : A => p (Fin.cons a t))) := by
  classical
  rw [uniformFraction_succ]
  change Residuals.mean _ = _
  simp_rw [fraction_mean]
  exact mean_comm _

def projected (φ : V →ₗ[𝔽] W) {c : ℕ} (v : Fin c → V) := LinearIndependent 𝔽 (φ ∘ v)

omit [Fintype V] [Fintype W] in
private theorem projected_cons (φ : V →ₗ[𝔽] W) {c : ℕ} (a : V) (t : Fin c → V) :
    projected φ (Fin.cons a t) ↔ projected φ t ∧ φ a ∉ Submodule.span 𝔽 (Set.range (φ ∘ t)) := by
  unfold projected
  rw [Fin.comp_cons,linearIndependent_finCons]

abbrev ScalarForm (V : Type*) [AddCommGroup V] [Module 𝔽 V] (c : ℕ) :=
  (Fin c → V) →ₘₗ[𝔽] 𝔽

private def headFunctional {c : ℕ} (G : ScalarForm V (c+1)) (t : Fin c → V) : V →ₗ[𝔽] 𝔽 where
  toFun := fun a => G.curryLeft a t
  map_add' a b := by simp
  map_smul' a b := by simp

/-- For each fixed tail, forbidding its projected span costs at most
its relative size, even after restricting to the ones of the head functional. -/
private theorem extend_tail (φ : V →ₗ[𝔽] W) (hφ : Function.Surjective φ) {c : ℕ}
    (G : ScalarForm V (c+1)) (t : Fin c → V) :
    (1 - (2 : ℚ)^c / 2^(Module.finrank 𝔽 W)) *
      uniformFraction (fun a => projected φ t ∧ G (Fin.cons a t)=1) ≤
      uniformFraction (fun a => projected φ (Fin.cons a t) ∧ G (Fin.cons a t)=1) := by
  classical
  by_cases ht : projected φ t
  · let S := Submodule.span 𝔽 (Set.range (φ ∘ t))
    let U := S.comap φ
    have hs : uniformFraction (fun a => a∈U) = (2 : ℚ)^c / 2^(Module.finrank 𝔽 W) :=
      span_mass φ hφ t ht
    rw [← hs]
    simp only [projected_cons, ht, true_and]
    exact fraction_outside U (headFunctional G t)
  · simp [projected_cons,ht,uniformFraction]

/-- A scalar multilinear form can only increase the chance of independent
projections when the sample is conditioned on the form taking value one. -/
theorem multilinear_rank_domination (φ : V →ₗ[𝔽] W) (hφ : Function.Surjective φ) {c : ℕ}
    (hc : c ≤ Module.finrank 𝔽 W) (G : ScalarForm V c) :
    RankProducts.basisProbability (Module.finrank 𝔽 W) c * uniformFraction (fun v => G v=1) ≤
      uniformFraction (fun v => projected φ v ∧ G v=1) := by
  classical
  induction c with
  | zero =>
    have hp (v : Fin 0 → V) : projected φ v := linearIndependent_empty_type
    simp [RankProducts.basisProbability, hp]
  | succ c ih =>
    let r := Module.finrank 𝔽 W
    let p := RankProducts.basisProbability r c
    let q := 1 - (2 : ℚ)^c / 2^r
    have hq : 0 ≤ q :=
      sub_nonneg.mpr ((div_le_one₀ (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) (by omega)))
    have hβ : RankProducts.basisProbability r (c+1) = p*q := by
      simp [p,q,RankProducts.basisProbability,Finset.prod_range_succ]
    have htail : p * uniformFraction (fun v => G v=1) ≤
        uniformFraction (fun v : Fin (c+1) → V => projected φ (Fin.tail v) ∧ G v=1) := by
      rw [uniformFraction_succ,uniformFraction_succ]
      change p * Residuals.mean _ ≤ Residuals.mean _
      rw [← mean_const_mul]
      apply mean_le
      intro a
      simpa only [Fin.tail_cons,MultilinearMap.curryLeft_apply] using ih (by omega) (G.curryLeft a)
    change RankProducts.basisProbability r (c+1) * _ ≤ _
    rw [hβ,mul_right_comm p q, mul_comm (p * _) q]
    apply (mul_le_mul_of_nonneg_left htail hq).trans
    rw [fraction_cons, fraction_cons, ← mean_const_mul]
    apply mean_le
    intro t
    simpa only [Fin.tail_cons] using extend_tail φ hφ G t

/-- The exact mass of the independent-projection event. -/
theorem projected_mass (φ : V →ₗ[𝔽] W) (hφ : Function.Surjective φ) (c : ℕ) :
    uniformFraction (projected φ (c := c)) = RankProducts.basisProbability (Module.finrank 𝔽 W) c := by
  classical
  induction c with
  | zero =>
    have hp (v : Fin 0 → V) : projected φ v := linearIndependent_empty_type
    simp [uniformFraction,hp,RankProducts.basisProbability]
  | succ c ih =>
    let q := 1 - (2 : ℚ)^c / 2^(Module.finrank 𝔽 W)
    have hslice (t : Fin c → V) :
        uniformFraction (fun a => projected φ (Fin.cons a t)) = q * (if projected φ t then 1 else 0) := by
      by_cases ht : projected φ t
      · let S := Submodule.span 𝔽 (Set.range (φ ∘ t))
        have hpart := fraction_partition (fun v => φ v∈S) (fun _ => True)
        simp only [and_true] at hpart
        have htop : uniformFraction (fun _ : V => True)=1 := by simp [uniformFraction]
        rw [htop,span_mass φ hφ t ht] at hpart
        simp only [projected_cons,ht,true_and,ite_true,mul_one]
        change _ = 1 - _
        linarith
      · simp [projected_cons,ht,uniformFraction]
    rw [fraction_cons]
    simp_rw [hslice]
    rw [mean_const_mul, ← fraction_mean,ih]
    simp [RankProducts.basisProbability,Finset.prod_range_succ,q,mul_comm]

open Residuals

open scoped Classical in
noncomputable def rankEvent (φ : V →ₗ[𝔽] W) (c : ℕ) : (Fin c → V) → Bool :=
  fun v => decide (projected φ v)

noncomputable def ones {c : ℕ} (G : ScalarForm V c) : (Fin c → V) → Bool := fun v => decide (G v = 1)

/-- Every positive-order scalar multilinear form takes value one on at
most half of all tuples. This includes the zero residual top in Section 5.2. -/
theorem ones_le_half {c : ℕ} (G : ScalarForm V (c+1)) : mass (ones G) ≤ 1/2 := by
  classical
  rw [mass_eq_uniformFraction]
  simp only [ones,decide_eq_true_eq]
  rw [fraction_cons]
  have hbound := mean_le (A := Fin c → V) (g := fun _ => (1/2 : ℚ))
    (fun t : Fin c → V => linear_one_le (headFunctional G t))
  change Residuals.mean (fun t : Fin c → V => uniformFraction (fun a => G (Fin.cons a t)=1)) ≤ _
  calc
    _ ≤ Residuals.mean (fun _ : Fin c → V => (1/2 : ℚ)) := hbound
    _ = _ := by simp [Residuals.mean]

/-- The symmetric-difference estimate (23) for a genuine multilinear
perturbation of the full-rank event. -/
theorem perturbation_bound (φ : V →ₗ[𝔽] W) (hφ : Function.Surjective φ) {c : ℕ}
    (hc : c ≤ Module.finrank 𝔽 W) (G : ScalarForm V c) :
    let p := RankProducts.basisProbability (Module.finrank 𝔽 W) c
    mass (symDiff (rankEvent φ c) (ones G)) ≤ p - (2*p-1)*mass (ones G) := by
  classical
  dsimp only
  have h := multilinear_rank_domination φ hφ hc G
  have hr := projected_mass φ hφ c
  rw [symDiff_mass]
  simp only [mass_eq_uniformFraction,joint,ones,rankEvent,Bool.and_eq_true,decide_eq_true_eq]
  rw [hr]
  linarith

private theorem binary_cases : ∀ x : 𝔽, x=0 ∨ x=1 := by decide

omit [Fintype V] in
theorem ones_add {c : ℕ} (G H : ScalarForm V c) :
    ones (G+H) = symDiff (ones G) (ones H) := by
  funext v
  have htwo : (1 : 𝔽)+1=0 := by decide
  rcases binary_cases (G v) with hG | hG <;> rcases binary_cases (H v) with hH | hH <;>
    simp [ones,symDiff,hG,hH,htwo]

/-- The pure power of a linear row detects whether every entry is one. -/
noncomputable def rowForm (L : V →ₗ[𝔽] 𝔽) (c : ℕ) : ScalarForm V c :=
  (MultilinearMap.mkPiAlgebra 𝔽 (Fin c) 𝔽).compLinearMap (fun _ => L)

omit [Fintype V] in
theorem rowForm_one_iff (L : V →ₗ[𝔽] 𝔽) {c : ℕ} (v : Fin c → V) :
    rowForm L c v=1 ↔ ∀ i, L (v i)=1 := by
  change ∏ i, L (v i) = 1 ↔ _
  constructor
  · intro h i
    rcases binary_cases (L (v i)) with hz | ho
    · have : (∏ j, L (v j))=0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
      exact ((zero_ne_one : (0 : 𝔽)≠1) (this.symm.trans h)).elim
    · exact ho
  · intro h; simp [h]

/-- A product event on independent coordinates has product mass. -/
theorem all_coordinates {A : Type*} [Fintype A] (c : ℕ) (p : A → Prop) :
    uniformFraction (fun t : Fin c → A => ∀ i, p (t i)) = uniformFraction p ^ c := by
  classical
  let e : {t : Fin c → A // ∀ i, p (t i)} ≃ (Fin c → {a : A // p a}) :=
    { toFun := fun t i => ⟨t.val i,t.property i⟩
      invFun := fun t => ⟨fun i => t i,fun i => (t i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [uniformFraction_subtype,uniformFraction_subtype,Nat.card_congr e]
  simp [div_pow]

theorem row_mass (L : V →ₗ[𝔽] 𝔽) (hL : L ≠ 0) (c : ℕ) :
    mass (ones (rowForm L c)) = dyadic c := by
  simp only [mass_eq_uniformFraction,ones,decide_eq_true_eq,rowForm_one_iff]
  rw [all_coordinates c (fun a => L a=1),linear_one L hL]
  rfl

theorem joint_row_mass (L K : V →ₗ[𝔽] 𝔽) (hLK : Function.Surjective (L.prod K)) (c : ℕ) :
    mass (joint (ones (rowForm L c)) (ones (rowForm K c))) = (dyadic c)^2 := by
  classical
  simp only [mass_eq_uniformFraction,joint,ones,Bool.and_eq_true,decide_eq_true_eq,rowForm_one_iff,
    ← forall_and]
  rw [all_coordinates c (fun a => L a=1 ∧ K a=1)]
  let p (b : 𝔽 × 𝔽) := b=(1,1)
  have h : (fun v : V => L v=1 ∧ K v=1) = (fun v => p (L.prod K v)) := by
    funext v; simp [p,Prod.ext_iff]
  rw [h,uniform_image (L.prod K) hLK p,uniformFraction_subtype]
  simp only [p,Nat.card_eq_fintype_card,Fintype.card_unique,Fintype.card_prod,ZMod.card,
    Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,dyadic]
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

theorem one_row_bound (φ : V →ₗ[𝔽] W) (hφ : Function.Surjective φ) {c : ℕ}
    (hc : c ≤ Module.finrank 𝔽 W) (G : ScalarForm V c) (L : V →ₗ[𝔽] 𝔽) (hL : L ≠ 0)
    (hp : 1/2 ≤ RankProducts.basisProbability (Module.finrank 𝔽 W) c) :
    let p := RankProducts.basisProbability (Module.finrank 𝔽 W) c
    mass (clip (symDiff (rankEvent φ c) (ones G)) (ones (rowForm L c))) ≤ p*(1-dyadic c) := by
  have h := rankDomination_clip (rankEvent φ c) (ones G) (ones (rowForm L c)) _ hp
    (perturbation_bound φ hφ hc G) (by simpa only [ones_add] using perturbation_bound φ hφ hc (G+rowForm L c))
  rwa [row_mass L hL c] at h

theorem two_row_bound (φ : V →ₗ[𝔽] W) (hφ : Function.Surjective φ) {c : ℕ}
    (hc : c ≤ Module.finrank 𝔽 W) (G : ScalarForm V c) (L K : V →ₗ[𝔽] 𝔽) (hL : L ≠ 0)
    (hK : K ≠ 0) (hLK : Function.Surjective (L.prod K))
    (hp : 1/2 ≤ RankProducts.basisProbability (Module.finrank 𝔽 W) c) :
    let p := RankProducts.basisProbability (Module.finrank 𝔽 W) c
    mass (twoRows (symDiff (rankEvent φ c) (ones G)) (ones (rowForm L c)) (ones (rowForm K c))) ≤
      p*(1-2*dyadic c+2*(dyadic c)^2) := by
  exact rankDomination_twoRows _ _ _ _ _ _ hp
    (by simpa only [ones_add] using perturbation_bound φ hφ hc (G+rowForm L c))
    (by simpa only [ones_add] using perturbation_bound φ hφ hc (G+rowForm K c))
    (row_mass L hL c) (row_mass K hK c) (joint_row_mass L K hLK c)

end AffineEvenCounts.ValuationOne.RankDomination
