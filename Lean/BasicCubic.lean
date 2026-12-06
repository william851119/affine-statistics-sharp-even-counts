module

public import ValuationOneQuarticRankOne
public import WalshSpectrum
import Mathlib.Tactic.Linarith

/-! Quadratic polar averages and the basic-cubic estimate in Appendix B.6. -/

@[expose] public section
namespace AffineEvenCounts.BasicCubic
open ClassicalPhases AlternatingForms ValuationOne
open scoped Classical BigOperators
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

noncomputable def signMean (f : V → 𝔽) : ℚ := 𝔼 x, Walsh.sign (f x)

noncomputable def cubeBias (c : ℕ) (f : V → 𝔽) : ℚ := 1-2*hitFraction c f

theorem sign_bit (b : 𝔽) : Walsh.sign b = 1-2*TwoPoint.bit (b=1) := by
  rcases (show ∀ x : 𝔽,x=0 ∨ x=1 by decide) b with rfl|rfl <;> norm_num [Walsh.sign,TwoPoint.bit]

omit [Module 𝔽 V] in
theorem cubeBias_expect (c : ℕ) (f : V → 𝔽) :
    cubeBias c f = 𝔼 v : Fin c → V, Walsh.sign (cubeDiff (List.ofFn v) f 0) := by
  simp only [cubeBias,hitFraction,TwoPoint.fraction_eq_expect,sign_bit,Finset.expect_sub_distrib,
    Fintype.expect_const,← Finset.mul_expect]

omit [Module 𝔽 V] in
theorem mean1 {f : V → 𝔽} (hf : f 0=0) : cubeBias 1 f=signMean f := by
  rw [cubeBias_expect]
  apply Fintype.expect_equiv (Equiv.funUnique (Fin 1) V)
  intro v
  simp [List.ofFn_succ,cubeDiff,diff,hf,Equiv.funUnique]

noncomputable def pair (B : Form V 2) (x y : V) : 𝔽 := B (Fin.cons x (fun _ => y))

omit [Fintype V] in
theorem pair_symm (B : Form V 2) (x y : V) : pair B x y = pair B y x := by
  have h := AlternatingForms.contract_comm B x y
  have he (v : V) : Fin.cons v (Fin.elim0 : Fin 0 → V)=(fun _ : Fin 1 => v) := by
    funext i; fin_cases i; rfl
  have hh := congrArg (fun F : Form V 0 => F Fin.elim0) h
  change B (Fin.cons x (Fin.cons y Fin.elim0))=B (Fin.cons y (Fin.cons x Fin.elim0)) at hh
  simpa only [he,pair] using hh

omit [Fintype V] in
noncomputable def pairLinear (B : Form V 2) (x : V) : V →ₗ[𝔽] 𝔽 where
  toFun := fun y => (B.curryLeft y) (fun _ => x)
  map_add' := by intro a b; simp
  map_smul' := by intro a b; simp

omit [Fintype V] in
theorem pairLinear_apply (B : Form V 2) (x y : V) : pairLinear B x y = pair B x y := pair_symm B y x

omit [Fintype V] in
theorem pairLinear_zero (B : Form V 2) (x : V) : pairLinear B x=0 ↔ x∈radical B := by
  constructor
  · intro h
    apply AlternatingMap.ext
    intro v
    have hh : pair B x (v 0)=0 := (pairLinear_apply B x (v 0)).symm.trans (LinearMap.congr_fun h (v 0))
    have ht : (fun _ : Fin 1 => v 0)=v := by funext i; fin_cases i; rfl
    change (B.curryLeft x) (fun _ => v 0)=0 at hh
    rwa [ht] at hh
  · intro h
    ext y
    rw [pairLinear_apply]
    exact DFunLike.congr_fun h (fun _ => y)

omit [Module 𝔽 V] in
private theorem sign_expect_linear (L : V →+ 𝔽) :
    (𝔼 x, Walsh.sign (L x)) = if L=0 then 1 else 0 := by
  by_cases h : L=0
  · simp [h,Walsh.sign]
  · obtain ⟨u,hu⟩ : ∃ u, L u=1 := by
      by_contra! hn
      exact h (AddMonoidHom.ext fun x => ((show ∀ b : 𝔽,b=0 ∨ b=1 by decide) _).resolve_right (hn x))
    have he := Fintype.expect_equiv (Equiv.addRight u) (fun x => Walsh.sign (L (x+u))) (fun x => Walsh.sign (L x))
      (fun _ => rfl)
    simp only [map_add,Walsh.sign_add,hu, ← Finset.expect_mul] at he
    rw [show Walsh.sign 1=(-1:ℚ) by decide] at he
    rw [ite_eq_right (fun hh => h hh)]
    linarith

theorem mean_pair (B : Form V 2) (x : V) :
    (𝔼 y, Walsh.sign (pair B x y)) = TwoPoint.bit (x∈radical B) := by
  have h := sign_expect_linear (pairLinear B x).toAddMonoidHom
  change (𝔼 y, Walsh.sign (pairLinear B x y)) = _ at h
  simp only [pairLinear_apply] at h
  have hz : (pairLinear B x).toAddMonoidHom=0 ↔ x∈radical B := by
    rw [← pairLinear_zero]; exact ⟨fun h => LinearMap.ext (fun y => DFunLike.congr_fun h y),fun h => by rw [h]; rfl⟩
  simpa only [hz,TwoPoint.bit] using h

theorem radical_fraction (K : Submodule 𝔽 V) : uniformFraction (fun x => x∈K) = dyadic (codim K) := by
  have ho := outside_subspace_fraction K
  have h : uniformFraction (fun x => x∈K) + uniformFraction (fun x => x∉K)=1 := by
    simp only [TwoPoint.fraction_eq_expect,← Finset.expect_add_distrib]
    have h' (x : V) : TwoPoint.bit (x∈K)+TwoPoint.bit (x∉K)=1 := by
      by_cases hx : x∈K <;> simp [TwoPoint.bit,hx]
    simp only [h',Fintype.expect_const]
  linarith

omit [Fintype V] in
theorem polar_eval {q : V → 𝔽} (hq : HasDegreeLE 2 q) (x y : V) :
    pair (bitForm hq) x y = q (x+y)-q x-q y+q 0 := by
  unfold pair; rw [bitForm_apply]
  have hl : List.ofFn (Fin.cons x (fun _ : Fin 1 => y))=[x,y] := by
    rw [List.ofFn_cons,List.ofFn_succ]; rfl
  rw [hl]
  simp only [cubeDiff,diff,zero_add]
  rw [add_comm y x]; abel

private def tuples : (Fin 2 → V) ≃ V × V where
  toFun v := (v 0,v 1)
  invFun v := Fin.cons v.1 (fun _ => v.2)
  left_inv := by intro v; funext i; fin_cases i <;> rfl
  right_inv := by intro v; rfl

theorem quadratic_cubeBias {q : V → 𝔽} (hq : HasDegreeLE 2 q) :
    cubeBias 2 q = dyadic (codim (radical (bitForm hq))) := by
  rw [cubeBias_expect]
  have he : (𝔼 v : Fin 2 → V, Walsh.sign (cubeDiff (List.ofFn v) q 0)) =
      𝔼 v : V×V, Walsh.sign (pair (bitForm hq) v.1 v.2) := by
    apply Fintype.expect_equiv tuples
    intro v
    rw [← bitForm_apply hq v]
    congr 2
    funext i; fin_cases i <;> rfl
  rw [he,← Finset.univ_product_univ,Finset.expect_product]
  simp only [mean_pair,← TwoPoint.fraction_eq_expect,radical_fraction]

omit [Module 𝔽 V] in
private theorem pair_shift (f : V → V → ℚ) :
    (𝔼 a, 𝔼 x, f a x) = 𝔼 a, 𝔼 x, f x (a+x) := by
  calc
    _ = 𝔼 a, 𝔼 x, f a (x+a) := by
      apply Finset.expect_congr rfl
      intro a _
      symm; apply Fintype.expect_equiv (Equiv.addRight a); intro x; rfl
    _ = _ := Finset.expect_comm _ _ _

private theorem gauss_square {q : V → 𝔽} (hq : HasDegreeLE 2 q) (hz : q 0=0) :
    (signMean q)^2 = 𝔼 a, Walsh.sign (q a)*TwoPoint.bit (a∈radical (bitForm hq)) := by
  let B := bitForm hq
  have h (a x : V) : Walsh.sign (q x)*Walsh.sign (q (a+x)) = Walsh.sign (q a)*Walsh.sign (pair B a x) := by
    rw [← Walsh.sign_add,← Walsh.sign_add,polar_eval hq,hz,add_zero]
    congr 1
    calc
      _ = q (a+x) - q x := by rw [SmallSupport.sub_bitSpace,add_comm]
      _ = _ := by abel
  rw [pow_two,signMean,Finset.expect_mul_expect,pair_shift]
  simp only [h,← Finset.mul_expect,mean_pair]
  rfl

/-- The square of a quadratic sign mean is at most the mass of the polar
radical. This form includes arbitrary linear terms on radical variables. -/
theorem gauss_square_le {q : V → 𝔽} (hq : HasDegreeLE 2 q) (hz : q 0=0) :
    (signMean q)^2 ≤ dyadic (codim (radical (bitForm hq))) := by
  let B := bitForm hq
  rw [gauss_square hq hz]
  rw [← radical_fraction,TwoPoint.fraction_eq_expect]
  apply Finset.expect_le_expect
  intro a _
  change Walsh.sign (q a)*TwoPoint.bit (a∈radical B) ≤ TwoPoint.bit (a∈radical B)
  by_cases hm : a∈radical B <;> by_cases hv : q a=0 <;> simp [TwoPoint.bit,hm,Walsh.sign,hv]

/-- The exact quadratic Gauss formula, allowing a nonzero linear
restriction on the radical. -/
theorem gauss_dichotomy {q : V → 𝔽} (hq : HasDegreeLE 2 q) (hz : q 0=0) :
    signMean q=0 ∨ (signMean q)^2=dyadic (codim (radical (bitForm hq))) := by
  let B := bitForm hq
  by_cases h : ∀ a∈radical B, q a=0
  · right
    rw [gauss_square hq hz,← radical_fraction,TwoPoint.fraction_eq_expect]
    apply Finset.expect_congr rfl
    intro a _
    change Walsh.sign (q a) * TwoPoint.bit (a∈radical B)=TwoPoint.bit (a∈radical B)
    by_cases ha : a∈radical B
    · simp [TwoPoint.bit,ha,h a ha,Walsh.sign]
    · simp [TwoPoint.bit,ha]
  · left
    obtain ⟨a,ha,hqA⟩ : ∃ a∈radical B, q a≠0 := by simpa using h
    have hv (x : V) : q (x+a)=q x+q a := by
      have h₁ := polar_eval hq a x
      have h₂ : pair B a x=0 := DFunLike.congr_fun (mem_radical.mp ha) (fun _ => x)
      rw [h₂,hz,add_zero,add_comm a x] at h₁
      exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp h₁.symm)
    have he := Fintype.expect_equiv (Equiv.addRight a) (fun x => Walsh.sign (q (x+a))) (fun x => Walsh.sign (q x))
      (fun _ => rfl)
    simp only [hv,Walsh.sign_add,← Finset.expect_mul] at he
    rw [show Walsh.sign (q a)= -1 by simp [Walsh.sign,hqA]] at he
    unfold signMean; linarith

end AffineEvenCounts.BasicCubic
