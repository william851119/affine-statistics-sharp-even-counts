module

public import NonclassicalReduction
public import TwoPoint
public import RankOneTop
public import ValuationOneEstimates
import Mathlib.Tactic.Linarith

/-! Conditioning complementary polarizations on a hyperplane selector.
After fixing an outside argument, its normalized derivative is periodic in
that argument plus the complementary direction. -/

@[expose] public section
open scoped BigOperators Classical
namespace AffineEvenCounts.ValuationOne.ComplementaryRows
local notation "𝔽" => ZMod 2
local notation "𝕋" => TopForm.Circle
variable {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]

omit [Module 𝔽 V] [Module 𝔽 W] in
theorem cube_precomp {T : Type*} [AddCommGroup T] (P : V → T) (φ : W →+ V) (s : List W) (x : W) :
    cubeDiff (s.map φ) P (φ x) = cubeDiff s (fun z => P (φ z)) x := by
  induction s generalizing P with
  | nil => rfl
  | cons a s ih =>
    simp only [List.map_cons, cubeDiff]
    rw [ih]
    congr 2
    funext z; simp [diff]

omit [Module 𝔽 V] in
private theorem cube_congr_period {k : ℕ} (Q : V → 𝕋) {v : V} (hp : ∀ x, Q (x+v)=Q x)
    (a b : Fin k → V) (he : ∀ i, b i=a i ∨ b i=a i+v) :
    cubeDiff (List.ofFn b) Q = cubeDiff (List.ofFn a) Q := by
  induction k generalizing Q with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, cubeDiff]
    have hhead : diff (b 0) Q = diff (a 0) Q := by
      rcases he 0 with h|h
      · rw [h]
      · funext x
        rw [h]
        simp only [diff, ← add_assoc x (a 0) v, hp]
    rw [hhead]
    exact ih _ (fun x => by simp [diff,add_right_comm x v, hp]) _ _ (fun i => he i.succ)

theorem normalized_periodic {P : V → 𝕋} {e : V} (he : ∀ x, P (x+e)=P e-P x) (a x : V) :
    Complementarity.normalizedDerivative P a (x+(a+e)) = Complementarity.normalizedDerivative P a x := by
  have h₁ : x+(a+e)+a=x+e := by
    rw [show x+(a+e)+a=(x+e)+(a+a) by abel, TopForm.binary_add_self, add_zero]
  rw [Complementarity.normalizedDerivative, h₁, ←add_assoc, he, he, Complementarity.normalizedDerivative]
  abel

private def splitEquiv (L : V →ₗ[𝔽] 𝔽) (u : V) (hu : L u=1) : V ≃ 𝔽 × L.ker where
  toFun x := (L x,⟨x-L x • u,by simp [LinearMap.mem_ker,hu]⟩)
  invFun v := v.2.val + v.1 • u
  left_inv x := sub_add_cancel _ _
  right_inv v := by
    ext
    · simp [hu, show L v.2.val=0 from v.2.property]
    · simp [hu, show L v.2.val=0 from v.2.property]

private def rowEquiv (L : V →ₗ[𝔽] 𝔽) (u : V) (hu : L u=1) (k : ℕ) :
    (Fin k → V) ≃ Point k × (Fin k → L.ker) :=
  (Equiv.arrowCongr (Equiv.refl (Fin k)) (splitEquiv L u hu)).trans (Equiv.arrowProdEquivProdArrow ..)

noncomputable def rowMean [Fintype V] {k : ℕ} (L : V →ₗ[𝔽] 𝔽) (u : V)
    (P : V → 𝕋) (b : Point k) : ℚ :=
  𝔼 y : Fin k → L.ker, TwoPoint.bit (cubeDiff (List.ofFn (fun i => (y i).val + b i • u)) P 0=half)

theorem average_rows [Fintype V] {k : ℕ} (L : V →ₗ[𝔽] 𝔽) (u : V) (hu : L u=1) (P : V → 𝕋) :
    halfProbability k P = 𝔼 b : Point k, rowMean L u P b := by
  rw [halfProbability, TwoPoint.fraction_eq_expect]
  calc
    _ = 𝔼 z : Point k × (Fin k → L.ker), TwoPoint.bit
        (cubeDiff (List.ofFn (fun i => (z.2 i).val + z.1 i • u)) P 0 = half) := by
      apply Fintype.expect_equiv (rowEquiv L u hu k)
      intro a
      change _ = TwoPoint.bit (cubeDiff (List.ofFn (fun i => (a i-L (a i) • u)+L (a i) • u)) P 0 = half)
      simp
    _ = _ := by unfold rowMean; rw [← Finset.univ_product_univ, Finset.expect_product]

theorem zero_row [Fintype V] (k : ℕ) (L : V →ₗ[𝔽] 𝔽) (u : V) (P : V → 𝕋) :
    rowMean L u P (0 : Point k) = halfProbability k (fun x : L.ker => P x.val) := by
  rw [halfProbability,TwoPoint.fraction_eq_expect]
  unfold rowMean
  apply Finset.expect_congr rfl
  intro y _
  simp only [Pi.zero_apply,zero_smul,add_zero]
  have hh := cube_precomp P L.ker.subtype.toAddMonoidHom (List.ofFn y) 0
  simpa [List.map_ofFn, Function.comp_def] using congrArg (fun x => TwoPoint.bit (x=half)) hh

theorem permute_row [Fintype V] {k : ℕ} (L : V →ₗ[𝔽] 𝔽) (u : V) (P : V → 𝕋)
    (b : Point k) (σ : Equiv.Perm (Fin k)) : rowMean L u P (b ∘ σ) = rowMean L u P b := by
  unfold rowMean
  apply Fintype.expect_equiv (Equiv.arrowCongr σ (Equiv.refl L.ker))
  intro y
  change TwoPoint.bit _ = TwoPoint.bit
    (cubeDiff (List.ofFn (fun i => (y (σ.symm i)).val+b i • u)) P 0=half)
  let v := fun i => (y (σ.symm i)).val + b i • u
  have hh := TopForm.cubeDiff_perm (σ.ofFn_comp_perm v) P
  simpa [v, Function.comp_def] using congrArg (fun Q : V → 𝕋 => TwoPoint.bit (Q 0=half)) hh

private theorem tuple_expect_succ {X : Type*} [Fintype X] {k : ℕ} (f : (Fin (k+1) → X) → ℚ) :
    (𝔼 y, f y) = 𝔼 z, 𝔼 y, f (Fin.cons z y) := by
  calc
    _ = 𝔼 p : X × (Fin k → X), f (Fin.cons p.1 p.2) := by
      apply Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (k+1) => X)).symm
      intro a
      change f a = f (Fin.cons (a 0) (Fin.tail a))
      rw [Fin.cons_self_tail]
    _ = _ := by rw [← Finset.univ_product_univ, Finset.expect_product]

noncomputable def pivotMean [Fintype V] (k : ℕ) (L : V →ₗ[𝔽] 𝔽) (u : V) (P : V → 𝕋) : ℚ :=
  𝔼 y : L.ker, halfProbability k (fun w : L.ker => Complementarity.normalizedDerivative P (y.val+u) w.val)

private theorem first_row [Fintype V] {k : ℕ} (L : V →ₗ[𝔽] 𝔽) (u : V) (P : V → 𝕋)
    {e : V} (he : e ∈ L.ker) (hPe : ∀ x, P (x+e)=P e-P x)
    (b : Point (k+2)) (hb : b 0=1) : rowMean L u P b = pivotMean (k+1) L u P := by
  unfold rowMean pivotMean
  rw [tuple_expect_succ]
  apply Finset.expect_congr rfl
  intro y _
  let a := y.val+u
  let Q := Complementarity.normalizedDerivative P a
  let e' : L.ker := ⟨e,he⟩
  let h : Fin (k+1) → L.ker := fun i => b i.succ • (y+e')
  rw [halfProbability,TwoPoint.fraction_eq_expect]
  apply Fintype.expect_equiv (Equiv.addRight h)
  intro p
  change TwoPoint.bit
    (cubeDiff (List.ofFn (fun i => ((Fin.cons y p : Fin (k+2) → L.ker) i).val+b i • u)) P 0 = half) =
    TwoPoint.bit (cubeDiff (List.ofFn (p+h)) (fun w : L.ker => Q w.val) 0=half)
  congr 2
  rw [List.ofFn_succ, Fin.cons_zero, hb, one_smul, cubeDiff]
  simp only [Fin.cons_succ]
  let w : Fin (k+1) → V := fun i => (p i).val + b i.succ • u
  let z : Fin (k+1) → V := fun i => ((p+h) i).val
  have hconst : cubeDiff (List.ofFn w) (diff a P) = cubeDiff (List.ofFn w) Q := by
    change _ = cubeDiff _ (fun x => diff a P x-P a)
    rw [List.ofFn_succ, cubeDiff_sub_const]
  have hvec (i : Fin (k+1)) : z i=w i ∨ z i=w i+(a+e) := by
    rcases (show ∀ x : 𝔽, x=0 ∨ x=1 by decide) (b i.succ) with hv | hv
    · left; simp [z,w,h,hv]
    · right
      simp only [z,w,h,hv,one_smul,Pi.add_apply,Submodule.coe_add,a]
      change (p i).val+(y.val+e)=(p i).val+u+(y.val+u+e)
      rw [show (p i).val+u+(y.val+u+e)=(p i).val+(y.val+e)+(u+u) by abel,
        TopForm.binary_add_self,add_zero]
  have hp := cube_congr_period Q (normalized_periodic hPe a) w z hvec
  have hmap := cube_precomp Q L.ker.subtype.toAddMonoidHom (List.ofFn (p+h)) 0
  change cubeDiff (List.ofFn w) (diff a P) 0 = _
  rw [hconst, ← hp]
  simpa [z,List.map_ofFn,Function.comp_def] using hmap

theorem nonzero_row [Fintype V] {k : ℕ} (L : V →ₗ[𝔽] 𝔽) (u : V) (P : V → 𝕋)
    {e : V} (he : e ∈ L.ker) (hPe : ∀ x, P (x+e)=P e-P x)
    {b : Point (k+2)} (hb : b≠0) : rowMean L u P b = pivotMean (k+1) L u P := by
  obtain ⟨i,hi⟩ : ∃ i, b i=1 := by
    by_contra! h
    exact hb (funext fun i => ((show ∀ z : 𝔽, z=0 ∨ z=1 by decide) (b i)).resolve_right (h i))
  rw [←permute_row L u P b (Equiv.swap 0 i)]
  exact first_row L u P he hPe _ (by simp [hi])

/-- Exact decomposition into the zero row and the common nonzero-row mean. -/
theorem factor_rows [Fintype V] {k : ℕ} (L : V →ₗ[𝔽] 𝔽) (u : V) (hu : L u=1)
    (P : V → 𝕋) {e : V} (he : e ∈ L.ker) (hPe : ∀ x, P (x+e)=P e-P x) :
    halfProbability (k+2) P =
      dyadic (k+2)*halfProbability (k+2) (fun w : L.ker => P w.val) +
        (1-dyadic (k+2))*pivotMean (k+1) L u P := by
  let zeroMean := halfProbability (k+2) (fun w : L.ker => P w.val)
  let other := pivotMean (k+1) L u P
  have h (b : Point (k+2)) : rowMean L u P b = other + (zeroMean-other)*TwoPoint.bit (b=0) := by
    by_cases hb : b=0
    · subst b; rw [zero_row]; simp [zeroMean,TwoPoint.bit]
    · rw [nonzero_row L u P he hPe hb]; simp [other,TwoPoint.bit,hb]
  rw [average_rows L u hu]
  simp_rw [h, Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
  have hzero : (𝔼 b : Point (k+2), TwoPoint.bit (b=0)) = dyadic (k+2) := by
    rw [Fintype.expect_eq_sum_div_card]
    have hsum : (∑ b : Point (k+2), TwoPoint.bit (b=0))=1 := by
      rw [Finset.sum_eq_single (0 : Point (k+2))]
      · simp [TwoPoint.bit]
      · intro b _ hb; simp [TwoPoint.bit,hb]
      · simp
    rw [hsum]
    simp [Point,Fintype.card_pi,ZMod.card,dyadic]
  rw [hzero]
  change other + (zeroMean-other)*dyadic (k+2) = dyadic (k+2)*zeroMean + (1-dyadic (k+2))*other
  ring

end AffineEvenCounts.ValuationOne.ComplementaryRows
