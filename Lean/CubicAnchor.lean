module

public import CommonCubic
public import CubicNormalRows

/-! Exact cancellation after a direction whose first difference is
constant on each fiber of a quotient. -/

@[expose] public section
namespace AffineEvenCounts.CubicAnchor
open scoped BigOperators Classical
open CubicEight CommonCubic
local notation "𝔽" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module 𝔽 U] [Fintype U]
  [AddCommGroup V] [Module 𝔽 V] [Fintype V]

omit [Module 𝔽 V] in
theorem translate (f g h : V → 𝔽) (a b : V) :
    correlation (fun x => f (x+a)) (fun y => g (y+b)) (fun z => h (z+(a+b))) =
      correlation f g h := by
  rw [correlation_pair,correlation_pair]
  apply Fintype.expect_equiv (Equiv.addRight (a,b))
  intro w
  change Walsh.sign (f (w.1+a)+g (w.2+b)+h ((w.1+w.2)+(a+b))) =
    Walsh.sign (f (w.1+a)+g (w.2+b)+h ((w.1+a)+(w.2+b)))
  congr 3
  abel

omit [Module 𝔽 V] in
private theorem zero_of_shift (f g h : V → 𝔽) (b c : 𝔽) (a : V)
    (hb : ∀ x, f (x+a)=f x+b) (hc : ∀ x,h (x+a)=h x+c) (hne : b≠c) :
    correlation f g h=0 := by
  have t := translate f g h a 0
  simp only [add_zero,hb,hc] at t
  have he (x y : V) : (f x+b)+g y+(h (x+y)+c)=1+(f x+g y+h (x+y)) := by
    have e := (show ∀ b c : 𝔽,b≠c → b+c=1 by decide) b c hne
    rw [← e]; abel
  unfold correlation at t
  simp only [he,Walsh.sign_add 1,show Walsh.sign (1:𝔽)= -1 by decide,neg_one_mul,
    Finset.expect_neg_distrib] at t
  change -correlation f g h=correlation f g h at t
  linarith

omit [Module 𝔽 U] [Fintype U] [Module 𝔽 V] in
theorem surviving_rows (F : U → V → 𝔽) (q : U → 𝔽) (a : V)
    (hs : ∀ i x,F i (x+a)=F i x+q i) (i j : U) :
    correlation (F i) (F j) (F (i+j)) =
      if q i=q j ∧ q j=q (i+j) then correlation (F i) (F j) (F (i+j)) else 0 := by
  split_ifs with H
  · rfl
  · by_cases hi : q i=q (i+j)
    · have hj : q j≠q (i+j) := fun h => H ⟨hi.trans h.symm,h⟩
      rw [CubicRows.corr_symm]
      exact zero_of_shift _ _ _ _ _ _ (hs j) (hs (i+j)) hj
    · exact zero_of_shift _ _ _ _ _ _ (hs i) (hs (i+j)) hi

omit [Module 𝔽 U] in
theorem survival_probability (q : U → 𝔽) :
    (𝔼 i, 𝔼 j, TwoPoint.bit (q i=q j ∧ q j=q (i+j)))=(1+3*(bias q)^2)/4 := by
  have indicator : ∀ i j k : 𝔽, TwoPoint.bit (i=j ∧ j=k)=
      (1+Walsh.sign i*Walsh.sign j+Walsh.sign j*Walsh.sign k+Walsh.sign i*Walsh.sign k)/4 := by
    intro i j k
    have bits : ∀ b : 𝔽, b=0 ∨ b=1 := by decide
    rcases bits i with rfl|rfl <;> rcases bits j with rfl|rfl <;>
      rcases bits k with rfl|rfl <;> norm_num [Walsh.sign,TwoPoint.bit]
  have shift (u : U) : (𝔼 x,Walsh.sign (q (u+x)))=bias q := by
    exact Fintype.expect_equiv (Equiv.addLeft u) _ _ (fun _ => rfl)
  have swap : (𝔼 i, 𝔼 j,Walsh.sign (q j)*Walsh.sign (q (i+j))) =
      𝔼 i, 𝔼 j, Walsh.sign (q i)*Walsh.sign (q (i+j)) := by
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl; intro i _
    apply Finset.expect_congr rfl; intro j _
    rw [add_comm j i]
  simp_rw [indicator,div_eq_mul_inv,← Finset.expect_mul, Finset.expect_add_distrib,Fintype.expect_const]
  rw [swap]
  simp_rw [← Finset.mul_expect,shift]
  change _ = _
  simp only [← Finset.expect_mul]
  change (1+bias q*bias q+bias q*bias q+bias q*bias q)*4⁻¹=_
  ring

omit [Module 𝔽 U] [Module 𝔽 V] in
theorem anchored_lower (F : U → V → 𝔽) (q : U → 𝔽) (a : V)
    (hs : ∀ i x,F i (x+a)=F i x+q i) (b : ℚ)
    (hh : ∀ i j, q i=q j → q j=q (i+j) → b≤correlation (F i) (F j) (F (i+j))) :
    b*((1+3*(bias q)^2)/4) ≤ correlation (fun w : U×V => F w.1 w.2)
      (fun w => F w.1 w.2) (fun w => F w.1 w.2) := by
  have hp (A : U×V → ℚ) : (𝔼 v,A v)=𝔼 i, 𝔼 x,A (i,x) := by
    rw [← Finset.univ_product_univ,Finset.expect_product]
  have spl : correlation (fun w : U×V => F w.1 w.2) (fun w => F w.1 w.2) (fun w => F w.1 w.2)=
      𝔼 i, 𝔼 j,correlation (F i) (F j) (F (i+j)) := by
    unfold correlation
    simp_rw [hp]
    apply Finset.expect_congr rfl; intro i _
    rw [Finset.expect_comm]; rfl
  rw [spl,← survival_probability q,Finset.mul_expect]
  apply Finset.expect_le_expect; intro i _
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect; intro j _
  rw [surviving_rows F q a hs i j]
  split_ifs with h
  · simpa [TwoPoint.bit,h] using hh i j h.1 h.2
  · simp [TwoPoint.bit,h]

omit [Module 𝔽 U] in
/-- The cubic-core branch of (45). -/
theorem rank_four_cubic_core (f : U×V → 𝔽) (hf : HasDegreeLE 3 f)
    (q : U → 𝔽) (a : V) (hs : ∀ i x,f (i,x+a)=f (i,x)+q i)
    (hb : (bias q)^2=1/16) (hn : ¬HasDegreeLE 2 (fun z => f (0,z))) :
    -133/1024≤correlation f f f := by
  let F := fun (i : U) (z : V) => f (i,z)
  have deg (i : U) : HasDegreeLE 3 (F i) := by
    simpa [F] using (hf.translate (i,0)).compHom (AddMonoidHom.inr U V)
  have delta (i j : U) : HasDegreeLE 2 (fun z => F j z-F i z) := by
    simpa [F,diff] using ((hf (j-i,0)).translate (i,0)).compHom (AddMonoidHom.inr U V)
  have nonzero (i : U) : ¬HasDegreeLE 2 (F i) := by
    intro h
    exact hn (by simpa [F] using (delta i 0).add h)
  have hl := anchored_lower F q a hs (-(7/16)) (fun i j _ _ => (abs_le.mp
    (nonzero_top (deg i) (nonzero i) (delta i j) (delta i (i+j)))).1)
  rw [hb] at hl
  convert hl using 1; norm_num

end AffineEvenCounts.CubicAnchor
