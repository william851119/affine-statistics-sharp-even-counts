module

public import CubicRobust

/-! A direction in the radical of the cubic top either permits descent
modulo a linear summand or cuts the signed two-direction average by four. -/

@[expose] public section
namespace AffineEvenCounts.CubicDescent
open scoped BigOperators Classical
open ClassicalPhases CubicRows CubicEight
local notation "𝔽" => ZMod 2
variable {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]

noncomputable def coordinates (π : V →ₗ[𝔽] W) (s : W →ₗ[𝔽] V)
    (hs : ∀ b, π (s b)=b) : V ≃ₗ[𝔽] W×π.ker where
  toFun x := (π x, ⟨x-s (π x), by simp [LinearMap.mem_ker,hs]⟩)
  invFun w := w.2.val+s w.1
  left_inv _ := sub_add_cancel _ _
  right_inv := by rintro ⟨i,z⟩; ext <;> simp [show π z.val=0 from z.property,hs]
  map_add' x y := by ext <;> simp [map_add]; abel
  map_smul' b x := by ext <;> simp [map_smul,smul_sub]

theorem correlation_equiv [Fintype V] [Fintype W] (e : W ≃ₗ[𝔽] V) (f g h : V → 𝔽) :
    correlation (fun x => f (e x)) (fun x => g (e x)) (fun x => h (e x)) = correlation f g h := by
  unfold correlation
  apply Fintype.expect_equiv e.toEquiv; intro x
  apply Fintype.expect_equiv e.toEquiv; intro y
  simp

private theorem prod_expect {X Y : Type*} [Fintype X] [Fintype Y] (F : X×Y → ℚ) :
    (𝔼 v,F v)=𝔼 x, 𝔼 y,F (x,y) := by rw [← Finset.univ_product_univ,Finset.expect_product]

/-- A linear quotient map preserves uniform correlation. -/
theorem correlation_pullback [Fintype V] [Fintype W] (π : V →ₗ[𝔽] W) (hπ : Function.Surjective π)
    (f g h : W → 𝔽) : correlation (f∘π) (g∘π) (h∘π) = correlation f g h := by
  obtain ⟨s,hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  let e := coordinates π s (fun b => LinearMap.congr_fun hs b)
  rw [← correlation_equiv e.symm]
  have he (v : W×π.ker) : π (e.symm v)=v.1 := by
    change π (v.2.val+s v.1)=v.1
    rw [map_add,show π v.2.val=0 from v.2.property,zero_add,show π (s v.1)=v.1 from LinearMap.congr_fun hs _]
  unfold correlation
  simp_rw [Function.comp_apply,he,prod_expect (X := W) (Y := π.ker)]
  simp

theorem correlation_add_linear [Fintype V] (f : V → 𝔽) (l : V →ₗ[𝔽] 𝔽) :
    correlation (fun x => f x+l x) (fun x => f x+l x) (fun x => f x+l x) = correlation f f f := by
  unfold correlation
  have e (x y : V) : f x+l x+(f y+l y)+(f (x+y)+l (x+y)) = f x+f y+f (x+y) := by
    rw [map_add]
    calc
      _ = f x+f y+f (x+y)+((l x+l x)+(l y+l y)) := by abel
      _ = _ := by simp only [TopForm.binary_add_self,add_zero]
  simp only [e]

theorem signed_lower [Fintype V] {f : V → 𝔽} (hf : HasDegreeLE 3 f) (h0 : f 0=0) :
    -5/16 ≤ correlation f f f := by
  rw [corr_parity,← hitFraction_two h0]
  linarith [ClassicalCubic.binary_two_le hf]

theorem cancel_direction [Fintype V] (f : V → 𝔽) (a : V) (l : V →ₗ[𝔽] 𝔽) (b : 𝔽)
    (hn : l≠0) (h : ∀ x, f (x+a)=f x+l x+b) :
    correlation f f f = correlation (fun x : l.ker => f x.val) (fun x : l.ker => f x.val)
      (fun x : l.ker => f x.val)/4 := by
  have ha : l a=0 := by
    have h₀ := h 0
    have h₁ := h a
    simp only [zero_add,map_zero,add_zero] at h₀
    rw [TopForm.binary_add_self,h₀] at h₁
    exact (show ∀ n t s : 𝔽, n=n+s+t+s → t=0 by decide) _ _ _ h₁
  have hl := surjective_of_ne_zero_of_finrank_eq_one (K := 𝔽) (by simp) hn
  obtain ⟨s,hs⟩ := l.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hl)
  let e := coordinates l s (fun z => LinearMap.congr_fun hs z)
  let F := fun (i : 𝔽) (x : l.ker) => f (x.val+s i)
  let A : l.ker := ⟨a,ha⟩
  have hslope (i : 𝔽) (x : l.ker) : F i (x+A)=F i x+i+b := by
    change f (x.val+a+s i)=f (x.val+s i)+i+b
    rw [add_right_comm,h,map_add,show l x.val=0 from x.property,
      show l (s i)=i from LinearMap.congr_fun hs i,zero_add]
  have vanish := corr_mixed_zero (f := F 0) (g := F 1) (a := A) (b := b)
    (fun x => by simpa using hslope 0 x) (fun x => by rw [hslope]; abel)
  have v₂ : correlation (F 1) (F 0) (F 1)=0 := (corr_symm ..).trans vanish
  have v₃ : correlation (F 1) (F 1) (F 0)=0 := (corr_cycle ..).trans v₂
  have spl : correlation f f f = 𝔼 i, 𝔼 j, correlation (F i) (F j) (F (i+j)) := by
    rw [← correlation_equiv e.symm f f f]
    unfold correlation
    simp_rw [prod_expect (X := 𝔽) (Y := l.ker)]
    apply Finset.expect_congr rfl; intro i _
    rw [Finset.expect_comm]
    rfl
  have two (g : 𝔽 → ℚ) : (𝔼 z,g z)=(g 0+g 1)/2 := by
    rw [Fintype.expect_eq_sum_div_card,ZMod.card,show (Finset.univ : Finset 𝔽)={0,1} by decide]
    simp
  rw [spl]
  simp only [two,zero_add,add_zero,TopForm.binary_add_self,vanish,v₂,v₃]
  have hz : F 0 = fun x : l.ker => f x.val := by funext x; simp [F]
  rw [hz]; ring

theorem cancel_lower [Fintype V] {f : V → 𝔽} (hf : HasDegreeLE 3 f) (h0 : f 0=0)
    (a : V) (l : V →ₗ[𝔽] 𝔽) (b : 𝔽) (hn : l≠0) (h : ∀ x, f (x+a)=f x+l x+b) :
    -5/64 ≤ correlation f f f := by
  rw [cancel_direction f a l b hn h]
  have hh := signed_lower (SmallSupport.degree_comp hf l.ker.subtype.toAddMonoidHom)
    (by simpa using h0)
  change -5/16 ≤ correlation (fun x : l.ker => f x.val) (fun x : l.ker => f x.val)
    (fun x : l.ker => f x.val) at hh
  linarith

/-- Modulo an ambient linear function, a cubic descends through any
quotient whose kernel is in its top radical, unless its signed average
already satisfies the stronger cancellation bound. -/
theorem cancel_or_descend [Fintype V] {f : V → 𝔽} (hf : HasDegreeLE 3 f) (h0 : f 0=0)
    (π : V →ₗ[𝔽] W) (hπ : Function.Surjective π)
    (hker : π.ker ≤ AlternatingForms.radical (bitForm hf)) :
    -5/64 ≤ correlation f f f ∨
      ∃ (g : W → 𝔽) (l : V →ₗ[𝔽] 𝔽), HasDegreeLE 3 g ∧ g 0=0 ∧ ∀ x, f x=g (π x)+l x := by
  classical
  by_cases hlow : -5/64 ≤ correlation f f f
  · exact Or.inl hlow
  right
  have linearShift (a : π.ker) (x : V) : f (x+a.val)=f x+f a.val := by
    have hr := AlternatingForms.mem_radical.mp (hker a.property)
    rw [bitForm_curry,bitForm_zero_iff] at hr
    let l := SmallSupport.linearPart (diff a.val f) hr
    have he (v : V) : f (v+a.val)=f v+l v+f a.val := by
      change _ = f v+(diff a.val f v-diff a.val f 0)+f a.val
      simp only [diff,zero_add,h0,sub_zero]; abel
    have hz : l=0 := by
      by_contra hn
      exact hlow (cancel_lower hf h0 a.val l _ hn he)
    simpa [hz] using he x
  obtain ⟨s,hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  let e := coordinates π s (fun b => LinearMap.congr_fun hs b)
  let lH : π.ker →ₗ[𝔽] 𝔽 := {
    toFun := fun a => f a.val
    map_add' := fun x y => linearShift y x.val
    map_smul' := by intro b x
                    rcases (show ∀ b : 𝔽, b=0 ∨ b=1 by decide) b with rfl|rfl <;> simp [h0] }
  let l := lH.comp ((LinearMap.snd 𝔽 W π.ker).comp e.toLinearMap)
  refine ⟨fun y => f (s y),l,hf.compHom s.toAddMonoidHom,by simp [h0],?_⟩
  intro x
  have hh := linearShift (e x).2 (s (π x))
  have he : s (π x)+(e x).2.val = x := by change s (π x)+(x-s (π x))=x; abel
  rw [he] at hh
  exact hh

end AffineEvenCounts.CubicDescent
