module

public import ClassicalCubic
import Mathlib.Tactic.IntervalCases

/-! Mixed correlations of three odd Boolean functions on a three-space. -/

@[expose] public section
namespace AffineEvenCounts.CubicEight
open scoped BigOperators Classical
local notation "𝔽" => ZMod 2
abbrev E := Point 3

def oddTable (f : E → 𝔽) : Prop := ∑ x, f x = 1

noncomputable def bias {X : Type*} [Fintype X] (f : X → 𝔽) : ℚ := 𝔼 x, Walsh.sign (f x)

noncomputable def correlation {V : Type*} [AddCommGroup V] [Fintype V] (f g h : V → 𝔽) : ℚ :=
  𝔼 x, 𝔼 y, Walsh.sign (f x+g y+h (x+y))

private theorem bs (x : 𝔽) : x=0 ∨ x=1 := (show ∀ x : 𝔽, x=0 ∨ x=1 by decide) x
private theorem card_e : Fintype.card E = 8 := by simp [E,Point,Fintype.card_pi,ZMod.card]

theorem bias_density {X : Type*} [AddCommGroup X] [Fintype X] (f : X → 𝔽) :
    bias f = 1-2*ClassicalTwoPoint.density f := by
  rw [ClassicalTwoPoint.density,TwoPoint.fraction_eq_expect]
  have he (x : X) : Walsh.sign (f x) = 1-2*TwoPoint.bit (f x≠0) := by
    rcases bs (f x) with h|h <;> norm_num [h,Walsh.sign,TwoPoint.bit]
  simp only [bias,he,Finset.expect_sub_distrib, ← Finset.mul_expect,Fintype.expect_const]

private theorem bias_e (f : E → 𝔽) : bias f = 1-(supportPoints f).card/4 := by
  rw [bias_density,ClassicalCubic.density_support,card_e]; ring

private theorem twist_odd {f : E → 𝔽} (hf : oddTable f) (l : Walsh.Dual E) (b : 𝔽) :
    oddTable (fun x => f x + l x + b) := by
  have hz : (∑ x : E, x) = 0 := by decide +kernel
  have hc : (8:ℕ) • b = 0 := (show ∀ z : 𝔽, (8:ℕ) • z = 0 by decide) b
  unfold oddTable at *
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hf, ← map_sum, hz, map_zero,
    Finset.sum_const, Finset.card_univ,card_e,hc,add_zero,add_zero]

private theorem weight_odd {f : E → 𝔽} (hf : oddTable f) :
    (supportPoints f).card=1 ∨ (supportPoints f).card=3 ∨ (supportPoints f).card=5 ∨ (supportPoints f).card=7 := by
  have hcard := (supportPoints f).card_le_univ
  rw [card_e] at hcard
  have hcast : ((supportPoints f).card:𝔽)=1 := (SmallSupport.summedBits f).symm.trans hf
  exact (show ∀ w : Fin 9, (w.val:𝔽)=1 → w.val=1 ∨ w.val=3 ∨ w.val=5 ∨ w.val=7 by decide)
    ⟨(supportPoints f).card,Nat.lt_succ_of_le hcard⟩ hcast

private theorem comp_card (f : E → 𝔽) :
    (supportPoints (fun x => f x+1)).card + (supportPoints f).card = 8 := by
  have he : supportPoints (fun x => f x+1) = (supportPoints f)ᶜ := by
    ext x; rcases bs (f x) with h|h <;> simp [h,show (1:𝔽)+1=0 by decide]
  rw [he,Finset.card_compl_add_card,card_e]

private theorem positive_twist {f : E → 𝔽} (hf : oddTable f) (l : Walsh.Dual E) :
    ∃ b : 𝔽, let F := fun x => f x + l x+b
      (supportPoints F).card=1 ∨ (supportPoints F).card=3 := by
  let F := fun x => f x+l x
  have ho : oddTable F := by simpa [F] using twist_odd hf l 0
  have hh := weight_odd ho
  by_cases h : (supportPoints F).card=1 ∨ (supportPoints F).card=3
  · exact ⟨0,by simpa [F] using h⟩
  · exact ⟨1,by have := comp_card F; change (supportPoints (fun x => F x+1)).card=1 ∨
        (supportPoints (fun x => F x+1)).card=3; omega⟩

theorem exists_singleton_twist {f : E → 𝔽} (hf : oddTable f) :
    ∃ (l : Walsh.Dual E) (b : 𝔽), (supportPoints (fun x => f x+l x+b)).card=1 := by
  classical
  by_contra! hh
  have coef (l : Walsh.Dual E) :
      (Walsh.coeff (fun x => Walsh.sign (f x)) l)^2 = 1/16 := by
    let F := fun x => f x+l x
    have he : Walsh.coeff (fun x => Walsh.sign (f x)) l = bias F := by
      simp only [Walsh.coeff,bias,F,Walsh.char,Walsh.sign_add]
    have ho : oddTable F := by simpa [F] using twist_odd hf l 0
    have h₀ : (supportPoints F).card ≠ 1 := by simpa [F] using hh l 0
    have h₁ : (supportPoints (fun x => F x+1)).card ≠ 1 := hh l 1
    have hw := weight_odd ho
    have hc := comp_card F
    rcases (show (supportPoints F).card=3 ∨ (supportPoints F).card=5 by omega) with h|h <;>
      rw [he,bias_e,h] <;> norm_num
  obtain ⟨l,hl⟩ := Walsh.exists_sq_gt_sixteenth card_e (fun x => Walsh.sign (f x))
    (fun x => Walsh.sign_sq _)
  exact (coef l).not_gt hl

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

private theorem abs_correlation_twist (f g h : V → 𝔽) (l : Walsh.Dual V) (a b c : 𝔽) :
    |correlation (fun x => f x+l x+a) (fun x => g x+l x+b) (fun x => h x+l x+c)| =
      |correlation f g h| := by
  have he (x y : V) : f x+l x+a+(g y+l y+b)+(h (x+y)+l (x+y)+c) =
      (a+b+c)+(f x+g y+h (x+y)) := by
    rw [map_add]
    calc
      _ = (a+b+c)+(f x+g y+h (x+y)) + ((l x+l x)+(l y+l y)) := by abel
      _ = _ := by rw [TopForm.binary_add_self,TopForm.binary_add_self,zero_add,add_zero]
  unfold correlation
  simp_rw [he,Walsh.sign_add (a+b+c),← Finset.mul_expect]
  rw [abs_mul]
  rcases bs (a+b+c) with hh|hh <;> simp [hh,Walsh.sign]

private theorem translate_expect (g : E → ℚ) (v : E) : (𝔼 x, g (x+v)) = 𝔼 x, g x :=
  Fintype.expect_equiv (Equiv.addRight v) _ _ (fun _ => rfl)

private theorem normalized_local {f g h : E → 𝔽} (hf : (supportPoints f).card=1)
    (hg : (supportPoints g).card=1 ∨ (supportPoints g).card=3)
    (hh : (supportPoints h).card=1 ∨ (supportPoints h).card=3) :
    |correlation f g h| ≤ 7/16 := by
  classical
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hf
  let D : E → ℚ := fun x => 𝔼 y, Walsh.sign (g y) * Walsh.sign (h (x+y))
  have hmean : (𝔼 x, D x) = bias g*bias h := by
    unfold D
    rw [Finset.expect_comm]
    simp_rw [← Finset.mul_expect]
    have ht (y : E) : (𝔼 x, Walsh.sign (h (x+y))) = bias h :=
      translate_expect (fun x => Walsh.sign (h x)) y
    simp_rw [ht,← Finset.expect_mul]; rfl
  have hsign (x : E) : Walsh.sign (f x) = if x=p then -1 else 1 := by
    have hx : f x≠0 ↔ x=p := by rw [← mem_supportPoints,hp,Finset.mem_singleton]
    rcases bs (f x) with h|h <;> simp_all [Walsh.sign]
  have he : correlation f g h = bias g*bias h - D p/4 := by
    unfold correlation
    simp_rw [add_assoc (f _),Walsh.sign_add (f _),Walsh.sign_add (g _),← Finset.mul_expect]
    change (𝔼 x, Walsh.sign (f x)*D x) = _
    have hsplit (x : E) : Walsh.sign (f x)*D x = D x-2*(if x=p then D x else 0) := by
      rw [hsign]; split <;> ring
    simp_rw [hsplit, Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_ite_eq', hmean,
      NNRat.smul_def, card_e]
    norm_num
    ring
  have htr : (𝔼 y, Walsh.sign (h (p+y))) = bias h := by
    simp_rw [add_comm p]; exact translate_expect (fun x => Walsh.sign (h x)) p
  have hl : bias g+bias h-1 ≤ D p := by
    have hineq (y : E) : Walsh.sign (g y)+Walsh.sign (h (p+y))-1 ≤
        Walsh.sign (g y)*Walsh.sign (h (p+y)) := by
      rcases bs (g y) with h₁|h₁ <;> rcases bs (h (p+y)) with h₂|h₂ <;> norm_num [h₁,h₂,Walsh.sign]
    have h := Finset.expect_le_expect (s := Finset.univ) (fun y _ => hineq y)
    simpa only [Finset.expect_sub_distrib,Finset.expect_add_distrib,Fintype.expect_const,htr,bias,D] using h
  have hsmall (y : E) : -1 ≤ Walsh.sign (g y)*Walsh.sign (h (p+y)) ∧
      Walsh.sign (g y)*Walsh.sign (h (p+y)) ≤ 1 := by
    rcases bs (g y) with h₁|h₁ <;> rcases bs (h (p+y)) with h₂|h₂ <;> norm_num [h₁,h₂,Walsh.sign]
  have hd₁ : -1 ≤ D p := by
    simpa only [Fintype.expect_const,D] using
      Finset.expect_le_expect (s := Finset.univ) (fun y _ => (hsmall y).1)
  have hd₂ : D p ≤ 1 := by
    simpa only [Fintype.expect_const,D] using
      Finset.expect_le_expect (s := Finset.univ) (fun y _ => (hsmall y).2)
  rw [he,abs_le]
  rw [bias_e g,bias_e h] at hl ⊢
  rcases hg with h₁|h₁ <;> rcases hh with h₂|h₂ <;> rw [h₁,h₂] at hl ⊢ <;>
    norm_num at hl ⊢ <;> constructor <;> linarith

/-- Any odd three truth tables on eight points have common correlation of
absolute value at most 7/16. -/
theorem three_odd_tables {f g h : E → 𝔽} (hf : oddTable f) (hg : oddTable g) (hh : oddTable h) :
    |correlation f g h| ≤ 7/16 := by
  obtain ⟨l,a,ha⟩ := exists_singleton_twist hf
  obtain ⟨b,hb⟩ := positive_twist hg l
  obtain ⟨c,hc⟩ := positive_twist hh l
  rw [← abs_correlation_twist f g h l a b c]
  exact normalized_local ha hb hc

end AffineEvenCounts.CubicEight
