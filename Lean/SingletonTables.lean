module

public import CubicAnchor
public import BasicCubicFactor
public import CubicSingleton

/-! Exact correlations of character twists of singleton truth tables on eight points. -/

@[expose] public section
namespace AffineEvenCounts.SingletonTables
open CubicEight CubicSingleton Walsh
open scoped Classical BigOperators
local notation "𝔽" => ZMod 2

def table (p : E) (l : Dual E) (b : 𝔽) (x : E) : 𝔽 := spike p x + l x+b

private theorem char_mean (l : Dual E) : (𝔼 x, char l x)=TwoPoint.bit (l=0) := by
  by_cases h : l=0
  · simp [h,char,sign,TwoPoint.bit]
  · obtain ⟨u,hu⟩ := AlternatingForms.BinaryExterior.exists_eval_one h
    have he : (𝔼 x, char l (x+u))=𝔼 x,char l x := Fintype.expect_equiv (Equiv.addRight u) _ _ (fun _ => rfl)
    simp only [char_add,← Finset.expect_mul,show char l u= -1 by simp [char,sign,hu]] at he
    rw [show TwoPoint.bit (l=0)=0 by simp [TwoPoint.bit,h]]; linarith

private theorem at_point (p : E) (F : E→ℚ) : (𝔼 x, sign (spike p x)*F x)=(𝔼 x, F x)-F p/4 := by
  have h (x : E) : sign (spike p x)*F x=F x-2*(if x=p then F x else 0) := by
    by_cases hx : x=p <;> simp [spike,sign,hx]; ring
  simp only [h,Finset.expect_sub_distrib,←Finset.mul_expect,Fintype.expect_ite_eq',NNRat.smul_def,
    show Fintype.card E=8 by simp [E,Point,Fintype.card_pi,ZMod.card]]
  norm_num; ring

private theorem third_spike (s : E) (f g : E→𝔽) :
    correlation f g (spike s)=bias f*bias g-(𝔼 x,sign (f x+g (s+x)))/4 := by
  have hsp (x y : E) : spike s (x+y) = spike (s+x) y := by
    have eqv : x+y=s ↔ y=s+x := by
      constructor
      · rintro rfl; rw [add_right_comm,TopForm.binary_add_self,zero_add]
      · rintro rfl; rw [add_left_comm,TopForm.binary_add_self,add_zero]
    simp [spike,eqv]
  have hinner (x : E) : (𝔼 y, sign (f x+g y+spike s (x+y)))=sign (f x)*bias g-sign (f x+g (s+x))/4 := by
    simp only [hsp,sign_add]
    have he (y : E) : sign (f x)*sign (g y)*sign (spike (s+x) y)=sign (spike (s+x) y)*(sign (f x)*sign (g y)) := by ring
    simp only [he,at_point,←Finset.mul_expect]; rfl
  simp only [correlation,hinner,Finset.expect_sub_distrib,←Finset.expect_mul,←Finset.expect_div]
  rfl

private theorem same_spike (p q : E) : spike p (q+p)=spike 0 q := by
  simp [spike]

private theorem spike_translate (r p x : E) : spike r (x+p)=spike (r+p) x := by
  have he : x+p=r ↔ x=r+p := by
    constructor
    · rintro rfl; rw [add_assoc,TopForm.binary_add_self,add_zero]
    · rintro rfl; rw [add_assoc,TopForm.binary_add_self,add_zero]
  simp [spike,he]

theorem centered (p q r : E) (l m n : Dual E) (a b c : 𝔽) :
    correlation (table p l a) (table q m b) (table r n c)=
      sign ((l p+a)+(m q+b)+(n (p+q)+c))*correlation (table 0 (l+n) 0) (table 0 (m+n) 0) (spike (p+q+r)) := by
  let s := p+q+r
  let d := (l p+a)+(m q+b)+(n (p+q)+c)
  have he (x y : E) : table p l a (x+p)+table q m b (y+q)+table r n c ((x+y)+(p+q))=
      d+(table 0 (l+n) 0 x+table 0 (m+n) 0 y+spike s (x+y)) := by
    simp only [table,same_spike,spike_translate r,map_add,LinearMap.add_apply,add_zero,d,s]
    rw [add_comm r (p+q)]; abel
  rw [← CubicAnchor.translate (table p l a) (table q m b) (table r n c) p q]
  unfold correlation; simp only [he,sign_add d,← Finset.mul_expect]; rfl

private theorem single_bias (l : Dual E) : bias (table 0 l 0)=TwoPoint.bit (l=0)-1/4 := by
  simp only [bias,table,add_zero,sign_add]
  change (𝔼 x, sign (spike 0 x)*char l x)=_
  rw [at_point,char_mean]; simp [char,sign]

private theorem paired_chars (s : E) (l : Dual E) :
    (𝔼 x, sign (spike 0 x)*(sign (spike s x)*char l x)) =
      if s=0 then TwoPoint.bit (l=0) else TwoPoint.bit (l=0)-(1+char l s)/4 := by
  by_cases hs : s=0
  · subst s; simp only [←mul_assoc,sign_sq,one_mul,char_mean,ite_true]
  · rw [ite_eq_right hs,at_point,at_point,char_mean]
    have hz : spike s 0=0 := by simp [spike,Ne.symm hs]
    simp only [hz,char,map_zero]; norm_num [sign]; ring

private theorem lin_add_zero (l m : Dual E) : l+m=0 ↔ l=m := by
  rw [add_eq_zero_iff_eq_neg,show -m=m by ext x; exact CharTwo.neg_eq _]

theorem centered_formula (s : E) (l m : Dual E) :
    correlation (table 0 l 0) (table 0 m 0) (spike s) =
      (TwoPoint.bit (l=0)-1/4)*(TwoPoint.bit (m=0)-1/4) - (sign (m s)/4)*
        (if s=0 then TwoPoint.bit (l=m) else TwoPoint.bit (l=m)-(1+sign (l s+m s))/4) := by
  have he (x : E) : sign (table 0 l 0 x+table 0 m 0 (s+x))=
      sign (m s)*(sign (spike 0 x)*(sign (spike s x)*char (l+m) x)) := by
    rw [add_comm s x]
    simp only [table,add_zero,spike_translate 0,zero_add,map_add,char,LinearMap.add_apply,←sign_add]
    congr 1; abel
  rw [third_spike,single_bias,single_bias]
  simp_rw [he]
  rw [←Finset.mul_expect,paired_chars s (l+m),lin_add_zero]
  change _ = _
  simp only [char,LinearMap.add_apply]
  ring

private theorem abs_sign (z : 𝔽) : |sign z|=1 := by
  rcases (show ∀ t : 𝔽,t=0 ∨ t=1 by decide) z with rfl|rfl <;> norm_num [sign]

theorem center_zero (p q r : E) (l m n : Dual E) (a b c : 𝔽) (hs : p+q+r=0) :
    |correlation (table p l a) (table q m b) (table r n c)|≤5/16 := by
  rw [centered,abs_mul,abs_sign,one_mul,hs,centered_formula]
  generalize l+n = L
  generalize m+n = M
  by_cases hL : L=0 <;> by_cases hM : M=0 <;> by_cases hLM : L=M <;>
    simp_all [sign,TwoPoint.bit] <;> norm_num

private theorem unequal_bound (s : E) (hs : s≠0) (l m : Dual E) (hn : l≠0 ∨ m≠0) :
    |correlation (table 0 l 0) (table 0 m 0) (spike s)|≤3/16 := by
  rw [centered_formula,ite_eq_right hs]
  have bit_cases : ∀ z : 𝔽, z=0 ∨ z=1 := by decide
  by_cases hl : l=0
  · subst l; have hm := hn.resolve_left (fun h => h rfl)
    rcases bit_cases (m s) with h|h <;> norm_num [sign,TwoPoint.bit,hm,Ne.symm hm,h]
  by_cases hm : m=0
  · subst m
    rcases bit_cases (l s) with h|h <;> norm_num [sign,TwoPoint.bit,hl,h]
  by_cases he : l=m
  · subst m
    rcases bit_cases (l s) with h|h <;> norm_num [sign,TwoPoint.bit,hl,h]
    split_ifs with hc
    · norm_num
    · exact (hc (by decide)).elim
  rcases bit_cases (l s) with h|h <;> rcases bit_cases (m s) with h'|h' <;>
    norm_num [sign,TwoPoint.bit,hl,hm,he,h,h']
  split_ifs <;> norm_num

theorem center_ne (p q r : E) (l m n : Dual E) (a b c : 𝔽) (hs : p+q+r≠0) (hn : l≠m ∨ m≠n) :
    |correlation (table p l a) (table q m b) (table r n c)|≤3/16 := by
  rw [centered,abs_mul,abs_sign,one_mul]
  apply unequal_bound _ hs
  by_contra! h
  rw [lin_add_zero,lin_add_zero] at h
  exact hn.elim (fun h' => h' (h.1.trans h.2.symm)) (fun h' => h' h.2)

theorem spike_self {s : E} (hs : s≠0) : correlation (spike s) (spike s) (spike s)=7/16 := by
  have he : table s 0 0=spike s := by funext x; simp [table]
  rw [←he,centered,TopForm.binary_add_self,zero_add,centered_formula]
  norm_num [TwoPoint.bit,hs,sign,TopForm.binary_add_self]

end AffineEvenCounts.SingletonTables
