module

public import CubicQuadraticCore

/-! If the linear rows of a cubic have only two normalized coefficients,
the cubic top depends on at most five coordinates. -/

@[expose] public section
namespace AffineEvenCounts.CubicLinearCollapse
open ClassicalPhases AlternatingForms
local notation "𝔽" => ZMod 2
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]

theorem codim_le_five {f : Point 4 × W → 𝔽} (hf : HasDegreeLE 3 f)
    (h0 : f 0=0) (hrows : ∀ i, HasDegreeLE 1 (fun x : W => f (i,x)))
    (q : Point 4 → 𝔽) (hq : ∃ i, q i=1)
    (hcoeff : ∀ x : W, (fun i => f (i,x)-f (i,0)-f (0,x))=0 ∨
      (fun i => f (i,x)-f (i,0)-f (0,x))=q) :
    codim (radical (bitForm hf))≤5 := by
  classical
  obtain ⟨j,hj⟩ := hq
  let R (i : Point 4) := SmallSupport.linearPart (fun x : W => f (i,x)) (hrows i)
  let μ := R j-R 0
  let T := (LinearMap.fst 𝔽 (Point 4) W).prod (μ.comp (LinearMap.snd 𝔽 (Point 4) W))
  have hzero : f (0,0)=0 := h0
  have hR (i : Point 4) (x : W) : R i x=f (i,x)-f (i,0) := rfl
  have hm (x : W) : μ x=f (j,x)-f (j,0)-f (0,x) := by
    change R j x-R 0 x=_
    rw [hR,hR,hzero,sub_zero]
  have he (i : Point 4) (x : W) : R i x=R 0 x+μ x*q i := by
    rcases hcoeff x with h|h
    · have hj' := congrFun h j
      have hi := congrFun h i
      change f (j,x)-f (j,0)-f (0,x)=0 at hj'
      change f (i,x)-f (i,0)-f (0,x)=0 at hi
      rw [hm,hj',zero_mul,add_zero,hR,hR,hzero,sub_zero]
      exact sub_eq_zero.mp hi
    · have hj' := congrFun h j
      have hi := congrFun h i
      change f (j,x)-f (j,0)-f (0,x)=q j at hj'
      change f (i,x)-f (i,0)-f (0,x)=q i at hi
      rw [hm,hj',hj,one_mul,hR,hR,hzero,sub_zero,←hi]; abel
  have hker : T.ker ≤ radical (bitForm hf) := by
    rintro ⟨i,x⟩ hx
    change (i,μ x)=(0,0) at hx
    have hi := congrArg Prod.fst hx
    change i=0 at hi
    subst i
    have hμ := congrArg Prod.snd hx
    change μ x=0 at hμ
    rw [mem_radical,bitForm_curry,bitForm_zero_iff]
    have hd : diff (0,x) f=fun _ => R 0 x := by
      funext p
      rcases p with ⟨i,y⟩
      change f (i+0,y+x)-f (i,y)=_
      rw [add_zero]
      have hy := (R i).map_add y x
      rw [hR,hR,he i x,hμ,zero_mul,add_zero] at hy
      calc
        _ = (f (i,y+x)-f (i,0))-(f (i,y)-f (i,0)) := by abel
        _ = _ := by rw [hy]; abel
    rw [hd]; exact SmallSupport.degree_const _ _
  apply (codim_antitone hker).trans
  unfold codim
  rw [T.quotKerEquivRange.finrank_eq]
  simpa [Module.finrank_prod] using Submodule.finrank_le T.range

end AffineEvenCounts.CubicLinearCollapse
