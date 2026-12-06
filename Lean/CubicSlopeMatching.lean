module

public import CubicFourRowCore
public import CubicSingleton

/-! A failed equality of affine slope triples holds on at most half of
the independent pairs of radical coordinates. -/

@[expose] public section
namespace AffineEvenCounts.CubicSlopeMatching
open scoped BigOperators Classical
open CubicRows CubicEight CubicFourRowCore
local notation "𝔽" => ZMod 2

theorem fiber_half {G D : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup D]
    (φ : G →+ D) (b : D) (hn : ∃ x,φ x≠b) : (𝔼 x,TwoPoint.bit (φ x=b))≤1/2 := by
  classical
  obtain ⟨u,hu⟩ := hn
  by_cases hb : ∃ v,φ v=b
  · obtain ⟨v,hv⟩ := hb
    let d := u-v
    have hd : φ d≠0 := by simpa [d,map_sub,hv,sub_eq_zero] using hu
    have diff (x : G) : TwoPoint.bit (φ x=b)+TwoPoint.bit (φ (x+d)=b) ≤ 1 := by
      by_cases h : φ x=b
      · have h' : φ (x+d)≠b := by rw [map_add,h]; simpa using hd
        simp only [TwoPoint.bit,h,h',ite_true,ite_false,add_zero,le_refl]
      · by_cases h' : φ (x+d)=b <;> simp only [TwoPoint.bit,h,h',ite_true,ite_false] <;> norm_num
    have mean := Finset.expect_le_expect (s := Finset.univ) (fun x _ => diff x)
    have shift := Fintype.expect_equiv (Equiv.addRight d) (fun x => TwoPoint.bit (φ (x+d)=b))
      (fun x => TwoPoint.bit (φ x=b)) (fun _ => rfl)
    rw [Finset.expect_add_distrib,Fintype.expect_const,shift] at mean
    linarith
  · push Not at hb
    simp [TwoPoint.bit,hb]

variable {Z : Type*} [AddCommGroup Z] [Module 𝔽 Z] [Fintype Z]

theorem matching_half (l : B → Walsh.Dual E) (A : B → Z →ₗ[𝔽] Walsh.Dual E)
    (m : B → Z → Walsh.Dual E) (hm : ∀ i z,m i z=l i+A i z)
    (hn : ∃ w : Z×Z,¬(m I w.1=m J w.2 ∧ m J w.2=m K (w.1+w.2))) :
    (𝔼 w : Z×Z,TwoPoint.bit (m I w.1=m J w.2 ∧ m J w.2=m K (w.1+w.2)))≤1/2 := by
  let X := LinearMap.fst 𝔽 Z Z
  let Y := LinearMap.snd 𝔽 Z Z
  let S := (A I).comp X-(A J).comp Y
  let T := (A J).comp Y-(A K).comp (X+Y)
  let M := S.prod T
  let b := (l J-l I,l K-l J)
  have match_iff (w : Z×Z) : (m I w.1=m J w.2 ∧ m J w.2=m K (w.1+w.2)) ↔ M w=b := by
    simp only [hm]
    change _ ↔ (A I w.1-A J w.2,A J w.2-A K (w.1+w.2))=(l J-l I,l K-l J)
    rw [Prod.mk.injEq]
    have re (a b c d : Walsh.Dual E) : a+b=c+d ↔ b-d=c-a := by
      constructor
      · intro h
        calc b-d=(a+b)-a-d := by abel
             _=c-a := by rw [h]; abel
      · intro h
        calc a+b=(b-d)+a+d := by abel
             _=c+d := by rw [h]; abel
    exact and_congr (re ..) (re ..)
  simp only [match_iff] at hn ⊢
  exact fiber_half M.toAddMonoidHom b hn

omit [Module 𝔽 Z] in
theorem correlation_by_pairs (F G H : E×Z→𝔽) :
    correlation F G H=𝔼 w : Z×Z, correlation (fun x => F (x,w.1)) (fun y => G (y,w.2))
      (fun z => H (z,w.1+w.2)) := by
  simp only [CommonCubic.correlation_pair]
  let e := (Equiv.prodProdProdComm E Z E Z).trans (Equiv.prodComm (E×E) (Z×Z))
  let eval := fun (u : (Z×Z)×(E×E)) => Walsh.sign
    (F (u.2.1,u.1.1)+G (u.2.2,u.1.2)+H (u.2.1+u.2.2,u.1.1+u.1.2))
  have comp : (𝔼 w : (E×Z)×(E×Z),Walsh.sign (F w.1+G w.2+H (w.1+w.2)))=𝔼 v,eval v :=
    Fintype.expect_equiv e _ _ (fun _ => rfl)
  rw [comp,← Finset.univ_product_univ,Finset.expect_product]

end AffineEvenCounts.CubicSlopeMatching
