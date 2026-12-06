module

public import CubicDescent

/-! Away from the exceptional family, a cubic with a simple top has
signed two-direction correlation at least -5/64. -/

@[expose] public section
namespace AffineEvenCounts.ClassicalCubic
open scoped BigOperators Classical
open CubicEight ClassicalPhases CubicDescent AlternatingForms
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

theorem signed_lower_density (f : V → 𝔽) :
    1-6*ClassicalTwoPoint.density f ≤ correlation f f f := by
  let S := fun x y z : V => Walsh.sign (f x+f y+f z)
  let D := fun x : V => TwoPoint.bit (f x≠0)
  have h (x y z : V) : 1-2*(D x + D y+D z) ≤ S x y z := by
    have cc (a : 𝔽) : a=0 ∨ a=1 := (show ∀ z : 𝔽,z=0 ∨ z=1 by decide) a
    rcases cc (f x) with h₁|h₁ <;> rcases cc (f y) with h₂|h₂ <;> rcases cc (f z) with h₃|h₃ <;>
      norm_num [h₁,h₂,h₃,S,D,Walsh.sign,TwoPoint.bit,show (1:𝔽)+1=0 by decide]
  have hmean := TwoPoint.pairMean_mono h
  have hx := TwoPoint.pairMean_first D
  have hy := (TwoPoint.pairMean_rotate TopForm.binary_add_self (fun x _ _ => D x)).trans hx
  have hz := (TwoPoint.pairMean_rotate TopForm.binary_add_self (fun _ y _ => D y)).trans hy
  simp only [TwoPoint.pairMean_sub,TwoPoint.pairMean_const,TwoPoint.pairMean_scale,TwoPoint.pairMean_add,
    hx,hy,hz] at hmean
  rw [ClassicalTwoPoint.density,TwoPoint.fraction_eq_expect,CommonCubic.correlation_pair]
  change 1-6*(𝔼 x,D x) ≤ TwoPoint.pairMean S
  linarith

omit [Fintype V] in
theorem degree_linear (l : V →ₗ[𝔽] 𝔽) : HasDegreeLE 1 (fun x => l x) := by
  intro a x; simp [diff]

theorem odd_of_exact {g : E → 𝔽} (hg : HasDegreeLE 3 g) (hn : ¬HasDegreeLE 2 g) :
    oddTable g := by
  obtain ⟨u,hu⟩ := SmallSupport.exists_odd_slices hg hn
  let M := SmallSupport.vertexMap u
  have hi : Function.Injective M := by
    intro a b hab
    have ha := SmallSupport.marker_shift hu 0 a
    have hb := SmallSupport.marker_shift hu 0 b
    change M a=M b at hab
    change SmallSupport.marker u g (0+M a) = _ at ha
    rw [hab] at ha
    exact add_left_cancel (ha.symm.trans hb)
  let e := Equiv.ofBijective M (Finite.injective_iff_bijective.mp hi)
  have hh := hu 0
  simp only [zero_add] at hh
  exact (Equiv.sum_comp e g).symm.trans hh

private theorem exceptional_pullback {f : V → 𝔽} {g : E → 𝔽}
    (hg : HasDegreeLE 3 g) (hg0 : g 0=0)
    (π : V →ₗ[𝔽] E) (hπ : Function.Surjective π) (l : V →ₗ[𝔽] 𝔽)
    (hp : ∀ x, f x=g (π x)+l x) (hn : ¬HasDegreeLE 2 f) (he : ¬Exceptional 3 2 f) :
    0 ≤ correlation f f f := by
  have hfg : correlation f f f=correlation g g g := by
    rw [show f = _ from funext hp]
    exact (correlation_add_linear (g∘π) l).trans (correlation_pullback π hπ g g g)
  have hgN : ¬HasDegreeLE 2 g := by
    intro hh
    apply hn
    rw [show f = _ from funext hp]
    exact (SmallSupport.degree_comp hh π.toAddMonoidHom).add (degree_linear l).succ
  obtain ⟨m,b,hm⟩ := exists_singleton_twist (odd_of_exact hg hgN)
  let G := fun x => g x+m x+b
  have hcast : (supportPoints G).card=1 := hm
  by_cases hb : b=0
  · subst b
    have hden : ClassicalTwoPoint.density G=1/8 := by
      rw [density_support,hcast]; simp [E,Point,Fintype.card_pi,ZMod.card]
    have h := signed_lower_density G
    have heq : G=fun x => g x+m x := by funext x; simp [G]
    rw [heq,correlation_add_linear] at h
    rw [heq] at hden
    rw [hfg]; linarith
  · have hb1 : b=1 := ((show ∀ z : 𝔽,z=0 ∨ z=1 by decide) b).resolve_left hb
    subst b
    obtain ⟨p,hp'⟩ := Finset.card_eq_one.mp hcast
    have hG0 : G 0=1 := by simp [G,hg0]
    have hp0 : p=0 := by
      have hmem : (0:E) ∈ supportPoints G := mem_supportPoints.mpr (hG0 ▸ one_ne_zero)
      exact (show (0:E)=p by simpa [hp'] using hmem).symm
    subst p
    have hv (x : E) : G x = if x=0 then 1 else 0 := by
      by_cases hx : x=0
      · simpa [hx] using hG0
      · have h : x∉ supportPoints G := by simp [hp',hx]
        simpa [hx] using (not_ne_iff.mp (fun h' => h (mem_supportPoints.mpr h')))
    exfalso
    apply he
    refine ⟨π,hπ,?_⟩
    have hid : (fun x => f x-kernelIndicator π x) = fun x => 1+(m (π x)+l x) := by
      funext x
      rw [hp]
      change g (π x)+l x-(if π x=0 then 1 else 0) = _
      rw [← hv]
      change g (π x)+l x-(g (π x)+m (π x)+1) = _
      rw [SmallSupport.sub_bitSpace]
      calc
        _ = 1+(m (π x)+l x)+(g (π x)+g (π x)) := by abel
        _ = _ := by rw [TopForm.binary_add_self,add_zero]
    rw [hid]
    exact (HasDegreeLE.const 1 1).add ((degree_linear (m.comp π)).add (degree_linear l))

/-- Lemma B.7, with arbitrary additional radical variables. -/
theorem simple_nonexceptional_lower {f : V → 𝔽} (hf : HasDegreeLE 3 f) (h0 : f 0=0)
    (hs : IsSimple (bitForm hf)) (he : ¬Exceptional 3 2 f) :
    -5/64 ≤ correlation f f f := by
  obtain ⟨π,hπ,hK⟩ := quotient_with_kernel (radical (bitForm hf)) hs.2
  rcases cancel_or_descend hf h0 π hπ hK.le with hh | ⟨g,l,hg,hg0,h⟩
  · exact hh
  · have hn : ¬HasDegreeLE 2 f := fun h => hs.1 ((bitForm_zero_iff hf).mpr h)
    exact (by norm_num : (-5/64:ℚ)≤0).trans (exceptional_pullback hg hg0 π hπ l h hn he)

end AffineEvenCounts.ClassicalCubic
