module

public import CubicQuadraticCore
public import CubicDescent
import Mathlib.Tactic.LinearCombination

/-! A four-row cubic estimate when the three nonzero rows separate across
the three-dimensional summand and its complement. -/

@[expose] public section
open scoped BigOperators Classical
namespace AffineEvenCounts.CubicSeparated
open CubicEight CubicRows ClassicalPhases
local notation "𝔽" => ZMod 2
variable {Z : Type*} [AddCommGroup Z] [Module 𝔽 Z] [Fintype Z]

theorem product {U V : Type*} [AddCommGroup U] [AddCommGroup V] [Fintype U] [Fintype V]
    (a b c : U→𝔽) (d e f : V→𝔽) :
    correlation (fun x : U×V => a x.1+d x.2) (fun x => b x.1+e x.2) (fun x => c x.1+f x.2) =
      correlation a b c * correlation d e f := by
  simp only [CommonCubic.correlation_pair]
  let A := fun x : U×U => Walsh.sign (a x.1+b x.2+c (x.1+x.2))
  let D := fun y : V×V => Walsh.sign (d y.1+e y.2+f (y.1+y.2))
  calc
    _ = 𝔼 p : (U×U)×(V×V), A p.1*D p.2 := by
      apply Fintype.expect_equiv (Equiv.prodProdProdComm U V U V)
      rintro ⟨⟨u,v⟩,⟨w,z⟩⟩
      change Walsh.sign ((a u+d v)+(b w+e z)+(c (u+w)+f (v+z))) = _
      rw [show (a u+d v)+(b w+e z)+(c (u+w)+f (v+z))=
        (a u+b w+c (u+w))+(d v+e z+f (v+z)) by abel,Walsh.sign_add]
      rfl
    _ = _ := by rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_mul_expect]

theorem bound (F : B→E×Z→𝔽) (s : B→E→𝔽) (c : B→Z→𝔽)
    (hsep : ∀ i : B, i≠0 → ∀ e z, F i (e,z)=s i e+c i z)
    (hc : ∀ i : B, i≠0 → HasDegreeLE 2 (c i))
    (hmix : |correlation (s I) (s J) (s K)|≤7/16)
    (hdeg : HasDegreeLE 3 (F 0)) (hz : F 0 0=0)
    (ha : HasDegreeLE 1 (fun x => F 0 x+F I x+F J x+F K x))
    (ht₀ : let G := fun e => F 0 (e,0); correlation G G G=7/16) :
    -35/16 ≤ correlation (F 0) (F 0) (F 0)+6*correlation (F I) (F J) (F K) := by
  have hI := hc I (by decide)
  have hJ := hc J (by decide)
  have hK := hc K (by decide)
  have sep (i : B) (hi : i≠0) : F i=fun x => s i x.1+c i x.2 := funext fun x => hsep i hi x.1 x.2
  have hm : correlation (F I) (F J) (F K)=correlation (s I) (s J) (s K)*correlation (c I) (c J) (c K) := by
    rw [sep I (by decide),sep J (by decide),sep K (by decide),product]
  rcases CommonCubic.dichotomy hI.succ (bit_degree_sub hJ hI) (bit_degree_sub hK hI) with hb|⟨b,hb⟩
  · have h := mul_le_mul hmix hb (abs_nonneg _) (by norm_num : (0:ℚ)≤7/16)
    rw [←abs_mul,←hm] at h
    linarith [(abs_le.mp h).1,CubicDescent.signed_lower hdeg hz]
  obtain ⟨h₁,h₂,h₃⟩ := CubicQuadraticCore.constant_affine hb
  let D : E×Z→𝔽 := fun x => (F 0 x+F I x+F J x+F K x)-(c I x.2+c J x.2+c K x.2)
  have hD : HasDegreeLE 1 D := bit_degree_sub ha
    (((h₁.add h₂).add h₃).compHom (AddMonoidHom.snd E Z))
  let l := SmallSupport.linearPart D hD
  let L := (l.comp (LinearMap.inr 𝔽 E Z)).comp (LinearMap.snd 𝔽 E Z)
  let G := fun e : E => F 0 (e,0)
  have hre (e : E) (z : Z) : D (e,z)=F 0 (e,z)+(s I e+s J e+s K e) := by
    unfold D; rw [hsep I (by decide),hsep J (by decide),hsep K (by decide)]; abel
  have he : F 0=fun x : E×Z => (G ∘ Prod.fst) x+L x := by
    funext ⟨e,z⟩
    have h := l.map_add (e,0) (0,z)
    change D (e+0,0+z)-D 0=(D (e,0)-D 0)+l (0,z) at h
    rw [add_zero,zero_add,hre e z,hre e 0] at h
    change F 0 (e,z)=F 0 (e,0)+l (0,z)
    linear_combination h
  have ht : correlation (F 0) (F 0) (F 0)=7/16 := by
    rw [he,CubicDescent.correlation_add_linear]
    exact (CubicDescent.correlation_pullback (LinearMap.fst 𝔽 E Z) (fun x => ⟨(x,0),rfl⟩) G G G).trans ht₀
  have hcst : correlation (c I) (c J) (c K)=Walsh.sign b := by
    simp only [correlation,hb,Fintype.expect_const]
  have hab : |correlation (F I) (F J) (F K)|≤7/16 := by
    rw [hm,hcst,abs_mul]
    have hsign : |Walsh.sign b|=1 := (show ∀ k : 𝔽, |Walsh.sign k|=1 by decide) b
    simpa [hsign] using hmix
  linarith [(abs_le.mp hab).1]

end AffineEvenCounts.CubicSeparated
