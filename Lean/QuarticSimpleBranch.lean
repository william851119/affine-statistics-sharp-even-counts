module

public import CubicPairing
public import CubicSimple
public import QuarticAnchorBias

/-! The simple-contraction branch of the sharp classical quartic bound. -/

@[expose] public section
open scoped BigOperators Classical
namespace AffineEvenCounts.ClassicalQuartic
open AlternatingForms ClassicalPhases BasicCubic CubicPairing

local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

abbrev Q (f : V → 𝔽) (a : V) := Complementarity.normalizedDerivative f a

omit [Fintype V] [Module 𝔽 V] in
theorem Qzero {f : V → 𝔽} (h0 : f 0=0) (a : V) : Q f a 0=0 := by
  simp [Q,Complementarity.normalizedDerivative,h0]

omit [Module 𝔽 V] in
theorem mean_deriv (f : V → 𝔽) : cubeBias 3 f = 𝔼 a, cubeBias 2 (Q f a) := by
  simp only [cubeBias,hitFraction_succ 2,Finset.expect_sub_distrib,Fintype.expect_const,←Finset.mul_expect]
  congr 2
  apply Finset.expect_congr rfl
  intro a _
  exact (hitFraction_sub_const 1 (diff a f) (f a)).symm

omit [Module 𝔽 V] in
theorem bias_add_affine (f g : V → 𝔽) (h : HasDegreeLE 1 g) :
    cubeBias 2 (fun x => f x+g x)=cubeBias 2 f := by
  rw [cubeBias_expect,cubeBias_expect]
  apply Finset.expect_congr rfl
  intro v _
  have hh := hasDegreeLE_iff_cubeDiff.mp h (List.ofFn v) (by simp) 0
  have he : cubeDiff (List.ofFn v) (fun x => f x+g x) 0 =
      cubeDiff (List.ofFn v) f 0 + cubeDiff (List.ofFn v) g 0 := by
    simp only [List.ofFn_succ,List.ofFn_zero,cubeDiff,diff]
    abel
  rw [he,hh,add_zero]

private theorem paired_derivative {f : V → 𝔽} {a b : V} (π : V →ₗ[𝔽] Point 3)
    (hr : HasDegreeLE 1 (fun x => Q f a x-kernelIndicator π x)) (hb : b∈π.ker) :
    cubeBias 2 (Q f (b+a)) = cubeBias 2 (fun x => Q f b x+orFlat π.ker x) := by
  let R := fun x => Q f a x-kernelIndicator π x
  have hmod : HasDegreeLE 1 (fun x => R (x+b)-R b) := (hr.translate b).sub_const (R b)
  let G := fun x => Q f b x+orFlat π.ker x
  have hκ (x : V) : kernelIndicator π (x+b)-kernelIndicator π b = orFlat π.ker x := by
    have hb' : π b=0 := hb
    by_cases hx : π x=0 <;> simp [kernelIndicator,orFlat,LinearMap.mem_ker,hb',hx,
      show (-1:𝔽)=1 by decide]
  have he : Q f (b+a) = fun x => G x+(R (x+b)-R b) := by
    funext x
    rw [show G x=Q f b x+orFlat π.ker x from rfl,← hκ]
    dsimp only [R,Q,Complementarity.normalizedDerivative]
    rw [add_assoc x b a]
    abel
  rw [he,bias_add_affine _ _ hmod]

private theorem shift_bound {K : Submodule 𝔽 V} {a : V} (ha : a∈K) (g : V → ℚ)
    (h : ∀ b∈K, -35/256 ≤ (g b+g (b+a))/2) :
    0≤𝔼 b, (if b∈K then g b+35/256 else 0) := by
  let v := fun b : V => if b∈K then g b+35/256 else 0
  have hz : (𝔼 b, v (b+a))=𝔼 b, v b :=
    Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ => rfl)
  have hp (b : V) : 0≤v b+v (b+a) := by
    have hab : b+a∈K ↔ b∈K := by
      constructor
      · intro ht; simpa [add_assoc,TopForm.binary_add_self] using K.add_mem ht ha
      · intro hb; exact K.add_mem hb ha
    by_cases hb : b∈K
    · simp only [v,hab,hb,ite_true]; linarith [h b hb]
    · simp [v,hab,hb]
  have hm := Finset.expect_nonneg (s:=Finset.univ) (fun b _ => hp b)
  rw [Finset.expect_add_distrib,hz] at hm
  change 0 ≤ 𝔼 b, v b
  linarith

/-- A nonsimple cubic is quadratic, basic, or nonbasic according to its
essential dimension. Only the high-dimensional cubic estimate remains as input. -/
theorem nonsimple_cubic_of_nonbasic (hB : NonbasicBound V) :
    ValuationOne.Quartic.ClassicalNonsimpleCubic V := by
  intro f hf hs
  let F := bitForm hf
  by_cases hz : F=0
  · have hd := (bitForm_zero_iff hf).mp hz
    have h := quadratic_cubeBias hd
    unfold cubeBias at h
    linarith [ValuationOne.dyadic_pos (codim (radical (bitForm hd)))]
  by_cases h5 : codim (radical F)=5
  · exact basic_global hf h5
  · have h₁ := order_le_codim_radical F hz
    have h₂ := BinaryExterior.no_one_extra_dimension (F:=F)
    have h₃ : codim (radical F)≠3 := fun h => hs ⟨hz,h⟩
    have hh : 6≤codim (radical F) := by omega
    let g := fun x => f x-f 0
    have hg := hf.sub_const (f 0)
    have htop : bitForm hg=F := by
      ext v; rw [bitForm_apply,show F v=cubeDiff (List.ofFn v) f 0 from bitForm_apply hf v,
        List.ofFn_succ,cubeDiff_sub_const]
    have h := hB g hg (sub_self _) (htop ▸ hh)
    simp only [cubeBias,g,hitFraction_sub_const] at h
    linarith

/-- Proposition A.8 for a four-form with no linear factor and at least one
simple cubic contraction. -/
theorem simple_contraction_bound (hB : NonbasicBound V) {f : V → 𝔽} (hf : HasDegreeLE 4 f)
    (h0 : f 0=0) (hn : ∀ Y : Submodule 𝔽 V, codim Y=1 → restrict (bitForm hf) Y≠0)
    (hex : ∃ a, IsSimple ((bitForm hf).curryLeft a)) : -4795/32768 ≤ cubeBias 3 f := by
  classical
  let F := bitForm hf
  let g := fun a => cubeBias 2 (Q f a)
  have hd (a : V) : HasDegreeLE 3 (Q f a) := (hf a).sub_const (f a)
  have ht (a : V) : bitForm (hd a)=F.curryLeft a := bitForm_norm_deriv hf a
  have hnon (b : V) (hb : 6≤codim (radical (F.curryLeft b))) : -35/256 ≤ g b :=
    hB _ (hd b) (Qzero h0 b) ((ht b) ▸ hb)
  rw [mean_deriv]
  by_cases hEx : ∃ a, Exceptional 3 2 (Q f a)
  · obtain ⟨a,π,hπ,hr⟩ := hEx
    have hform := (bitForm_eq_iff (hd a) (kernel_degree π)).mpr (bit_degree_mono (by decide) hr)
    have hp := kernel_form_properties π hπ
    have heF : F.curryLeft a=bitForm (kernel_degree π) := (ht a).symm.trans hform
    have hker : radical (F.curryLeft a)=π.ker := (congrArg radical heF).trans hp.2
    apply anchor_with_OR F (a:=a) (heF ▸ hp.1) hn g
    · apply shift_bound (F.curryLeft_same a)
      intro b hb
      have h := pair_bound hB _ (hd b) (Qzero h0 b) π hπ
      change -35/256 ≤ (cubeBias 2 (Q f b)+cubeBias 2 (Q f (b+a)))/2
      rwa [paired_derivative π hr (hker ▸ hb)]
    · intro b
      have h := ClassicalCubic.binary_two_le (hd b)
      change -5/16 ≤ 1-2*hitFraction 2 (Q f b)
      linarith
    · intro b hb
      exact basic_normalized (hd b) (Qzero h0 b) ((ht b) ▸ hb)
    · exact hnon
  · obtain ⟨a,ha⟩ := hex
    apply anchor_without_OR F ha hn g
    · intro b
      by_cases hs : IsSimple (bitForm (hd b))
      · have h := ClassicalCubic.simple_nonexceptional_lower (hd b) (Qzero h0 b) hs (fun h => hEx ⟨b,h⟩)
        rw [CubicRows.corr_parity,←hitFraction_two (Qzero h0 b)] at h
        change -11/64 ≤ 1-2*hitFraction 2 (Q f b)
        linarith
      · have hh := nonsimple_cubic_of_nonbasic hB _ (hd b) hs
        change -11/64 ≤ 1-2*hitFraction 2 (Q f b)
        linarith
    · intro b hb
      have hz : bitForm (hd b)=0 := (ht b).trans (mem_radical.mp hb)
      rw [show g b=cubeBias 2 (Q f b) from rfl,quadratic_cubeBias ((bitForm_zero_iff _).mp hz)]
      exact (ValuationOne.dyadic_pos _).le
    · exact hnon

end AffineEvenCounts.ClassicalQuartic
