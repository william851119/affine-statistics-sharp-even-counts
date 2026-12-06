module

public import BasicCubicFactor
public import CubicRobust

/-! Pairing an exceptional cubic derivative with a three-dimensional OR
amounts to keeping the pairs with dependent projected directions. -/

@[expose] public section
namespace AffineEvenCounts.CubicPairing
open scoped Classical BigOperators
open ClassicalPhases BasicCubic ValuationOne
local notation "𝔽" => ZMod 2
variable {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]

noncomputable def orFlat (K : Submodule 𝔽 V) (x : V) : 𝔽 := if x∈K then 0 else 1

theorem orFlat_zero (K : Submodule 𝔽 V) : orFlat K 0=0 := by simp [orFlat]

noncomputable def depSpace (K : Submodule 𝔽 V) (a : V) : Submodule 𝔽 V :=
  if a∈K then ⊤ else K ⊔ Submodule.span 𝔽 {a}

theorem mem_depSpace (K : Submodule 𝔽 V) (a x : V) :
    x∈depSpace K a ↔ a∈K ∨ x∈K ∨ x+a∈K := by
  by_cases ha : a∈K
  · simp [depSpace,ha]
  · rw [depSpace,ite_eq_right ha,Submodule.mem_sup]
    simp only [ha,false_or]
    constructor
    · rintro ⟨k,hk,y,hy,rfl⟩
      obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hy
      rcases (show ∀ z : 𝔽, z=0 ∨ z=1 by decide) t with rfl | rfl <;>
        simp [hk,add_assoc,TopForm.binary_add_self]
    · rintro (hx | hxa)
      · exact ⟨x,hx,0,Submodule.zero_mem _,add_zero _⟩
      · have hax : a∈Submodule.span 𝔽 {a} := Submodule.subset_span (Set.mem_singleton a)
        exact ⟨x+a,hxa,a,hax,by simp [add_assoc,TopForm.binary_add_self]⟩

theorem or_derivative (K : Submodule 𝔽 V) (a x : V) :
    Complementarity.normalizedDerivative (orFlat K) a x = if x∈depSpace K a then 0 else 1 := by
  rw [mem_depSpace]
  by_cases ha : a∈K
  · have he : x+a∈K ↔ x∈K := by
      constructor
      · intro ht; simpa [add_assoc,TopForm.binary_add_self] using K.add_mem ht ha
      · intro hx; exact K.add_mem hx ha
    simp [Complementarity.normalizedDerivative,orFlat,ha,he]
  by_cases hx : x∈K
  · have hxa : x+a∉K := by intro h; apply ha; simpa using K.sub_mem h hx
    simp [Complementarity.normalizedDerivative,orFlat,ha,hx,hxa]
  by_cases hxa : x+a∈K <;>
    simp [Complementarity.normalizedDerivative,orFlat,ha,hx,hxa]

variable [Fintype V] [Fintype W]

abbrev deriv (C : V → 𝔽) (a : V) (φ : W →ₗ[𝔽] V) :=
  fun w : W => Complementarity.normalizedDerivative C a (φ w)

omit [Fintype V] [Fintype W] in
private theorem deriv_zero {C : V → 𝔽} (hz : C 0=0) (a : V) (φ : W →ₗ[𝔽] V) :
    deriv C a φ 0=0 := by simp [deriv,Complementarity.normalizedDerivative,hz]

omit [Fintype V] in
/-- The average of the two pivot signs, before and after adding the OR,
is a subspace-restricted sign average on the first pivot. -/
theorem pivot_pair (C : V → 𝔽) (K : Submodule 𝔽 V) (a : V) (φ : W →ₗ[𝔽] V) :
    let H := (depSpace K a).comap φ
    (signMean (deriv C a φ) + signMean (deriv (fun x => C x+orFlat K x) a φ))/2 =
      dyadic (AlternatingForms.codim H) * signMean (fun x : H => deriv C a φ x.val) := by
  classical
  dsimp only
  let H := (depSpace K a).comap φ
  rw [←sign_on_subspace (deriv C a φ) H]
  unfold signMean
  rw [← Finset.expect_add_distrib,Finset.expect_div]
  apply Finset.expect_congr rfl
  intro x _
  have hadd : deriv (fun x => C x+orFlat K x) a φ x =
      deriv C a φ x + Complementarity.normalizedDerivative (orFlat K) a (φ x) := by
    simp only [deriv,Complementarity.normalizedDerivative]; abel
  rw [hadd,or_derivative]
  by_cases hx : φ x∈depSpace K a
  · have hh : x∈H := hx
    simp [hx,hh,TwoPoint.bit]
  · have hh : x∉H := hx
    simp [hx,hh,TwoPoint.bit,Walsh.sign_add,show Walsh.sign 1=(-1:ℚ) by decide]

omit [Module 𝔽 W] in
private theorem degree_one_sign {q : W → 𝔽} (hq : HasDegreeLE 1 q) (hz : q 0=0) :
    0≤signMean q := by
  have h := halfProbability_one_le (SmallSupport.degree_map hq embed)
  rw [embed_hits] at h
  rw [←mean1 hz,cubeBias]
  norm_num at h
  linarith

/-- At the all-zero selector row a quadratic contributes a nonnegative
paired average for every OR, independently of its rank. -/
theorem quadratic_pair {q : W → 𝔽} (hq : HasDegreeLE 2 q) (hz : q 0=0) (K : Submodule 𝔽 W) :
    0≤(cubeBias 2 q + cubeBias 2 (fun x => q x+orFlat K x))/2 := by
  let q' := fun x => q x+orFlat K x
  have hz' : q' 0=0 := by simp [q',hz,orFlat_zero]
  have avg (f : W → 𝔽) (hf : f 0=0) :
      cubeBias 2 f = 𝔼 a, signMean (deriv f a (LinearMap.id : W →ₗ[𝔽] W)) := by
    rw [cubeBias,hitFraction_succ 1,Finset.mul_expect,←Fintype.expect_const (ι:=W) (1:ℚ),
      ←Finset.expect_sub_distrib]
    apply Finset.expect_congr rfl
    intro a _
    rw [←mean1 (deriv_zero hf a LinearMap.id),cubeBias]
    change 1-2*hitFraction 1 (diff a f) = 1-2*hitFraction 1 (fun x => diff a f x-f a)
    rw [hitFraction_sub_const 0]
  change 0≤(cubeBias 2 q + cubeBias 2 q')/2
  rw [avg q hz,avg q' hz',←Finset.expect_add_distrib,Finset.expect_div]
  apply Finset.expect_nonneg
  intro a _
  rw [show q'=fun x => q x+orFlat K x from rfl,pivot_pair]
  apply mul_nonneg (dyadic_pos _).le
  let H := (depSpace K a).comap (LinearMap.id : W →ₗ[𝔽] W)
  exact degree_one_sign (((hq a).sub_const (q a)).compHom H.subtype.toAddMonoidHom)
    (deriv_zero hz a LinearMap.id)


private noncomputable abbrev pivotSub (K : Submodule 𝔽 V) (a : V) (Y : Submodule 𝔽 V) :=
  (depSpace K a).comap Y.subtype

private noncomputable def pivotWeight (K : Submodule 𝔽 V) (a : V) (Y : Submodule 𝔽 V) : ℚ :=
  dyadic (AlternatingForms.codim (pivotSub K a Y))

private noncomputable def pivotBias (C : V → 𝔽) (K : Submodule 𝔽 V) (a : V)
    (Y : Submodule 𝔽 V) : ℚ :=
  signMean (fun x : pivotSub K a Y => deriv C a Y.subtype x.val)

private theorem paired_rows (C : V → 𝔽) (h0 : C 0=0) (K : Submodule 𝔽 V)
    (L : V →ₗ[𝔽] 𝔽) (u : V) (hu : L u=1) :
    (cubeBias 2 C + cubeBias 2 (fun x => C x+orFlat K x))/2 =
      (1/4)*((cubeBias 2 (fun x : L.ker => C x.val) +
        cubeBias 2 (fun x : L.ker => C x.val+orFlat (K.comap L.ker.subtype) x))/2) +
        (3/4)*(𝔼 y : L.ker, pivotWeight K (y.val+u) L.ker * pivotBias C K (y.val+u) L.ker) := by
  let J := orFlat K
  let C' := fun x => C x+J x
  have hz : C' 0=0 := by simp [C',J,h0,orFlat_zero]
  have hc := binary_factor_rows 0 L u hu C h0
  have hJ := binary_factor_rows 0 L u hu C' hz
  have h (a : V) : (cubeBias 1 (deriv C a L.ker.subtype) + cubeBias 1 (deriv C' a L.ker.subtype))/2 =
      pivotWeight K a L.ker * pivotBias C K a L.ker := by
    rw [mean1 (deriv_zero h0 a L.ker.subtype),mean1 (deriv_zero hz a L.ker.subtype)]
    exact pivot_pair C K a L.ker.subtype
  have hp : (𝔼 y : L.ker, pivotWeight K (y.val+u) L.ker * pivotBias C K (y.val+u) L.ker) =
      ((𝔼 y : L.ker, cubeBias 1 (deriv C (y.val+u) L.ker.subtype))+
       (𝔼 y : L.ker, cubeBias 1 (deriv C' (y.val+u) L.ker.subtype)))/2 := by
    simp_rw [← h,←Finset.expect_div,Finset.expect_add_distrib]
  rw [hp]
  have hd : dyadic 2=1/4 := by norm_num [dyadic]
  change cubeBias 2 C=dyadic 2*cubeBias 2 (fun x : L.ker => C x.val)+
    (1-dyadic 2)*(𝔼 y : L.ker, cubeBias 1 (deriv C (y.val+u) L.ker.subtype)) at hc
  change cubeBias 2 C'=dyadic 2*cubeBias 2 (fun x : L.ker => C x.val+orFlat (K.comap L.ker.subtype) x)+
    (1-dyadic 2)*(𝔼 y : L.ker, cubeBias 1 (deriv C' (y.val+u) L.ker.subtype)) at hJ
  rw [hd] at hc hJ
  change (cubeBias 2 C+cubeBias 2 C')/2=_
  linarith

omit [Fintype V] in
private theorem or_eq_kernel {r : ℕ} (π : V →ₗ[𝔽] Point r) :
    orFlat π.ker = fun x => kernelIndicator π x-1 := by
  funext x
  by_cases h : π x=0 <;> simp [orFlat,kernelIndicator,LinearMap.mem_ker,h,show (-1:𝔽)=1 by decide]

omit [Fintype V] in
theorem or_degree {r : ℕ} (π : V →ₗ[𝔽] Point r) : HasDegreeLE r (orFlat π.ker) := by
  rw [or_eq_kernel]
  exact (kernel_degree π).sub_const 1

theorem or_three_bias (π : V →ₗ[𝔽] Point 3) (hs : Function.Surjective π) :
    cubeBias 2 (orFlat π.ker) = -5/16 := by
  rw [cubeBias,or_eq_kernel,hitFraction_sub_const 1,kernel_hitFraction (by decide) π hs]
  norm_num [beta,Finset.prod_range_succ]

omit [Module 𝔽 V] in
private theorem cubeBias_two_zero : cubeBias 2 (fun _ : V => (0:𝔽))=1 := by
  rw [cubeBias_expect]
  simp [List.ofFn_succ,cubeDiff,diff,Walsh.sign]

private theorem weight_bound (π : V →ₗ[𝔽] Point 3) (hs : Function.Surjective π)
    (L : V →ₗ[𝔽] 𝔽) (u : V) (hu : L u=1) :
    (𝔼 y : L.ker, pivotWeight π.ker (y.val+u) L.ker) ≤ 11/32 := by
  have h := paired_rows (fun _ => 0) rfl π.ker L u hu
  have hpz (v : V) : pivotBias (fun _ => 0) π.ker v L.ker=1 := by
    simp [pivotBias,signMean,deriv,Complementarity.normalizedDerivative,Walsh.sign]
  simp only [zero_add,cubeBias_two_zero,hpz,mul_one,or_three_bias π hs] at h
  have hdeg := (or_degree π).compHom L.ker.subtype.toAddMonoidHom
  have hh : hitFraction 2 (orFlat (π.ker.comap L.ker.subtype)) ≤ 21/32 := ClassicalCubic.binary_two_le hdeg
  unfold cubeBias at h
  linarith

/-- If a cubic becomes quadratic on a hyperplane, pairing it with an
arbitrary rank-three OR gives a stronger bound than the one in B.17. -/
theorem hyperplane_pair (C : V → 𝔽) (hc : HasDegreeLE 3 C) (h0 : C 0=0)
    (π : V →ₗ[𝔽] Point 3) (hs : Function.Surjective π) (L : V →ₗ[𝔽] 𝔽) (u : V) (hu : L u=1)
    (hY : HasDegreeLE 2 (fun x : L.ker => C x.val)) :
    -33/256 ≤ (cubeBias 2 C + cubeBias 2 (fun x => C x+orFlat π.ker x))/2 := by
  rw [paired_rows C h0 π.ker L u hu]
  have hr := quadratic_pair hY (show (fun x : L.ker => C x.val) 0=0 from h0) (π.ker.comap L.ker.subtype)
  have h (y : L.ker) : (-1/2:ℚ)*pivotWeight π.ker (y.val+u) L.ker ≤
      pivotWeight π.ker (y.val+u) L.ker * pivotBias C π.ker (y.val+u) L.ker := by
    rw [mul_comm (-1/2:ℚ)]
    apply mul_le_mul_of_nonneg_left _ (dyadic_pos _).le
    let φ := L.ker.subtype.comp (pivotSub π.ker (y.val+u) L.ker).subtype
    exact quadratic_sign_lower (((hc (y.val+u)).sub_const (C (y.val+u))).compHom φ.toAddMonoidHom)
      (deriv_zero h0 (y.val+u) φ)
  have hm := Finset.expect_le_expect (s:=Finset.univ) (fun y _ => h y)
  rw [←Finset.mul_expect] at hm
  linarith [weight_bound π hs L u hu]


/-- The contribution required for cubics of essential dimension at least six. -/
def NonbasicBound (V : Type*) [AddCommGroup V] [Module 𝔽 V] [Fintype V] : Prop :=
  ∀ (f : V → 𝔽) (hf : HasDegreeLE 3 f), f 0=0 →
    6≤AlternatingForms.codim (AlternatingForms.radical (bitForm hf)) →
    -35/256 ≤ cubeBias 2 f

private theorem hyperplane_or_nonbasic (C : V → 𝔽) (hC : HasDegreeLE 3 C)
    (π : V →ₗ[𝔽] Point 3) (hs : Function.Surjective π) :
    (∃ (L : V →ₗ[𝔽] 𝔽) (u : V), L u=1 ∧ HasDegreeLE 2 (fun x : L.ker => C x.val)) ∨
      6≤AlternatingForms.codim (AlternatingForms.radical (bitForm hC)) := by
  classical
  let F := bitForm hC
  by_cases hn : F=0
  · left
    let L := (LinearMap.proj (R:=𝔽) (φ:=fun _ : Fin 3 => 𝔽) 0).comp π
    obtain ⟨u,hu⟩ := hs (fun _ => 1)
    exact ⟨L,u,congrFun hu 0,((bitForm_zero_iff hC).mp hn).compHom L.ker.subtype.toAddMonoidHom⟩
  by_cases hSimple : AlternatingForms.IsSimple F
  · left
    obtain ⟨Y,hy,hY⟩ := AlternatingForms.exists_hyperplane_above (AlternatingForms.radical F)
      (show 0<AlternatingForms.codim (AlternatingForms.radical F) by rw [hSimple.2]; decide)
    obtain ⟨L,u,hL,hu⟩ := RankOneTop.exists_functional Y hy
    subst Y
    have hres := AlternatingForms.restrict_eq_zero_of_radical_le F hSimple L.ker hy hY
    refine ⟨L,u,hu,(bitForm_zero_iff (hC.compHom L.ker.subtype.toAddMonoidHom)).mp ?_⟩
    rw [bitForm_restrict hC L.ker]
    exact hres
  by_cases h5 : AlternatingForms.codim (AlternatingForms.radical F)=5
  · left
    obtain ⟨L,hL,hw⟩ := AlternatingForms.BinaryExterior.basic_factor F h5
    obtain ⟨u,hu⟩ := AlternatingForms.BinaryExterior.exists_eval_one hL
    exact ⟨L,u,hu,(basic_slices hC h5 hL hw hu).1⟩
  · right
    have hlow := AlternatingForms.order_le_codim_radical F hn
    have h4 := AlternatingForms.BinaryExterior.no_one_extra_dimension (F:=F)
    have h3 : AlternatingForms.codim (AlternatingForms.radical F)≠3 := fun h => hSimple ⟨hn,h⟩
    change 6≤AlternatingForms.codim (AlternatingForms.radical F)
    omega

/-- The unweighted OR-pair estimate of Lemma B.17 in all ambient dimensions. -/
theorem pair_bound (hB : NonbasicBound V) (C : V → 𝔽) (hc : HasDegreeLE 3 C) (h0 : C 0=0)
    (π : V →ₗ[𝔽] Point 3) (hs : Function.Surjective π) :
    -35/256 ≤ (cubeBias 2 C + cubeBias 2 (fun x => C x+orFlat π.ker x))/2 := by
  let C' := fun x => C x+orFlat π.ker x
  have hc' : HasDegreeLE 3 C' := hc.add (or_degree π)
  have hz' : C' 0=0 := by simp [C',h0,orFlat_zero]
  rcases hyperplane_or_nonbasic C hc π hs with ⟨L,u,hu,hY⟩ | hn
  · exact (by norm_num : (-35/256:ℚ)≤ -33/256).trans (hyperplane_pair C hc h0 π hs L u hu hY)
  rcases hyperplane_or_nonbasic C' hc' π hs with ⟨L,u,hu,hY⟩ | hn'
  · have h := hyperplane_pair C' hc' hz' π hs L u hu hY
    have he : (fun x => C' x+orFlat π.ker x)=C := by
      funext x; simp [C',add_assoc,TopForm.binary_add_self]
    rw [he] at h
    change -35/256 ≤ (cubeBias 2 C+cubeBias 2 C')/2
    linarith
  · change -35/256 ≤ (cubeBias 2 C+cubeBias 2 C')/2
    linarith [hB C hc h0 hn,hB C' hc' hz' hn']

end AffineEvenCounts.CubicPairing
