module

public import ClassicalExceptions
public import AlternatingForms
public import TopForm
import SmallSupportGeometry
import AttainmentGeometry
import Mathlib.Tactic.Positivity

/-! Top differentials and exact cube counts of binary kernel indicators. -/

@[expose] public section
namespace AffineEvenCounts.ClassicalPhases
open scoped Classical
open AlternatingForms

variable {V : Type*} [AddCommGroup V] [Module Bit V]

noncomputable def embed : Bit →+ TopForm.Circle :=
  TopForm.twoTorsion.subtype.comp TopForm.torsionEquiv.symm.toAddMonoidHom

@[simp] theorem bit_embed (b : Bit) : TopForm.bit (embed b) = b :=
  TopForm.torsionEquiv.apply_symm_apply b

theorem double_embed (b : Bit) : embed b + embed b = 0 :=
  (TopForm.torsionEquiv.symm b).property

noncomputable def bitForm {m : ℕ} {f : V → Bit} (h : HasDegreeLE (m+2) f) : Form V (m+2) :=
  TopForm.alternating (SmallSupport.degree_map h embed) (by
    simp only [double_embed]
    exact SmallSupport.degree_const _ _)

theorem bitForm_apply {m : ℕ} {f : V → Bit} (h : HasDegreeLE (m+2) f) (u : Fin (m+2) → V) :
    bitForm h u = cubeDiff (List.ofFn u) f 0 := by
  simp only [bitForm, TopForm.alternating_apply, cubeDiff_map, bit_embed]

theorem bitForm_zero_iff {m : ℕ} {f : V → Bit} (h : HasDegreeLE (m+2) f) :
    bitForm h = 0 ↔ HasDegreeLE (m+1) f := by
  constructor
  · intro hz
    by_contra hne
    obtain ⟨u,hu⟩ := SmallSupport.exists_odd_slices h hne
    have he := (bitForm_apply h u).trans ((SmallSupport.cube_sum u f 0).trans (hu 0))
    rw [hz] at he
    exact zero_ne_one he
  · intro hl
    apply AlternatingMap.ext
    intro u
    exact (bitForm_apply h u).trans (hasDegreeLE_iff_cubeDiff.mp hl _ (by simp) 0)

theorem bitForm_curry {m : ℕ} {f : V → Bit} (h : HasDegreeLE (m+3) f) (a : V) :
    (bitForm h).curryLeft a = bitForm (h a) := by
  apply AlternatingMap.ext
  intro u
  change bitForm h (Fin.cons a u) = _
  rw [bitForm_apply, List.ofFn_cons, bitForm_apply]
  rfl

omit [Module Bit V] in
theorem bit_degree_sub {m : ℕ} {f g : V → Bit} (hf : HasDegreeLE m f) (hg : HasDegreeLE m g) :
    HasDegreeLE m (fun x => f x - g x) := by
  simp only [SmallSupport.sub_bitSpace]
  exact SmallSupport.degree_add hf hg

omit [Module Bit V] in
theorem bit_degree_mono {m n : ℕ} {f : V → Bit} (h : m ≤ n) (hf : HasDegreeLE m f) :
    HasDegreeLE n f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact SmallSupport.degree_raise ih

theorem bitForm_eq_iff {m : ℕ} {f g : V → Bit} (hf : HasDegreeLE (m+2) f)
    (hg : HasDegreeLE (m+2) g) : bitForm hf = bitForm hg ↔ HasDegreeLE (m+1) (fun x => f x - g x) := by
  rw [← bitForm_zero_iff (bit_degree_sub hf hg), ← sub_eq_zero]
  have he : bitForm (bit_degree_sub hf hg) = bitForm hf - bitForm hg := by
    apply AlternatingMap.ext
    intro u
    simp only [sub_apply, bitForm_apply, SmallSupport.cube_sum, Finset.sum_sub_distrib]
  rw [he]

theorem kernel_degree {r : ℕ} (L : V →ₗ[Bit] Point r) : HasDegreeLE r (kernelIndicator L) :=
  SmallSupport.degree_fiber_indicator L 0

theorem kernel_cube {r c : ℕ} (L : V →ₗ[Bit] Point r) (u : Fin c → V) :
    cubeDiff (List.ofFn u) (kernelIndicator L) 0 =
      if LinearIndependent Bit (L ∘ u) then 1 else 0 := by
  classical
  let M := SmallSupport.vertexMap (L ∘ u)
  have hm (e : Point c) : L (SmallSupport.vertexMap u e) = M e := by
    simp [M, SmallSupport.vertexMap, Fintype.linearCombination_apply, map_sum]
  rw [SmallSupport.cube_sum]
  simp only [zero_add, kernelIndicator, hm]
  change (∑ e : Point c, if M e = 0 then (1 : Bit) else 0) = _
  rw [← Finset.natCast_card_filter]
  rw [show Finset.univ.filter (fun e => M e = 0) = SmallSupport.fiber M 0 by
    ext; simp]
  have hcnt := SmallSupport.card_fiber_at M 0
  rw [map_zero] at hcnt
  rw [hcnt, Nat.cast_pow]
  have hiff : LinearIndependent Bit (L ∘ u) ↔ Module.finrank Bit M.ker = 0 := by
    rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot]
    exact linearIndependent_iff_injective_fintypeLinearCombination
  split_ifs with hi
  · rw [hiff.mp hi, pow_zero]
  · rw [show ((2:ℕ) : Bit) = 0 by decide, zero_pow (fun h => hi (hiff.mpr h))]

theorem uniform_eq_card {α : Type*} [Fintype α] (p : α → Prop) :
    uniformFraction p = (Nat.card {x // p x} : ℚ) / Fintype.card α := by
  unfold uniformFraction
  congr 2
  exact (Nat.subtype_card _ (by simp)).symm

theorem kernel_hitFraction [Fintype V] {r c : ℕ} (hc : c ≤ r)
    (L : V →ₗ[Bit] Point r) (hs : Function.Surjective L) :
    hitFraction c (kernelIndicator L) = beta r c := by
  classical
  let ρ : (Fin c → V) →+ (Fin c → Point r) := {
    toFun := fun u => L ∘ u
    map_zero' := funext (fun _ => L.map_zero)
    map_add' := fun _ _ => funext (fun _ => L.map_add _ _) }
  have hρ : Function.Surjective ρ := fun u => ⟨fun i => (hs (u i)).choose,
    funext (fun i => (hs (u i)).choose_spec)⟩
  have hdim : Module.finrank Bit (Point r) = r := Module.finrank_fin_fun Bit
  have hcount := card_independent_eq_beta_mul (V := Point r) (hc.trans_eq hdim.symm)
  rw [hdim] at hcount
  have hker : (Nat.card (Fin c → Point r) : ℚ) * Nat.card ρ.ker = Nat.card (Fin c → V) := by
    exact_mod_cast (Nat.mul_comm _ _).trans (AddSubgroup.card_ker_mul_card_of_surjective hρ)
  have hall := Attainment.card_pullback ρ hρ (fun u => LinearIndependent Bit u)
  have hp (u : Fin c → V) : cubeDiff (List.ofFn u) (kernelIndicator L) 0 = 1 ↔
      LinearIndependent Bit (ρ u) := by
    rw [kernel_cube]
    split_ifs <;> simp_all [ρ]
  unfold hitFraction
  simp_rw [hp]
  rw [uniform_eq_card, hall, Nat.cast_mul, hcount, mul_assoc, hker, Nat.card_eq_fintype_card]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem exceptional_hitFraction [Fintype V] {r c : ℕ} {f : V → Bit}
    (he : Exceptional r (c+1) f) (hcr : c+1 ≤ r) :
    hitFraction (c+1) f = beta r (c+1) := by
  obtain ⟨L,hL,hd⟩ := he
  rw [← kernel_hitFraction hcr L hL]
  unfold hitFraction
  congr 1
  funext u
  have hv := hasDegreeLE_iff_cubeDiff.mp hd (List.ofFn u) (by simp) 0
  simp only [SmallSupport.cube_sum, Finset.sum_sub_distrib, sub_eq_zero] at hv
  simp only [SmallSupport.cube_sum, hv]

theorem kernel_form_properties [FiniteDimensional Bit V] {m : ℕ}
    (L : V →ₗ[Bit] Point (m+2)) (hs : Function.Surjective L) :
    IsSimple (bitForm (kernel_degree L)) ∧ radical (bitForm (kernel_degree L)) = L.ker := by
  classical
  let F := bitForm (kernel_degree L)
  have hn : F ≠ 0 := by
    let b := Pi.basisFun Bit (Fin (m+2))
    let u := fun i => (hs (b i)).choose
    have hu : L ∘ u = b := funext (fun i => (hs (b i)).choose_spec)
    have he : F u = 1 := by
      rw [show F u = _ from bitForm_apply _ u, kernel_cube, hu, ite_eq_left b.linearIndependent]
    intro hz
    rw [hz] at he
    exact zero_ne_one he
  have hle : L.ker ≤ radical F := by
    intro a ha
    apply mem_radical.mpr
    apply AlternatingMap.ext
    intro u
    change F (Fin.cons a u) = 0
    rw [show F _ = _ from bitForm_apply _ _, List.ofFn_cons]
    have hd : diff a (kernelIndicator L) = 0 := by
      funext x
      simp only [diff, kernelIndicator, map_add, LinearMap.mem_ker.mp ha, add_zero, sub_self, Pi.zero_apply]
    change cubeDiff (List.ofFn u) (diff a (kernelIndicator L)) 0 = 0
    rw [hd, SmallSupport.cube_sum]
    simp
  have hdim : codim L.ker = m+2 :=
    (L.quotKerEquivOfSurjective hs).finrank_eq.trans (Module.finrank_fin_fun Bit)
  have hdimF : codim (radical F) = m+2 := le_antisymm ((codim_antitone hle).trans_eq hdim)
    (order_le_codim_radical F hn)
  refine ⟨⟨hn,hdimF⟩, Eq.symm (Submodule.eq_of_le_of_finrank_le hle ?_)⟩
  change Module.finrank Bit (radical F) ≤ Module.finrank Bit L.ker
  have h₁ := codim_add_finrank L.ker
  have h₂ := codim_add_finrank (radical F)
  rw [hdim] at h₁
  rw [hdimF] at h₂
  exact (Nat.add_left_cancel (h₂.trans h₁.symm)).le

theorem quotient_with_kernel [FiniteDimensional Bit V] {r : ℕ} (K : Submodule Bit V)
    (hK : codim K = r) :
    ∃ L : V →ₗ[Bit] Point r, Function.Surjective L ∧ L.ker = K := by
  let e := (Module.finBasisOfFinrankEq Bit (V ⧸ K) hK).equivFun
  refine ⟨e.toLinearMap.comp K.mkQ, e.surjective.comp K.mkQ_surjective, ?_⟩
  ext x
  change e (K.mkQ x) = 0 ↔ x ∈ K
  rw [map_eq_zero_iff e e.injective]
  exact Submodule.Quotient.mk_eq_zero K

theorem kernel_diff_of_sup {r s : ℕ} (L : V →ₗ[Bit] Point r) (J : V →ₗ[Bit] Point s)
    {a : V} (ha : a ∉ L.ker) (hj : J.ker = L.ker ⊔ Submodule.span Bit {a}) :
    diff a (kernelIndicator L) = kernelIndicator J := by
  classical
  have hmem (x : V) : x ∈ J.ker ↔ x ∈ L.ker ∨ x+a ∈ L.ker := by
    rw [hj, Submodule.mem_sup]
    constructor
    · rintro ⟨v,hv,w,hw,rfl⟩
      obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hw
      rcases (show ∀ b : Bit, b=0 ∨ b=1 by decide) b with rfl | rfl
      · left; simpa using hv
      · right; simpa [add_assoc, TopForm.binary_add_self] using hv
    · rintro (hx|hx)
      · exact ⟨x,hx,0,zero_mem _,add_zero _⟩
      · exact ⟨x+a,hx,a,Submodule.subset_span (by simp),by simp [add_assoc,TopForm.binary_add_self]⟩
  funext x
  have hdis (hx : x ∈ L.ker) (hxa : x+a ∈ L.ker) : False :=
    ha (by simpa using L.ker.sub_mem hxa hx)
  simp only [diff, kernelIndicator, ← LinearMap.mem_ker]
  rw [hmem]
  by_cases h₁ : x ∈ L.ker <;> by_cases h₂ : x+a ∈ L.ker <;>
    simp_all [SmallSupport.sub_bitSpace]

end AffineEvenCounts.ClassicalPhases
