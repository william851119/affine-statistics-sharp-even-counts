module

public import CommonCubicNonsimple
public import CubicAnchor

/-! Correlations of two nonaffine quadratic rows and an arbitrary third
function. Both quadratics restrict to odd tables on a common plane. -/

@[expose] public section
namespace AffineEvenCounts.QuadraticCorrelation
open scoped BigOperators Classical
open CubicRows CubicEight BasicCubic AlternatingForms ClassicalPhases
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

private def total (a b c d : 𝔽) : ℚ := Walsh.sign a+Walsh.sign b+Walsh.sign c+Walsh.sign d

private theorem four_certificate : ∀ a b c d e f g h : 𝔽,
    a+b+c+d=1 → e+f+g+h=1 →
    |total (a+e) (b+f) (c+g) (d+h)|+|total (a+f) (b+e) (c+h) (d+g)|+
    |total (a+g) (b+h) (c+e) (d+f)|+|total (a+h) (b+g) (c+f) (d+e)|≤4 := by
  decide +kernel

theorem two_odd (f g h : B → 𝔽) (hf : f 0+f I+f J+f K=1) (hg : g 0+g I+g J+g K=1) :
    |correlation f g h|≤1/4 := by
  rw [← corr_cycle h f g]
  let S := fun z => 𝔼 x,Walsh.sign (f x+g (z+x))
  have eqv : correlation h f g=𝔼 z,Walsh.sign (h z)*S z := by
    unfold correlation S
    simp only [add_assoc,Walsh.sign_add (h _),← Finset.mul_expect]
  rw [eqv]
  apply (Finset.abs_expect_le _ _).trans
  have absSign (x : 𝔽) : |Walsh.sign x|=1 := by rcases (show ∀ z : 𝔽,z=0 ∨ z=1 by decide) x with rfl|rfl <;> decide
  simp only [abs_mul,absSign,one_mul,S,four_expect,zero_add,add_zero,
    show I+I=0 by decide,show J+J=0 by decide,show K+K=0 by decide,
    show I+J=K by decide,show I+K=J by decide,show J+I=K by decide,
    show J+K=I by decide,show K+I=J by decide,show K+J=I by decide,abs_div]
  have cert := four_certificate _ _ _ _ _ _ _ _ hf hg
  unfold total at cert
  rw [show |(4:ℚ)|=4 by norm_num]
  linarith

omit [Fintype V] in
private theorem avoid_two (K L : Submodule 𝔽 V) (hk : K≠⊤) (hl : L≠⊤) :
    ∃ u,u∉K ∧ u∉L := by
  obtain ⟨x,hx⟩ : ∃x,x∉K := by simpa [Submodule.eq_top_iff'] using hk
  obtain ⟨y,hy⟩ : ∃y,y∉L := by simpa [Submodule.eq_top_iff'] using hl
  by_cases hx' : x∈L
  · by_cases hy' : y∈K
    · exact ⟨x+y,fun h => hx (by simpa using K.sub_mem h hy'),
        fun h => hy (by simpa using L.sub_mem h hx')⟩
    · exact ⟨y,hy',hy⟩
  · exact ⟨x,hx,hx'⟩

omit [Fintype V] in
theorem common_pair (F G : Form V 2) (hf : F≠0) (hg : G≠0) :
    ∃ u v,pair F u v=1 ∧ pair G u v=1 := by
  have proper (A : Form V 2) (hA : A≠0) : radical A≠⊤ := by
    intro h
    apply hA
    apply AlternatingMap.ext; intro v
    have hz := mem_radical.mp (show v 0∈radical A by rw [h]; exact Submodule.mem_top)
    have hh := DFunLike.congr_fun hz (fun _ => v 1)
    change A (Fin.cons (v 0) (fun _ => v 1))=0 at hh
    exact (by convert hh using 2; funext i; fin_cases i <;> rfl)
  obtain ⟨u,hu,hu'⟩ := avoid_two (radical F) (radical G) (proper _ hf) (proper _ hg)
  have nonzero (A : Form V 2) (ha : u∉radical A) : (pairLinear A u).ker≠⊤ :=
    fun h => ha ((pairLinear_zero A u).mp (LinearMap.ker_eq_top.mp h))
  obtain ⟨v,hv,hv'⟩ := avoid_two _ _ (nonzero F hu) (nonzero G hu')
  have one (A : Form V 2) (ha : v∉(pairLinear A u).ker) : pair A u v=1 :=
    ((show ∀ z : 𝔽,z=0 ∨ z=1 by decide) _).resolve_left (fun h => ha ((pairLinear_apply A u v).trans h))
  exact ⟨u,v,one F hv,one G hv'⟩

/-- If two quadratic polars are nonzero, the third test function is arbitrary. -/
theorem two_nonaffine {f g : V → 𝔽} (hf : HasDegreeLE 2 f) (hg : HasDegreeLE 2 g)
    (hnf : ¬HasDegreeLE 1 f) (hng : ¬HasDegreeLE 1 g) (h : V → 𝔽) :
    |correlation f g h|≤1/4 := by
  obtain ⟨u,v,hu,hv⟩ := common_pair (bitForm hf) (bitForm hg)
    (fun hz => hnf ((bitForm_zero_iff hf).mp hz)) (fun hz => hng ((bitForm_zero_iff hg).mp hz))
  let M : B→ₗ[𝔽]V := (LinearMap.toSpanSingleton 𝔽 V u).coprod (LinearMap.toSpanSingleton 𝔽 V v)
  have mI : M I=u := by change (1:𝔽) • u+(0:𝔽) • v=u; simp
  have mJ : M J=v := by change (0:𝔽) • u+(1:𝔽) • v=v; simp
  have mK : M K=u+v := by rw [← show I+J=K by decide,map_add,mI,mJ]
  have odd {p : V → 𝔽} (hp : HasDegreeLE 2 p) (ht : pair (bitForm hp) u v=1) (w : V) :
      p (w+M 0)+p (w+M I)+p (w+M J)+p (w+M K)=1 := by
    have eqv := polar_eval (hp.translate w) u v
    rw [CommonCubic.form_translate hp w,ht] at eqv
    rw [map_zero,add_zero,mI,mJ,mK]
    simp only [SmallSupport.sub_bitSpace,zero_add] at eqv
    rw [eqv,add_comm w (u+v),add_comm w u,add_comm w v]; abel
  rw [CommonCubic.correlation_slices M]
  apply (Finset.abs_expect_le _ _).trans
  have hh (w : V×V) := two_odd (fun x => f (w.1+M x)) (fun x => g (w.2+M x))
    (fun x => h (w.1+w.2+M x)) (odd hf hu w.1) (odd hg hv w.2)
  exact (Finset.expect_le_expect (s := Finset.univ) (fun w _ => hh w)).trans_eq (Fintype.expect_const _)

private theorem abs_sign (b : 𝔽) : |Walsh.sign b|=1 := by
  rcases (show ∀ z : 𝔽,z=0 ∨ z=1 by decide) b with rfl|rfl <;> decide

theorem flat_affine {f g h : V → 𝔽} (hf : MixedQuadraticRows.Flat f) (hh : HasDegreeLE 1 h) :
    |correlation f g h| ≤ 1/4 := by
  let l := SmallSupport.linearPart h hh
  let A := fun x => f x+l x
  let B := fun y => g y+l y
  have hv : correlation f g h=Walsh.sign (h 0)*(bias A*bias B) := by
    have he (x y : V) : f x+g y+h (x+y) = h 0+(A x+B y) := by
      rw [show h (x+y)=l (x+y)+h 0 from (sub_add_cancel _ _).symm,map_add]; dsimp [A,B]; abel
    unfold correlation
    simp_rw [he,Walsh.sign_add (h 0),Walsh.sign_add (A _),← Finset.mul_expect,← Finset.expect_mul]
    rfl
  have hB : |bias B|≤1 := by
    apply (Finset.abs_expect_le _ _).trans
    simp only [abs_sign,Fintype.expect_const,le_refl]
  rw [hv,abs_mul,abs_sign,one_mul,abs_mul]
  exact (mul_le_mul (hf l (ClassicalCubic.degree_linear l)) hB (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)

theorem rank_four_row {f g h : V → 𝔽} (hf : HasDegreeLE 2 f) (hh : HasDegreeLE 2 h)
    (hr : 4 ≤ codim (radical (bitForm hf))) : |correlation f g h|≤1/4 := by
  by_cases ha : HasDegreeLE 1 h
  · exact flat_affine (CommonCubic.flat_of_rank hf hr) ha
  · have hn : ¬ HasDegreeLE 1 f := by
      intro h₁
      have z := (bitForm_zero_iff hf).mpr h₁
      have htop : radical (0 : Form V 2)=⊤ := by ext x; simp [mem_radical]
      rw [z,htop] at hr
      have hc := codim_add_finrank (⊤ : Submodule 𝔽 V)
      rw [finrank_top] at hc
      omega
    rw [corr_cycle,corr_cycle]
    exact two_nonaffine hh hf ha hn g

end AffineEvenCounts.QuadraticCorrelation
