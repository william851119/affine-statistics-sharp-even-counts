module

public import NoFactorCount

/-! Hyperplane incidences for a quartic with a simple cubic contraction. -/

@[expose] public section
open scoped BigOperators
namespace AffineEvenCounts.AlternatingForms.QuarticIncidence

local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

/-- Exterior multiplication by a covector on a binary vector space. -/
noncomputable def wedge {d : ℕ} (l : Module.Dual 𝔽 V) (F : Form V d) : Form V (d+1) :=
  AlternatingMap.alternatizeUncurryFin (l.smulRight F)

theorem wedge_apply {d : ℕ} (l : Module.Dual 𝔽 V) (F : Form V d) (v : Fin (d+1) → V) :
    wedge l F v = ∑ i, l (v i) * F (i.removeNth v) := by
  simp [wedge,AlternatingMap.alternatizeUncurryFin_apply,LinearMap.smulRight_apply,
    show (-1:𝔽)=1 by decide,smul_eq_mul]

noncomputable def wedgeFamily {d : ℕ} (F : Form V d) : Module.Dual 𝔽 V →ₗ[𝔽] Form V (d+1) where
  toFun l := wedge l F
  map_add' l m := by ext v; simp [wedge_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c l := by ext v; simp [wedge_apply,Finset.mul_sum,mul_assoc]

theorem wedge_cons {d : ℕ} (l : Module.Dual 𝔽 V) (F : Form V (d+1)) (a : V) (v : Fin (d+1) → V) :
    wedge l F (Fin.cons a v) = l a * F v + wedge l (F.curryLeft a) v := by
  rw [wedge_apply,wedge_apply,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.removeNth_zero,Fin.tail_cons,Fin.cons_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change _ * F (Fin.cons a v ∘ i.succ.succAbove) = _
  rw [Fin.cons_comp_succ_succAbove]
  rfl

theorem wedge_contract {d : ℕ} {l : Module.Dual 𝔽 V} {F : Form V (d+1)} {a : V}
    (h : wedge l F=0) (h0 : l a=0) : wedge l (F.curryLeft a)=0 := by
  ext v
  simpa only [wedge_cons,h0,zero_mul,zero_add,zero_apply] using
    AlternatingMap.congr_fun h (Fin.cons a v)

theorem zero_of_wedge_contract {d : ℕ} {l : Module.Dual 𝔽 V} {F : Form V (d+1)} {a : V}
    (h : wedge l F=0) (h1 : l a=1) (ha : F.curryLeft a=0) : F=0 := by
  ext v
  have hv := AlternatingMap.congr_fun h (Fin.cons a v)
  rw [wedge_cons,h1,one_mul,ha,wedge_apply] at hv
  simpa using hv

theorem wedge_restrict_kernel {d : ℕ} (l : Module.Dual 𝔽 V) (F : Form V d) :
    restrict (wedge l F) l.ker=0 := by
  ext v
  change wedge l F (fun i => (v i).val)=0
  simp only [wedge_apply,show ∀ i, l (v i).val=0 from fun i => (v i).property,
    zero_mul,Finset.sum_const_zero]

theorem wedge_nonzero {d : ℕ} {l : Module.Dual 𝔽 V} {F : Form V (d+1)} (hl : l≠0)
    (hF : restrict F l.ker≠0) : wedge l F≠0 := by
  classical
  obtain ⟨a,ha⟩ : ∃ a, l a≠0 := by
    by_contra! hn
    exact hl (LinearMap.ext hn)
  intro hz
  apply hF
  ext v
  have h := AlternatingMap.congr_fun hz (Fin.cons a (fun i => (v i).val))
  rw [wedge_cons,wedge_apply] at h
  simp only [show ∀ i, l (v i).val=0 from fun i => (v i).property,zero_mul,Finset.sum_const_zero,
    add_zero,zero_apply] at h
  exact (mul_eq_zero.mp h).resolve_left ha

variable [FiniteDimensional 𝔽 V]

theorem mem_wedge_radical {d : ℕ} {l : Module.Dual 𝔽 V} {F : Form V (d+1)} (hl : l≠0)
    (hF : restrict F l.ker≠0) {a : V} (ha : a ∈ radical (wedge l F)) :
    l a=0 ∧ wedge l (F.curryLeft a)=0 := by
  have h0 := radical_le_vanishing_hyperplane _ (wedge_nonzero hl hF) _ (codim_ker_of_ne_zero hl)
    (wedge_restrict_kernel l F) ha
  change l a=0 at h0
  refine ⟨h0,?_⟩
  ext v
  have h := AlternatingMap.congr_fun (mem_radical.mp ha) v
  change wedge l F (Fin.cons a v)=0 at h
  change wedge l (F.curryLeft a) v=0
  simpa only [wedge_cons,h0,zero_mul,zero_add] using h

omit [FiniteDimensional 𝔽 V] in
/-- Three independent covector factors determine an alternating three-form
by just one evaluation. -/
theorem cubic_zero_of_three_factors (l : Fin 3 → Module.Dual 𝔽 V) (u : Fin 3 → V)
    (hu : ∀ i j, l i (u j) = if i=j then 1 else 0) (G : Form V 3)
    (hw : ∀ i, wedge (l i) G=0) (hz : G u=0) : G=0 := by
  apply zero_of_wedge_contract (hw 0) (by simp [hu] : l 0 (u 0)=1)
  have h1 := wedge_contract (hw 1) (a:=u 0) (by simp [hu])
  have h2 := wedge_contract (hw 2) (a:=u 0) (by simp [hu])
  apply zero_of_wedge_contract h1 (by simp [hu] : l 1 (u 1)=1)
  apply zero_of_wedge_contract (wedge_contract h2 (a:=u 1) (by simp [hu]))
    (by simp [hu] : l 2 (u 2)=1)
  ext x
  change G (Fin.cons (u 0) (Fin.cons (u 1) (Fin.cons (u 2) x))) = 0
  convert hz using 2
  funext i
  fin_cases i <;> rfl

/-- Seven simple five-forms in the three-dimensional pencil imply the
eight-coordinate bound in Proposition A.8. Adjacent pairs already give
a common radical of codimension at most seven. -/
theorem quartic_rank_le_eight (F : Form V 4) (l : Fin 3 → Module.Dual 𝔽 V) (u : Fin 3 → V)
    (hu : ∀ i j, l i (u j) = if i=j then 1 else 0)
    (hn : ∀ i, restrict F (l i).ker ≠ 0) (hs : ∀ i, IsSimple (wedge (l i) F))
    (hp : ∀ i : Fin 2, IsSimple (wedge (l 0) F + wedge (l i.succ) F)) :
    codim (radical F) ≤ 8 := by
  classical
  let H (i : Fin 3) := radical (wedge (l i) F)
  let A := H 0 ⊓ H 1
  let B := H 0 ⊓ H 2
  let K := A ⊓ B
  have hA : codim A ≤ 6 := simple_adjacent (hs 0) (hs 1) (Or.inr (hp 0))
  have hB : codim B ≤ 6 := simple_adjacent (hs 0) (hs 2) (Or.inr (hp 1))
  have hsup : A ⊔ B ≤ H 0 := sup_le inf_le_left inf_le_left
  have hs0 : codim (H 0)=5 := (hs 0).2
  have hs' := codim_antitone hsup
  have hk' := codim_dimension_formula A B
  have hK : codim K ≤ 7 := by change codim (A ⊓ B) ≤ 7; omega
  let t := slice F u
  have ht : codim t.ker ≤ 1 := by
    unfold codim
    rw [t.quotKerEquivRange.finrank_eq]
    simpa using Submodule.finrank_le (LinearMap.range t)
  have hKR : K ⊓ t.ker ≤ radical F := by
    intro a ha
    have hal (i : Fin 3) : a ∈ H i := by
      fin_cases i
      · exact ha.1.1.1
      · exact ha.1.1.2
      · exact ha.1.2.2
    apply cubic_zero_of_three_factors l u hu (F.curryLeft a) _ ha.2
    intro i
    have hl : l i≠0 := by
      intro he
      have h := hu i i
      simp [he] at h
    exact (mem_wedge_radical hl (hn i) (hal i)).2
  have hcap := codim_antitone hKR
  have hdim := codim_dimension_formula K t.ker
  omega


omit [FiniteDimensional 𝔽 V] in
theorem wedge_radical_of_annihilator {d : ℕ} (F : Form V (d+1)) (l : Module.Dual 𝔽 V)
    (hl : radical F ≤ l.ker) : radical F ≤ radical (wedge l F) := by
  intro a ha
  apply AlternatingMap.ext
  intro v
  change wedge l F (Fin.cons a v)=0
  rw [wedge_cons,show l a=0 from hl ha,zero_mul,zero_add,mem_radical.mp ha,wedge_apply]
  simp

theorem wedge_of_simple_annihilator {d : ℕ} {F : Form V (d+1)} (h : IsSimple F)
    {l : Module.Dual 𝔽 V} (hl : radical F ≤ l.ker) : wedge l F=0 := by
  by_contra hn
  have hh := order_le_codim_radical _ hn
  have hh' := codim_antitone (wedge_radical_of_annihilator F l hl)
  rw [h.2] at hh'
  omega

theorem covectors_of_radical_two (K : Submodule 𝔽 V) (hk : codim K=2) :
    ∃ l m : Module.Dual 𝔽 V, l≠0 ∧ m≠0 ∧ l+m≠0 ∧ K≤l.ker ∧ K≤m.ker := by
  obtain ⟨π,hπ,he⟩ := ClassicalPhases.quotient_with_kernel K hk
  let l := (LinearMap.proj (R:=𝔽) (φ:=fun _ : Fin 2 => 𝔽) 0).comp π
  let m := (LinearMap.proj (R:=𝔽) (φ:=fun _ : Fin 2 => 𝔽) 1).comp π
  obtain ⟨x,hx⟩ := hπ ![1,0]
  obtain ⟨y,hy⟩ := hπ ![0,1]
  have h₁ : l x=1 := congrFun hx 0
  have h₂ : m x=0 := congrFun hx 1
  have h₃ : m y=1 := congrFun hy 1
  refine ⟨l,m,fun hz => ?_,fun hz => ?_,fun hz => ?_,?_,?_⟩
  · simp [hz] at h₁
  · simp [hz] at h₃
  · have hh := LinearMap.congr_fun hz x
    simp only [LinearMap.add_apply,h₁,h₂,add_zero,LinearMap.zero_apply] at hh
    exact one_ne_zero hh
  · intro a ha
    rw [←he] at ha
    exact congrFun (LinearMap.mem_ker.mp ha) 0
  · intro a ha
    rw [←he] at ha
    exact congrFun (LinearMap.mem_ker.mp ha) 1

/-- A cubic in five essential variables with a simple quadratic contraction
has a linear factor in the covector support of that contraction. -/
theorem basic_factor_at_simple (G : Form V 3) (hg : codim (radical G)=5) {a : V}
    (hq : IsSimple (G.curryLeft a)) :
    ∃ l : Module.Dual 𝔽 V, l≠0 ∧ radical (G.curryLeft a) ≤ l.ker ∧ wedge l G=0 := by
  let J := radical G ⊔ Submodule.span 𝔽 {a}
  have hJ : codim J=4 := by
    have h := codim_add_finrank J
    change codim J + Module.finrank 𝔽 ↥(radical G ⊔ Submodule.span 𝔽 {a})=_ at h
    rw [Submodule.finrank_sup_span_singleton (show a ∉ radical G from hq.1)] at h
    have hh := codim_add_finrank (radical G)
    omega
  have hle (l : Module.Dual 𝔽 V) (hl : radical (G.curryLeft a) ≤ l.ker) :
      J ≤ radical (wedge l G) := by
    apply sup_le (wedge_radical_of_annihilator G l ((radical_le_contract G a).trans hl))
    apply (Submodule.span_singleton_le_iff_mem ..).mpr
    apply AlternatingMap.ext
    intro v
    change wedge l G (Fin.cons a v)=0
    have ha : l a=0 := hl (G.curryLeft_same a)
    rw [wedge_cons,ha,zero_mul,zero_add,wedge_of_simple_annihilator hq hl,zero_apply]
  have hsimple (l : Module.Dual 𝔽 V) (hl : radical (G.curryLeft a) ≤ l.ker) (hn : wedge l G≠0) :
      IsSimple (wedge l G) ∧ radical (wedge l G)=J := by
    have h := hle l hl
    have hdim := (codim_antitone h).antisymm (hJ.trans_le (order_le_codim_radical _ hn))
    exact ⟨⟨hn,hdim.trans hJ⟩,(codim_eq_of_le h hdim.symm).symm⟩
  obtain ⟨l,m,hl,hm,hlm,hL,hM⟩ := covectors_of_radical_two _ hq.2
  by_cases h₁ : wedge l G=0
  · exact ⟨l,hl,hL,h₁⟩
  by_cases h₂ : wedge m G=0
  · exact ⟨m,hm,hM,h₂⟩
  obtain ⟨hs₁,hr₁⟩ := hsimple l hL h₁
  obtain ⟨hs₂,hr₂⟩ := hsimple m hM h₂
  have he := eq_of_simple_radical_eq _ _ hs₁ hs₂ (hr₁.trans hr₂.symm)
  refine ⟨l+m,hlm,?_,?_⟩
  · intro x hx
    change l x+m x=0
    rw [show l x=0 from hL hx,show m x=0 from hM hx,zero_add]
  · change wedgeFamily G (l+m)=0
    rw [map_add]
    change wedge l G + wedge m G=0
    rw [he]
    ext v
    exact CharTwo.add_self_eq_zero _

omit [FiniteDimensional 𝔽 V] in
theorem wedge_radical_iff {d : ℕ} (l : Module.Dual 𝔽 V) {a : V} (ha : l a=0)
    (F : Form V (d+1)) : a∈radical (wedge l F) ↔ wedge l (F.curryLeft a)=0 := by
  have he : (wedge l F).curryLeft a = wedge l (F.curryLeft a) := by
    ext v
    change wedge l F (Fin.cons a v) = _
    rw [wedge_cons,ha,zero_mul,zero_add]
  rw [mem_radical,he]

end AffineEvenCounts.AlternatingForms.QuarticIncidence
