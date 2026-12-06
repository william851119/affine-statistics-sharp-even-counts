module

public import ClassicalIndicator
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Determinant

/-! Dimension and radical descent for alternating forms on binary vector spaces. -/

@[expose] public section
namespace AffineEvenCounts.AlternatingForms.BinaryExterior
local notation "𝔽" => ZMod 2
variable {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]

theorem radical_pullback {n : ℕ} (G : Form V (n+1)) (π : W →ₗ[𝔽] V) (hs : Function.Surjective π) :
    radical (G.compLinearMap π) = (radical G).comap π := by
  ext w
  change (G.compLinearMap π).curryLeft w=0 ↔ G.curryLeft (π w)=0
  rw [AlternatingMap.curryLeft_compLinearMap]
  constructor
  · intro h
    ext v
    choose t ht using hs
    have he := AlternatingMap.congr_fun h (t ∘ v)
    simpa [Function.comp_def,ht] using he
  · intro h; simp [h]

theorem codim_comap_surjective [FiniteDimensional 𝔽 V] [FiniteDimensional 𝔽 W]
    (K : Submodule 𝔽 V) (π : W →ₗ[𝔽] V) (hs : Function.Surjective π) :
    codim (K.comap π) = codim K := by
  let f := K.mkQ.comp π
  have hf : Function.Surjective f := K.mkQ_surjective.comp hs
  have hk : f.ker = K.comap π := by
    ext x; simp [f,LinearMap.mem_ker,Submodule.Quotient.mk_eq_zero]
  unfold codim
  rw [← hk,f.quotKerEquivOfSurjective hf |>.finrank_eq]

theorem codim_radical_pullback [FiniteDimensional 𝔽 V] [FiniteDimensional 𝔽 W]
    {n : ℕ} (G : Form V (n+1)) (π : W →ₗ[𝔽] V) (hs : Function.Surjective π) :
    codim (radical (G.compLinearMap π))=codim (radical G) := by
  rw [radical_pullback G π hs,codim_comap_surjective _ π hs]

/-- Explicit descent of an alternating form to its essential binary coordinate space. -/
theorem essential_model [FiniteDimensional 𝔽 V] {n d : ℕ}
    (F : Form V (n+1)) (h : codim (radical F)=d) :
    ∃ (π : V →ₗ[𝔽] Point d) (G : Form (Point d) (n+1)), Function.Surjective π ∧
      π.ker=radical F ∧ F=G.compLinearMap π ∧ radical G=⊥ := by
  obtain ⟨π,hπ,hk⟩ := ClassicalPhases.quotient_with_kernel (radical F) h
  obtain ⟨s,hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  let G := F.compLinearMap s
  have he : F=G.compLinearMap π := by
    ext v
    apply apply_eq_of_sub_mem_radical
    intro i
    rw [←hk,LinearMap.mem_ker,map_sub]
    change π (v i)-π (s (π (v i)))=0
    rw [show π (s (π (v i)))=π (v i) from LinearMap.congr_fun hs _,sub_self]
  refine ⟨π,G,hπ,hk,he,?_⟩
  apply le_antisymm _ bot_le
  intro w hw
  obtain ⟨v,rfl⟩ := hπ w
  have hv : v ∈ radical (G.compLinearMap π) := by rw [radical_pullback G π hπ]; exact hw
  rw [←he,←hk] at hv
  exact hv

theorem finrank_forms [FiniteDimensional 𝔽 V] (k : ℕ) :
    Module.finrank 𝔽 (Form V k) = (Module.finrank 𝔽 V).choose k := by
  rw [exteriorPower.alternatingMapLinearEquiv.finrank_eq, Subspace.dual_finrank_eq,exteriorPower.finrank_eq]

theorem no_one_extra_dimension {n : ℕ} [FiniteDimensional 𝔽 V] {F : Form V (n+1)} :
    codim (radical F) ≠ n+2 := by
  intro h
  obtain ⟨_,G,_,_,_,hG⟩ := essential_model F h
  let e := Pi.basisFun 𝔽 (Fin (n+2))
  let D : Form (Point (n+2)) (n+2) := e.det
  have hn : D≠0 := e.det_ne_zero
  have hr : radical D=⊥ := by
    have h1 := order_le_codim_radical D hn
    have h2 := codim_add_finrank (radical D)
    rw [show Module.finrank 𝔽 (Point (n+2))=n+2 from Module.finrank_fin_fun 𝔽] at h2
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hinj : Function.Injective D.curryLeft := LinearMap.ker_eq_bot.mp hr
  have hdim : Module.finrank 𝔽 (Point (n+2)) = Module.finrank 𝔽 (Form (Point (n+2)) (n+1)) := by
    rw [finrank_forms, show Module.finrank 𝔽 (Point (n+2))=n+2 from Module.finrank_fin_fun 𝔽,
      Nat.choose_symm_of_eq_add (by omega : n+2=(n+1)+1), Nat.choose_one_right]
  have fin : FiniteDimensional 𝔽 (Form (Point (n+2)) (n+1)) :=
    Module.Finite.of_injective (exteriorPower.alternatingMapLinearEquiv.toLinearMap) (LinearEquiv.injective _)
  obtain ⟨a,ha⟩ := (LinearEquiv.ofInjectiveOfFinrankEq D.curryLeft hinj hdim).surjective G
  change D.curryLeft a=G at ha
  have haz : a∈radical G := ha ▸ D.curryLeft_same a
  rw [hG,Submodule.mem_bot] at haz
  subst a
  have hG0 : G=0 := by simpa using ha.symm
  have htop : radical G=⊤ := by simp [hG0,radical]
  have hne : (⊤ : Submodule 𝔽 (Point (n+2))) ≠ ⊥ := top_ne_bot
  exact hne (htop.symm.trans hG)

end AffineEvenCounts.AlternatingForms.BinaryExterior

