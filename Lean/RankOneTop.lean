module

public import TopForm
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A symmetric binary multilinear form with a hyperplane as its radical is
a pure tensor power of the quotient functional. -/

@[expose] public section
namespace AffineEvenCounts.RankOneTop

local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] {m : ℕ}
abbrev Form (V : Type*) [AddCommGroup V] [Module 𝔽 V] (r : ℕ) :=
  (Fin r → V) →ₘₗ[𝔽] 𝔽

theorem exists_functional [FiniteDimensional 𝔽 V] (K : Submodule 𝔽 V)
    (hk : Module.finrank 𝔽 (V ⧸ K) = 1) :
    ∃ (L : V →ₗ[𝔽] 𝔽) (e : V), L.ker = K ∧ L e=1 := by
  obtain ⟨f : (V ⧸ K) ≃ₗ[𝔽] 𝔽⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (hk.trans (Module.finrank_self 𝔽).symm)
  obtain ⟨e,he⟩ := K.mkQ_surjective (f.symm 1)
  refine ⟨f.toLinearMap.comp K.mkQ, e, ?_, by simp [he]⟩
  ext x
  simp

/-- Values of a symmetric form vanish as soon as any argument belongs to
its first-coordinate radical. -/
theorem vanishes {F : Form V (m+1)}
    (symm : ∀ (σ : Equiv.Perm (Fin (m+1))) v, F (v ∘ σ) = F v)
    (v : Fin (m+1) → V) (i : Fin (m+1)) (hi : v i ∈ F.curryLeft.ker) : F v=0 := by
  classical
  let σ := Equiv.swap 0 i
  let w := v ∘ σ
  have h0 : w 0 = v i := by simp [w, σ]
  have h : F.curryLeft (w 0) = 0 := h0 ▸ hi
  rw [← symm σ v]
  change F w=0
  rw [← Fin.cons_self_tail w]
  exact MultilinearMap.congr_fun h (Fin.tail w)

theorem pure_power {F : Form V (m+1)} (hn : F≠0)
    (symm : ∀ (σ : Equiv.Perm (Fin (m+1))) v, F (v ∘ σ) = F v)
    (L : V →ₗ[𝔽] 𝔽) (e : V) (he : L e=1) (hk : L.ker = F.curryLeft.ker) :
    ∀ v : Fin (m+1) → V, F v = ∏ i, L (v i) := by
  classical
  have formula (v : Fin (m+1) → V) : F v = (∏ i, L (v i)) * F (fun _ => e) := by
    let g := fun i => L (v i) • e
    let h := fun i => v i - g i
    have hh (i : Fin (m+1)) : h i ∈ F.curryLeft.ker := by
      rw [← hk]
      simp [h, g, LinearMap.mem_ker, he]
    have hv : v = g+h := by funext i; simp [h]
    calc
      F v = F (g+h) := congrArg F hv
      _ = ∑ s : Finset (Fin (m+1)), F (s.piecewise g h) := F.map_add_univ g h
      _ = F g := by
        rw [Finset.sum_eq_single Finset.univ]
        · simp
        · intro s _ hs
          obtain ⟨i,hi⟩ := Classical.not_forall.mp (fun hall => hs (Finset.eq_univ_iff_forall.mpr hall))
          exact vanishes symm _ i (by simpa [Finset.piecewise, hi] using hh i)
        · simp
      _ = _ := by simpa [g, smul_eq_mul] using F.map_smul_univ (fun i => L (v i)) (fun _ => e)
  have hnval : F (fun _ => e) ≠ 0 := by
    intro hz
    apply hn
    ext v
    rw [formula v, hz, mul_zero]; rfl
  have ho : F (fun _ => e) = 1 :=
    ((show ∀ b : 𝔽, b=0 ∨ b=1 by decide) _).resolve_left hnval
  intro v
  simpa only [ho, mul_one] using formula v

end AffineEvenCounts.RankOneTop
