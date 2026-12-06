module

public import CubicSingleton
public import CubicFourRowCore
import Mathlib.Tactic.LinearCombination

/-! Affine changes of the linear twist in a singleton representation
of a cubic with a three-dimensional essential quotient. -/

@[expose] public section
namespace AffineEvenCounts.CubicSimpleSlices
open scoped BigOperators Classical
open CubicEight CubicFourRowCore CubicRows CubicSingleton ClassicalPhases AlternatingForms BasicCubic
local notation "𝔽" => ZMod 2
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]

private def moment (f : E → 𝔽) : E := ∑ x, f x • x

private theorem moment_add (f g : E → 𝔽) : moment (fun x => f x+g x)=moment f+moment g := by
  simp only [moment,add_smul,Finset.sum_add_distrib]

private theorem moment_spike (p : E) : moment (spike p)=p := by
  simp [moment,spike,ite_smul]

private theorem affine_moment {f : E → 𝔽} (hf : HasDegreeLE 1 f) : moment f=0 := by
  let l := SmallSupport.linearPart f hf
  let u : E := fun i => l (Pi.single i 1)
  have form (x : E) : f x=(∑ i,x i*u i)+f 0 := by
    have decomp : x=∑ i : Fin 3,x i • Pi.single i 1 := by
      rw [← Finset.univ_sum_single x]
      congr 1; funext i
      rw [Finset.univ_sum_single]
      ext j; by_cases e : i=j <;> simp [e]
    have he : l x=∑ i,x i*u i := by
      calc
        l x = l (∑ i : Fin 3,x i • Pi.single i 1) := congrArg l decomp
        _ = _ := by simp [u,smul_eq_mul]
    rw [← he]; exact (sub_add_cancel _ _).symm
  rw [funext form]
  exact (show ∀ (a : E) (b : 𝔽),moment (fun x => (∑ i,x i*a i)+b)=0 by decide +kernel) u (f 0)

omit [Fintype W] in
private theorem difference {f : W → 𝔽} (hf : HasDegreeLE 3 f) (π : W →ₗ[𝔽] E)
    (s : E →ₗ[𝔽] W) (hs : ∀ x,π (s x)=x) (hk : π.ker≤radical (bitForm hf)) :
    HasDegreeLE 2 (fun x => f x-f (s (π x))) := by
  have hc := SmallSupport.degree_comp hf (s.comp π).toAddMonoidHom
  apply (bitForm_eq_iff hf hc).mp
  rw [CommonCubic.form_comp hf (s.comp π)]
  apply AlternatingMap.ext; intro u
  apply apply_eq_of_sub_mem_radical
  intro i
  apply hk
  change π (u i-s (π (u i)))=0
  rw [map_sub,hs,sub_self]

omit [Fintype W] in
private noncomputable def slope (T : Form W 2) (Y : Submodule 𝔽 W) (s : E →ₗ[𝔽] W) :
    Y →ₗ[𝔽] Walsh.Dual E where
  toFun z := (pairLinear T z.val).comp s
  map_add' u v := by
    apply LinearMap.ext; intro e
    change pairLinear T (u.val+v.val) (s e)=pairLinear T u.val (s e)+pairLinear T v.val (s e)
    simp only [pairLinear_apply]
    change (T.curryLeft (u.val+v.val)) _= (T.curryLeft u.val) _+(T.curryLeft v.val) _
    rw [map_add]; rfl
  map_smul' b u := by
    apply LinearMap.ext; intro e
    change pairLinear T (b • u.val) (s e)=b • pairLinear T u.val (s e)
    simp only [pairLinear_apply]
    change (T.curryLeft (b • u.val)) _=b • (T.curryLeft u.val) _
    rw [map_smul]; rfl

omit [Fintype W] in
theorem one_row {f : W → 𝔽} (hf : HasDegreeLE 3 f) (π : W →ₗ[𝔽] E)
    (s : E →ₗ[𝔽] W) (hs : ∀ x,π (s x)=x) (hk : π.ker≤radical (bitForm hf))
    (hn : bitForm hf≠0) :
    ∃ (p : E) (l : Walsh.Dual E) (A : π.ker →ₗ[𝔽] Walsh.Dual E) (c : π.ker → 𝔽),
      HasDegreeLE 2 c ∧ ∀ e z,f (z.val+s e)=spike p e+(l+A z) e+c z := by
  have d := difference hf π s hs hk
  have hcut : HasDegreeLE 3 (fun x => f (s x)) := SmallSupport.degree_comp hf s.toAddMonoidHom
  have ncut : ¬ HasDegreeLE 2 (fun x => f (s x)) := by
    intro h
    apply hn
    apply (bitForm_zero_iff hf).mpr
    have hc := SmallSupport.degree_comp h π.toAddMonoidHom
    simpa using d.add hc
  obtain ⟨p,l,b,hrep⟩ := representative (ClassicalCubic.odd_of_exact hcut ncut)
  let q := fun x => f x-spike p (π x)
  have hq : HasDegreeLE 2 q := by
    have ha := (ClassicalCubic.degree_linear (l.comp π)).add (HasDegreeLE.const b 1)
    convert d.add ha.succ using 1
    funext x
    change f x-spike p (π x)=(f x-f (s (π x)))+(l (π x)+b)
    rw [hrep]; abel
  let A := slope (bitForm hq) π.ker s
  let c := fun z : π.ker => q z.val
  refine ⟨p,l,A,c,SmallSupport.degree_comp hq π.ker.subtype.toAddMonoidHom,?_⟩
  intro e z
  have eqv := polar_eval hq z.val (s e)
  have he : A z e=pair (bitForm hq) z.val (s e) := pairLinear_apply (bitForm hq) z.val (s e)
  have hq0 : q 0=b := by
    have h₀ := hrep 0
    simp only [map_zero,add_zero] at h₀
    simp only [q,map_zero,h₀]; abel
  have hqs : q (s e)=l e+b := by simp only [q,hs,hrep]; abel
  have hπ : π (z.val+s e)=e := by rw [map_add,show π z.val=0 from z.property,hs,zero_add]
  change f (z.val+s e)=spike p e+(l e+A z e)+q z.val
  rw [← he,hqs,hq0] at eqv
  change A z e=(f (z.val+s e)-spike p (π (z.val+s e)))-q z.val-(l e+b)+b at eqv
  rw [hπ] at eqv
  linear_combination -eqv

omit [Fintype W] in
theorem all_rows {f : B×W → 𝔽} (hf : HasDegreeLE 3 f)
    (π : W →ₗ[𝔽] E) (s : E →ₗ[𝔽] W) (hs : ∀ x,π (s x)=x)
    (hk : π.ker≤radical (bitForm (row_degree hf 0))) (hn : bitForm (row_degree hf 0)≠0) :
    ∃ (p : B → E) (l : B → Walsh.Dual E) (A : B → π.ker →ₗ[𝔽] Walsh.Dual E)
      (c : B → π.ker → 𝔽), (∀ i, HasDegreeLE 2 (c i)) ∧
      (∀ i e z,f (i,z.val+s e)=spike (p i) e+(l i+A i z) e+c i z) ∧
      p 0=p I+p J+p K := by
  have top (i : B) : bitForm (row_degree hf i)=bitForm (row_degree hf 0) :=
    (bitForm_eq_iff ..).mpr (row_delta hf i 0)
  choose p l A c hc he using fun i => one_row (row_degree hf i) π s hs
    (by rw [top i]; exact hk) (fun t => hn ((top i).symm.trans t))
  refine ⟨p,l,A,c,hc,he,?_⟩
  have row (i : B) : moment (fun e => f (i,s e))=p i := by
    have eqv (x : E) := he i x 0
    simp only [map_zero,add_zero,Submodule.coe_zero,zero_add] at eqv
    have ht : HasDegreeLE 1 (fun x => l i x+c i 0) :=
      (ClassicalCubic.degree_linear (l i)).add (HasDegreeLE.const _ 1)
    simp only [funext eqv,add_assoc,moment_add,moment_spike,affine_moment ht,add_zero]
  have sumRule := affine_moment (SmallSupport.degree_comp (sum_degree hf) s.toAddMonoidHom)
  change moment (fun x => f (0,s x)+f (I,s x)+f (J,s x)+f (K,s x))=0 at sumRule
  rw [moment_add,moment_add,moment_add,row,row,row,row] at sumRule
  exact (eq_neg_of_add_eq_zero_left (by rw [← add_assoc,← add_assoc]; exact sumRule)).trans
    (SmallSupport.neg_bitSpace _)

end AffineEvenCounts.CubicSimpleSlices
