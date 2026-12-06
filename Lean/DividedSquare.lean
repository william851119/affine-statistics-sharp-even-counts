module

public import BinaryExterior

/-! The quadratic divided square of a binary alternating bilinear form. -/

@[expose] public section
open scoped BigOperators
namespace AffineEvenCounts.AlternatingForms.BinaryExterior
open QuarticIncidence
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

def pair (B : Form V 2) (a b : V) : 𝔽 := ((B.curryLeft a).curryLeft b) 0

theorem pair_comm (B : Form V 2) (a b : V) : pair B a b = pair B b a :=
  AlternatingMap.congr_fun (contract_comm B a b) 0

@[simp] theorem pair_self (B : Form V 2) (a : V) : pair B a a=0 := by
  simp [pair,AlternatingMap.curryLeft_same]

@[simp] theorem pair_add_first (B : Form V 2) (a b c : V) :
    pair B (a+b) c=pair B a c + pair B b c := by simp [pair]

@[simp] theorem pair_add_second (B : Form V 2) (a b c : V) :
    pair B a (b+c)=pair B a b + pair B a c := by simp [pair]

@[simp] theorem pair_smul_first (B : Form V 2) (s : 𝔽) (a b : V) :
    pair B (s•a) b=s*pair B a b := by simp [pair]

@[simp] theorem pair_smul_second (B : Form V 2) (s : 𝔽) (a b : V) :
    pair B a (s•b)=s*pair B a b := by simp [pair]

def pfaffianValue (B : Form V 2) (v : Fin 4→V) : 𝔽 :=
  pair B (v 0) (v 1)*pair B (v 2) (v 3) + pair B (v 0) (v 2)*pair B (v 1) (v 3) +
  pair B (v 0) (v 3)*pair B (v 1) (v 2)

/-- The evaluation on four vectors is the sum of the three pairings of those vectors. -/
def dividedSquare (B : Form V 2) : Form V 4 where
  toFun := pfaffianValue B
  map_update_add' := by
    intro d
    have hd : d=instDecidableEqFin 4 := Subsingleton.elim _ _
    subst d
    intro v i a b
    fin_cases i <;> simp [pfaffianValue,Function.update,Fin.isValue] <;> ring
  map_update_smul' := by
    intro d
    have hd : d=instDecidableEqFin 4 := Subsingleton.elim _ _
    subst d
    intro v i s a
    fin_cases i <;> simp [pfaffianValue,Function.update,Fin.isValue] <;> ring
  map_eq_zero_of_eq' v i j he hij := by
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals simp only [Fin.isValue,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] at he
    all_goals simp only [pfaffianValue,he,pair_self,pair_comm,mul_comm,zero_mul,zero_add,add_zero,
      CharTwo.add_self_eq_zero]
    all_goals
      apply (show ∀ p q r s : 𝔽, p=s → q=r → p*q+r*s=0 from fun p q _ _ hp hq=> by
        rw [←hp,←hq,mul_comm q,CharTwo.add_self_eq_zero])
    all_goals first | rfl | exact pair_comm _ _ _

def pairCovector (B : Form V 2) (a : V) : Module.Dual 𝔽 V where
  toFun := pair B a
  map_add' := pair_add_second B a
  map_smul' s b := pair_smul_second B s a b

theorem pair_apply (B : Form V 2) (v : Fin 2→V) : B v=pair B (v 0) (v 1) := by
  apply congrArg B
  funext i
  fin_cases i <;> rfl

theorem oneForm_apply (l : Module.Dual 𝔽 V) (v : Fin 1→V) : oneForm l v=l (v 0) := rfl

theorem curry_as_oneForm (B : Form V 2) (a : V) : B.curryLeft a=oneForm (pairCovector B a) := by
  ext v
  change B (Fin.cons a v)=pair B a (v 0)
  exact pair_apply B (Fin.cons a v)

theorem pair_oneForm (l m : Module.Dual 𝔽 V) (a b : V) :
    pair (wedge l (oneForm m)) a b=l a*m b+l b*m a := by
  change wedge l (oneForm m) (Fin.cons a (Fin.cons b 0))=_
  simp only [wedge_apply,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

theorem pairCovector_wedge (l m : Module.Dual 𝔽 V) (a : V) :
    pairCovector (wedge l (oneForm m)) a=l a • m + m a • l := by
  ext b
  change pair (wedge l (oneForm m)) a b=_
  rw [pair_oneForm]
  change _ = l a*m b+m a*l b
  rw [mul_comm (m a)]

theorem wedge_one_zero (l m : Module.Dual 𝔽 V) (hm : m≠0) (h : wedge l (oneForm m)=0) :
    l=0 ∨ l=m := by
  obtain ⟨a,ha⟩ := exists_eval_one hm
  have he (b : V) : l a*m b+l b=0 := by
    have hh := congrArg (fun B : Form V 2=>pair B a b) h
    change pair (wedge l (oneForm m)) a b=0 at hh
    simpa only [pair_oneForm,ha,mul_one] using hh
  rcases (show ∀ s : 𝔽, s=0 ∨ s=1 by decide) (l a) with hz|ho
  · exact Or.inl (LinearMap.ext fun b=>by simpa [hz] using he b)
  · exact Or.inr (LinearMap.ext fun b=>by
      have hh : m b+l b=0 := by simpa [ho] using he b
      exact (eq_neg_of_add_eq_zero_right hh).trans (CharTwo.neg_eq _))

theorem wedge_one_self (l : Module.Dual 𝔽 V) : wedge l (oneForm l)=0 := by
  ext v
  rw [pair_apply,pair_oneForm,mul_comm (l (v 1)),CharTwo.add_self_eq_zero]
  rfl

theorem wedge_one_comm (l m : Module.Dual 𝔽 V) : wedge l (oneForm m)=wedge m (oneForm l) := by
  ext v
  rw [pair_apply (wedge l _),pair_apply (wedge m _),pair_oneForm,pair_oneForm]
  ring

theorem pairCovector_add (A B : Form V 2) (v : V) :
    pairCovector (A+B) v=pairCovector A v+pairCovector B v := by
  ext w; rfl

theorem pairCovector_zero_iff (B : Form V 2) (v : V) :
    pairCovector B v=0 ↔ v∈radical B := by
  rw [mem_radical,curry_as_oneForm]
  constructor
  · rintro h; rw [h]; rfl
  · intro h
    apply LinearMap.ext
    intro w
    exact AlternatingMap.congr_fun h (fun _=>w)

theorem dividedSquare_curryLeft (B : Form V 2) (a : V) :
    (dividedSquare B).curryLeft a=wedge (pairCovector B a) B := by
  ext v
  change pfaffianValue B (Fin.cons a v)=wedge (pairCovector B a) B v
  rw [wedge_apply]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rw [pair_apply B ((0:Fin 3).removeNth v),pair_apply B ((0:Fin 2).succ.removeNth v),
    pair_apply B ((0:Fin 1).succ.succ.removeNth v)]
  change _ = pair B a (v 0)*pair B (v 1) (v 2) + (pair B a (v 1)*pair B (v 0) (v 2) +
    pair B a (v 2)*pair B (v 0) (v 1))
  exact add_assoc .. 

variable [FiniteDimensional 𝔽 V]

theorem dividedSquare_radical {B : Form V 2} (h : 4≤codim (radical B)) :
    radical (dividedSquare B)=radical B := by
  ext a
  rw [mem_radical,dividedSquare_curryLeft,←pairCovector_zero_iff]
  change wedgeFamily B (pairCovector B a)=0 ↔ pairCovector B a=0
  exact (injective_wedgeFamily_of_rank_four h).eq_iff' (map_zero _)

theorem dividedSquare_rank_four_simple {B : Form V 2} (h : codim (radical B)=4) :
    IsSimple (dividedSquare B) := by
  have hr := (congrArg codim (dividedSquare_radical h.ge)).trans h
  refine ⟨fun hz => ?_,hr⟩
  rw [hz,codim_radical_zero] at hr
  omega

/-- More than three independent covectors of a bilinear form cannot all be
factors of a nonzero cubic. Evaluation on a single nonzero cubic tuple
already separates independent factors. -/
theorem cubic_zero_of_bilinear_factors (B : Form V 2) (hB : 4≤codim (radical B)) (G : Form V 3)
    (hw : ∀ v, wedge (pairCovector B v) G=0) : G=0 := by
  by_contra hn
  obtain ⟨u,hu⟩ : ∃ u, G u≠0 := by
    by_contra! hz
    exact hn (AlternatingMap.ext hz)
  let L : V →ₗ[𝔽] Point 3 := LinearMap.pi (fun i : Fin 3=>pairCovector B (u i))
  have hk : L.ker ≤ radical B := by
    intro a ha
    apply (pairCovector_zero_iff B a).mp
    apply LinearMap.ext
    intro b
    have h := AlternatingMap.congr_fun (hw a) (Fin.cons b u)
    have h0 (i : Fin 3) : pairCovector B a (u i)=0 :=
      (pair_comm B a (u i)).trans (congrFun (show L a=0 from ha) i)
    rw [wedge_cons,wedge_apply] at h
    simp only [h0,zero_mul,Finset.sum_const_zero,add_zero,zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_right hu
  have hdim : codim L.ker≤3 := by
    unfold codim
    rw [L.quotKerEquivRange.finrank_eq]
    simpa [Point] using Submodule.finrank_le L.range
  have := codim_antitone hk
  omega

end AffineEvenCounts.AlternatingForms.BinaryExterior
