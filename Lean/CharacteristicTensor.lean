module

public import RankOneTop
public import PurePowerLift
public import AlternatingForms
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Characteristic identity and the essential binary two-space in §5.1 of
the all-even manuscript. -/

@[expose] public section
namespace AffineEvenCounts.CharacteristicTensor

local notation "𝔽" => ZMod 2
local notation "𝕋" => AddCircle (1 : ℝ)
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] {m : ℕ}

def IsSymmetric {n : ℕ} (F : RankOneTop.Form V n) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) v, F (v ∘ σ) = F v

def IsCharacteristic (F : RankOneTop.Form V (m+2)) (e : V) : Prop :=
  ∀ (v : V) (z : Fin m → V), F (Fin.cons v (Fin.cons v z)) = F (Fin.cons e (Fin.cons v z))

theorem top_characteristic {P : V → 𝕋} (e : V) (he : ∀ x, P (x+e)=P e-P x)
    (hd : HasDegreeLE (m+2) (fun x => P x+P x)) : IsCharacteristic (TopForm.multilinear hd) e := by
  let D := fun x => P x+P x
  have hD (x : V) : D (x+e)=D e-D x := by simp only [D,he]; abel
  intro v z
  have heq : diff v (diff v D) = diff v (diff e D) := by
    funext x
    rw [diff_twice TopForm.binary_add_self]
    simp only [diff,hD]
    abel
  change TopForm.bit (cubeDiff (List.ofFn (Fin.cons v (Fin.cons v z))) D 0) =
    TopForm.bit (cubeDiff (List.ofFn (Fin.cons e (Fin.cons v z))) D 0)
  simp only [List.ofFn_cons,cubeDiff,heq]

private theorem two_perm {α : Type*} [DecidableEq α] {a b i j : α} (hab : a≠b) (hij : i≠j) :
    ∃ σ : Equiv.Perm α, σ a=i ∧ σ b=j := by
  let s := Equiv.swap a i
  have hs : s a=i := Equiv.swap_apply_left _ _
  have ha : a ≠ s.symm j := by
    intro h
    have hh := congrArg s h
    rw [hs,s.apply_symm_apply] at hh
    exact hij hh
  let t := Equiv.swap b (s.symm j)
  exact ⟨t.trans s, by change s (t a)=i; rw [show t a=a from Equiv.swap_apply_of_ne_of_ne hab ha,hs],
    by change s (t b)=j; rw [show t b=s.symm j from Equiv.swap_apply_left _ _,s.apply_symm_apply]⟩

/-- Symmetry lets us evaluate the form with any two distinct labeled
arguments in the first two slots. -/
theorem two_front {F : RankOneTop.Form V (m+2)} (symm : IsSymmetric F)
    (v : Fin (m+2) → V) {i j : Fin (m+2)} (hij : i≠j) :
    ∃ z : Fin m → V, F v = F (Fin.cons (v i) (Fin.cons (v j) z)) := by
  have h01 : (0 : Fin (m+2)) ≠ Fin.succ 0 := (Fin.succ_ne_zero _).symm
  obtain ⟨σ,hσ,hσ'⟩ := two_perm h01 hij
  let w := v ∘ σ
  have hw : w 0=v i := congrArg v hσ
  have hw' : Fin.tail w 0=v j := congrArg v hσ'
  refine ⟨Fin.tail (Fin.tail w), (symm σ v).symm.trans ?_⟩
  apply congrArg F
  rw [← hw, ← hw', Fin.cons_self_tail, Fin.cons_self_tail]

theorem characteristic_external [FiniteDimensional 𝔽 V] {F : RankOneTop.Form V (m+3)}
    (hn : F≠0) (symm : IsSymmetric F) (e : V) (hc : IsCharacteristic F e)
    (hr : AlternatingForms.codim F.curryLeft.ker ≤ 2) : e ∉ F.curryLeft.ker := by
  intro he
  let G : AlternatingForms.Form V (m+3) :=
    { toMultilinearMap := F
      map_eq_zero_of_eq' := by
        intro v i j hv hij
        obtain ⟨z,hz⟩ := two_front symm v hij
        change F v=0
        rw [hz,hv,hc]
        exact MultilinearMap.congr_fun (show F.curryLeft e=0 from he) (Fin.cons (v j) z) }
  have hg : G≠0 := fun h => hn (congrArg AlternatingMap.toMultilinearMap h)
  have hk : AlternatingForms.radical G = F.curryLeft.ker := by
    ext x
    constructor
    · intro hx
      ext u
      exact congrArg (fun A : AlternatingForms.Form V (m+2) => A u) hx
    · intro hx
      apply AlternatingMap.ext
      intro u
      exact MultilinearMap.congr_fun (show F.curryLeft x=0 from hx) u
  have h := AlternatingForms.order_le_codim_radical G hg
  rw [hk] at h
  omega

private def add_first : (𝔽 × 𝔽) ≃ₗ[𝔽] (𝔽 × 𝔽) where
  toFun := fun x => (x.1+x.2,x.2)
  invFun := fun x => (x.1+x.2,x.2)
  left_inv := by decide
  right_inv := by decide
  map_add' := by decide
  map_smul' := by decide

private def add_second : (𝔽 × 𝔽) ≃ₗ[𝔽] (𝔽 × 𝔽) where
  toFun := fun x => (x.1,x.1+x.2)
  invFun := fun x => (x.1,x.1+x.2)
  left_inv := by decide
  right_inv := by decide
  map_add' := by decide
  map_smul' := by decide

private theorem pair_align (v : 𝔽 × 𝔽) (hv : v≠0) :
    ∃ f : (𝔽 × 𝔽) ≃ₗ[𝔽] (𝔽 × 𝔽), f v = (1,1) := by
  rcases v with ⟨a,b⟩
  have bits : ∀ x : 𝔽, x=0 ∨ x=1 := by decide
  rcases bits a with rfl | rfl <;> rcases bits b with rfl | rfl
  · exact False.elim (hv rfl)
  · exact ⟨add_first, by decide⟩
  · exact ⟨add_second, by decide⟩
  · exact ⟨LinearEquiv.refl _ _, rfl⟩

theorem paired_quotient [FiniteDimensional 𝔽 V] (K : Submodule 𝔽 V)
    (hk : AlternatingForms.codim K=2) (e : V) (he : e∉K) :
    ∃ π : V →ₗ[𝔽] 𝔽 × 𝔽, Function.Surjective π ∧ π.ker=K ∧ π e=(1,1) := by
  have hdim : Module.finrank 𝔽 (𝔽 × 𝔽) = 2 := by rw [Module.finrank_prod,Module.finrank_self]
  obtain ⟨f : (V ⧸ K) ≃ₗ[𝔽] 𝔽 × 𝔽⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (hk.trans hdim.symm)
  obtain ⟨t,ht⟩ := pair_align (f (K.mkQ e)) (by simpa using he)
  let g := f.trans t
  refine ⟨g.toLinearMap.comp K.mkQ, g.surjective.comp K.mkQ_surjective, ?_,ht⟩
  ext x
  simp

private theorem ignores_kernel {F : RankOneTop.Form V (m+1)} (symm : IsSymmetric F)
    (x y : Fin (m+1) → V) (h : ∀ i, x i-y i ∈ F.curryLeft.ker) : F x=F y := by
  classical
  let z := fun i => x i-y i
  have he : x=y+z := by funext i; simp [z]
  rw [he,F.map_add_univ,Finset.sum_eq_single Finset.univ]
  · simp
  · intro s _ hs
    obtain ⟨i,hi⟩ := Classical.not_forall.mp (fun hh => hs (Finset.eq_univ_iff_forall.mpr hh))
    exact RankOneTop.vanishes symm _ i (by simpa only [Finset.piecewise, ite_eq_right hi] using h i)
  · simp

/-- In the quotient choose u,w with e=u+w. The characteristic relation
makes every mixed coefficient vanish. Each remaining pure coefficient is
nonzero because both quotient directions lie outside the radical. -/
theorem two_powers [FiniteDimensional 𝔽 V] {F : RankOneTop.Form V (m+3)} (hn : F≠0)
    (symm : IsSymmetric F) (e : V) (hc : IsCharacteristic F e)
    (hr : AlternatingForms.codim F.curryLeft.ker = 2) :
    ∃ (L M : V →ₗ[𝔽] 𝔽), L e=1 ∧ M e=1 ∧ Function.Surjective (L.prod M) ∧
      ∀ x : Fin (m+3) → V, F x = (∏ i, L (x i)) + ∏ i, M (x i) := by
  classical
  obtain ⟨π,hs,hker,he⟩ := paired_quotient _ hr e (characteristic_external hn symm e hc hr.le)
  let L := (LinearMap.fst 𝔽 𝔽 𝔽).comp π
  let M := (LinearMap.snd 𝔽 𝔽 𝔽).comp π
  have hL (x : V) : L x = (π x).1 := rfl
  have hM (x : V) : M x = (π x).2 := rfl
  obtain ⟨u,hu⟩ := hs (1,0)
  let w := e-u
  have hw : π w=(0,1) := by simp [w,he,hu]
  have hmix (z : Fin (m+1) → V) : F (Fin.cons w (Fin.cons u z))=0 := by
    change F.curryLeft (e-u) (Fin.cons u z)=0
    rw [map_sub]
    change F (Fin.cons e (Fin.cons u z)) - F (Fin.cons u (Fin.cons u z)) = 0
    rw [hc,sub_self]
  let A := F (fun _ => u)
  let B := F (fun _ => w)
  have formula (x : Fin (m+3) → V) : F x = (∏ i, L (x i))*A + (∏ i, M (x i))*B := by
    let a := fun i => L (x i) • u
    let b := fun i => M (x i) • w
    have hz (i) : x i-(a+b) i ∈ F.curryLeft.ker := by
      rw [← hker,LinearMap.mem_ker,map_sub,sub_eq_zero]
      change π (x i) = π (L (x i) • u + M (x i) • w)
      simp [hu,hw,hL,hM]
    rw [ignores_kernel symm x (a+b) hz, F.map_add_univ]
    have hpiece (s : Finset (Fin (m+3))) (hs0 : s≠∅) (hs1 : s≠Finset.univ) :
        F (s.piecewise a b)=0 := by
      obtain ⟨i,hi⟩ := Classical.not_forall.mp (fun hh => hs1 (Finset.eq_univ_iff_forall.mpr hh))
      obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr hs0
      have hij : i≠j := fun hh => hi (hh ▸ hj)
      let dir := fun k => if k∈s then u else w
      let coeff := fun k => if k∈s then L (x k) else M (x k)
      have hp : s.piecewise a b = fun k => coeff k • dir k := by
        funext k; by_cases h : k∈s <;> simp [a,b,dir,coeff,Finset.piecewise,h]
      obtain ⟨z,hz⟩ := two_front symm dir hij
      have hd : F dir=0 := by simpa only [dir,ite_eq_right hi,ite_eq_left hj,hmix] using hz
      rw [hp,F.map_smul_univ,hd,smul_zero]
    have hall (s : Finset (Fin (m+3))) :
        F (s.piecewise a b) = (if s=Finset.univ then F a else 0) + (if s=∅ then F b else 0) := by
      by_cases h : s=Finset.univ
      · subst s; simp [Finset.univ_nonempty.ne_empty]
      · by_cases h' : s=∅
        · subst s; simp [h]
        · simp [hpiece s h' h,h,h']
    simp only [hall,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [show F a = (∏ i, L (x i))*A from F.map_smul_univ _ _,
        show F b = (∏ i, M (x i))*B from F.map_smul_univ _ _]
  have coefficients (q : V) (hq : π q ≠ 0) :
      ¬(∀ v : Fin (m+2) → V, F (Fin.cons q v)=0) := by
    intro h
    apply hq
    change q∈π.ker
    rw [hker,LinearMap.mem_ker]
    ext v; exact h v
  have hA : A≠0 := by
    intro ha
    apply coefficients u (by rw [hu]; decide)
    intro v
    simp [formula (Fin.cons u v),Fin.prod_univ_succ,hL,hM,hu,ha]
  have hB : B≠0 := by
    intro hb
    apply coefficients w (by rw [hw]; decide)
    intro v
    simp [formula (Fin.cons w v),Fin.prod_univ_succ,hL,hM,hw,hb]
  have bits : ∀ z : 𝔽, z=0 ∨ z=1 := by decide
  refine ⟨L,M,congrArg Prod.fst he,congrArg Prod.snd he,hs,fun x => ?_⟩
  simpa only [(bits A).resolve_left hA, (bits B).resolve_left hB, mul_one] using formula x

end AffineEvenCounts.CharacteristicTensor
