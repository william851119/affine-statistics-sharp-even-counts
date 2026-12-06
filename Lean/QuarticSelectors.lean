module

public import QuarticTensor
public import DividedSquare

/-! Contractions corresponding to the three nonzero selector pairs in a
transverse quartic model. -/

@[expose] public section
namespace AffineEvenCounts.AlternatingForms.QuarticTensor
open BinaryExterior QuarticIncidence
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V] {F : Form V 4}

namespace TransverseModel

def swap (M : TransverseModel F) : TransverseModel F where
  a := M.b
  b := M.a
  x := M.t
  t := M.x
  ω := M.ω
  D := M.D
  xa := M.tb
  xb := M.ta
  ta := M.xb
  tb := M.xa
  ωrank := M.ωrank
  ωa := M.ωb
  ωb := M.ωa
  Da := M.Db
  Db := M.Da
  expansion := M.expansion.trans (by rw [wedge_comm])

def shear (M : TransverseModel F) : TransverseModel F where
  a := M.a+M.b
  b := M.b
  x := M.x
  t := M.t+M.x
  ω := M.ω
  D := M.D
  xa := by simp [M.xa,M.xb]
  xb := M.xb
  ta := by simp [M.xa,M.xb,M.ta,M.tb,CharTwo.add_self_eq_zero]
  tb := by simp [M.xb,M.tb]
  ωrank := M.ωrank
  ωa := by simp [M.ωa,M.ωb]
  ωb := M.ωb
  Da := by simp [M.Da,M.Db]
  Db := M.Db
  expansion := M.expansion.trans (by rw [wedge_add_left,wedge_add_right,wedge_twice,add_zero])

omit [Fintype V] in
theorem row (M : TransverseModel F) (v : V) :
    F.curryLeft v=M.x v • wedge M.t M.ω + wedge M.x (M.t v • M.ω +
      wedge M.t (oneForm (pairCovector M.ω v))) + M.D.curryLeft v := by
  calc F.curryLeft v=(wedge M.x (wedge M.t M.ω)+M.D).curryLeft v :=
         congrArg (fun G : Form V 4 => G.curryLeft v) M.expansion
       _ = _ := by rw [AlternatingMap.curryLeft_add,LinearMap.add_apply,curry_wedge,curry_wedge,curry_as_oneForm]

omit [Fintype V] in
theorem first_row (M : TransverseModel F) : F.curryLeft M.a=wedge M.t M.ω := by
  rw [row,←curry_as_oneForm,M.xa,M.ta,one_smul,zero_smul,M.ωa,wedge_zero_right,
    zero_add,wedge_zero_right,M.Da,add_zero,add_zero]

theorem second_row (M : TransverseModel F) : F.curryLeft M.b=wedge M.x M.ω := M.swap.first_row

theorem second_basic (M : TransverseModel F) : Basic F M.b := by
  have hrow : (F.curryLeft M.b).curryLeft M.a=M.ω := by
    rw [second_row,curry_wedge,M.xa,one_smul,M.ωa,wedge_zero_right,add_zero]
  have hω : M.ω≠0 := by
    intro hz
    have hh := M.ωrank
    rw [hz,codim_radical_zero] at hh; omega
  have hh := codim_contract_lt (F.curryLeft M.b) (show (F.curryLeft M.b).curryLeft M.a≠0 from hrow ▸ hω)
  rw [hrow,M.ωrank] at hh
  have hu := codim_radical_wedge M.x M.ω
  rw [←M.second_row,M.ωrank] at hu
  unfold Basic
  omega

omit [Fintype V] in
theorem pair_radical (M : TransverseModel F) (v : V) :
    pairCovector M.ω v M.a=0 ∧ pairCovector M.ω v M.b=0 := by
  constructor
  · change pair M.ω v M.a=0
    rw [pair_comm]
    change ((M.ω.curryLeft M.a).curryLeft v) 0=0
    rw [M.ωa]; rfl
  · change pair M.ω v M.b=0
    rw [pair_comm]
    change ((M.ω.curryLeft M.b).curryLeft v) 0=0
    rw [M.ωb]; rfl

theorem first_selector (M : TransverseModel F) {v : V} (hx : M.x v=0) (ht : M.t v=0)
    (hlam : pairCovector M.ω v≠0) (hbasic : Basic F (M.a+v)) :
    M.D.curryLeft v=0 ∨ M.D.curryLeft v=(dividedSquare M.ω).curryLeft v := by
  let lam := pairCovector M.ω v
  let c := M.a+v
  let G := F.curryLeft c
  let B := M.ω + wedge M.x (oneForm lam)
  have hxc : M.x c=1 := by simp [c,M.xa,hx]
  have htc : M.t c=0 := by simp [c,M.ta,ht]
  have hωc : M.ω.curryLeft c=oneForm lam := by simp [c,M.ωa,curry_as_oneForm M.ω v,lam]
  have hDc : M.D.curryLeft c=M.D.curryLeft v := by simp [c,M.Da]
  have hG : G=wedge M.t M.ω+wedge M.x (wedge M.t (oneForm lam))+M.D.curryLeft v := by
    rw [show G=F.curryLeft c from rfl,M.row,←curry_as_oneForm,hωc,hxc,htc,one_smul,zero_smul,zero_add,hDc]
  have hGb : G.curryLeft M.b=B := by
    change (F.curryLeft c).curryLeft M.b=_
    rw [contract_comm,M.second_row,curry_wedge,hxc,one_smul,hωc]
  have hGa : G.curryLeft M.a=wedge M.t (oneForm lam) := by
    change (F.curryLeft c).curryLeft M.a=_
    rw [contract_comm,M.first_row,curry_wedge,htc,zero_smul,zero_add,hωc]
  have hrank : codim (radical B)=4 := by
    rw [←hGb]
    change codim (radical ((F.curryLeft c).curryLeft M.b))=4
    rw [contract_comm]
    exact (basic_transverse_iff M.second_basic (fun hz=>by simp [hz] at hxc)
      (M.second_row ▸ wedge_twice M.x M.ω) c).mp hxc
  obtain ⟨l,hl,hw⟩ := basic_factor G hbasic
  have hlb : l M.b=1 := (basic_transverse_iff hbasic hl hw M.b).mpr (hGb ▸ hrank)
  have hGlue : G=wedge l B := (pair_as_wedge hlb hw).trans (congrArg (wedge l) hGb)
  have hBa : B.curryLeft M.a=oneForm lam := by
    change (M.ω+wedge M.x (oneForm lam)).curryLeft M.a=_
    rw [AlternatingMap.curryLeft_add,LinearMap.add_apply,M.ωa,zero_add,
      curry_as_oneForm,pairCovector_wedge,M.xa,one_smul,show lam M.a=0 from (M.pair_radical v).1,
      zero_smul,add_zero]
  have he : wedge M.t (oneForm lam)=l M.a • B + wedge l (oneForm lam) := by
    rw [←hGa,hGlue,curry_wedge,hBa]
  have combine : wedge (l+M.t) (oneForm lam)=l M.a • B := by
    rw [wedge_add_left,he]
    ext z
    simp only [add_apply]
    rw [add_left_comm,CharTwo.add_self_eq_zero ((wedge l (oneForm lam)) z),add_zero]
  have hla : l M.a=0 := by
    apply (show ∀ s : 𝔽,s=0 ∨ s=1 by decide) _ |>.resolve_right
    intro h
    rw [h,one_smul] at combine
    have h₁ := codim_radical_wedge (l+M.t) (oneForm lam)
    rw [combine,hrank] at h₁
    have := rank_one_form (oneForm lam)
    omega
  rw [hla,zero_smul] at combine
  have hsum : wedge M.t B = wedge M.t M.ω+wedge M.x (wedge M.t (oneForm lam)) := by
    rw [show B=M.ω+wedge M.x (oneForm lam) from rfl,wedge_add_right,wedge_comm M.t M.x]
  have hlc := wedge_one_zero (l+M.t) lam hlam combine
  rcases hlc with h|h
  · have heq : l=M.t := by ext z; exact (eq_neg_of_add_eq_zero_left (LinearMap.congr_fun h z)).trans (CharTwo.neg_eq _)
    rw [heq,hsum] at hGlue
    exact Or.inl (add_eq_left.mp (hG.symm.trans hGlue))
  · have heq : l=M.t+lam := by
      ext z
      have hh := LinearMap.congr_fun h z
      change l z+M.t z=lam z at hh
      change l z=M.t z+lam z
      rw [←hh,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
    rw [heq,wedge_add_left,hsum] at hGlue
    have hD := add_left_cancel (hG.symm.trans hGlue)
    rw [dividedSquare_curryLeft]
    apply Or.inr
    rw [hD,show B=M.ω+wedge M.x (oneForm lam) from rfl,wedge_add_right,wedge_comm lam M.x,
      wedge_one_self,wedge_zero_right,add_zero]

omit [Fintype V] in
theorem zero_row (M : TransverseModel F) {v : V} (hx : M.x v=0) (ht : M.t v=0) :
    F.curryLeft v=wedge M.x (wedge M.t (oneForm (pairCovector M.ω v)))+M.D.curryLeft v := by
  rw [M.row,hx,ht,zero_smul,zero_smul,zero_add,zero_add]

omit [Fintype V] in
theorem zero_row_at_first (M : TransverseModel F) {v : V} (ht : M.t v=0) :
    (F.curryLeft v).curryLeft M.a=wedge M.t (oneForm (pairCovector M.ω v)) := by
  rw [contract_comm,M.first_row,curry_wedge,ht,zero_smul,zero_add,curry_as_oneForm]

theorem zero_row_at_second (M : TransverseModel F) {v : V} (hx : M.x v=0) :
    (F.curryLeft v).curryLeft M.b=wedge M.x (oneForm (pairCovector M.ω v)) := by
  rw [contract_comm,M.second_row,curry_wedge,hx,zero_smul,zero_add,curry_as_oneForm]

omit [Fintype V] in
theorem zero_row_ne (M : TransverseModel F) {v : V} (ht : M.t v=0) (hlam : pairCovector M.ω v≠0) :
    F.curryLeft v≠0 := by
  intro hz
  have hh := M.zero_row_at_first ht
  rw [hz,AlternatingMap.curryLeft_zero,LinearMap.zero_apply] at hh
  rcases wedge_one_zero _ _ hlam hh.symm with hz|he
  · have hb := M.tb; rw [hz] at hb; exact zero_ne_one hb
  · have hb := M.tb; rw [he,(M.pair_radical v).2] at hb; exact zero_ne_one hb

theorem nonzero_residual_row (M : TransverseModel F) {v : V} (hx : M.x v=0) (ht : M.t v=0)
    (hlam : pairCovector M.ω v≠0) (hs : ¬ IsSimple (F.curryLeft v)) : M.D.curryLeft v≠0 := by
  intro hz
  have he := M.zero_row hx ht
  rw [hz,add_zero] at he
  apply hs
  have hn := M.zero_row_ne ht hlam
  refine ⟨hn,le_antisymm ?_ (order_le_codim_radical _ hn)⟩
  rw [he]
  have h₁ := codim_radical_wedge M.x (wedge M.t (oneForm (pairCovector M.ω v)))
  have h₂ := codim_radical_wedge M.t (oneForm (pairCovector M.ω v))
  have h₃ := rank_one_form (oneForm (pairCovector M.ω v))
  omega

theorem zero_basic (M : TransverseModel F) {v : V} (hx : M.x v=0) (ht : M.t v=0)
    (hlam : pairCovector M.ω v≠0) (hG : Basic F v) :
    wedge (pairCovector M.ω v) (M.D.curryLeft v)=0 := by
  let lam := pairCovector M.ω v
  let G := F.curryLeft v
  obtain ⟨l,hl,hw⟩ := basic_factor G hG
  have h₁ := M.zero_row_at_first ht
  have h₂ := M.zero_row_at_second hx
  have zero_side (s : V) (p : Module.Dual 𝔽 V) (h : G.curryLeft s=wedge p (oneForm lam)) : l s=0 := by
    apply (show ∀ z : 𝔽,z=0 ∨ z=1 by decide) _ |>.resolve_right
    intro he
    have hr := (basic_transverse_iff hG hl hw s).mp he
    change codim (radical (G.curryLeft s))=4 at hr
    have hm := codim_radical_wedge p (oneForm lam)
    have := rank_one_form (oneForm lam)
    rw [←h] at hm
    omega
  have hla := zero_side M.a M.t h₁
  have hlb := zero_side M.b M.x h₂
  have h': wedge l (wedge M.t (oneForm lam))=0 := h₁ ▸ wedge_contract hw hla
  have h'' := wedge_contract h' hlb
  rw [curry_as_oneForm,pairCovector_wedge,M.tb,one_smul,show lam M.b=0 from (M.pair_radical v).2,
    zero_smul,add_zero] at h''
  have he := (wedge_one_zero l lam hlam h'').resolve_left hl
  have hout : wedge lam (wedge M.x (wedge M.t (oneForm lam)))=0 := by
    rw [wedge_comm lam M.x,wedge_comm lam M.t,wedge_one_self,wedge_zero_right,wedge_zero_right]
  change wedge l (F.curryLeft v)=0 at hw
  rw [he,M.zero_row hx ht,wedge_add_right,hout,zero_add] at hw
  exact hw

end TransverseModel
end AffineEvenCounts.AlternatingForms.QuarticTensor
