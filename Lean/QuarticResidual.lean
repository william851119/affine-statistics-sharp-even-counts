module

public import QuarticSelectors

/-! The quartic and quadratic obstructions on the common selector kernel. -/

@[expose] public section
namespace AffineEvenCounts.AlternatingForms.QuarticTensor.TransverseModel
open BinaryExterior QuarticIncidence
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V] {F : Form V 4}

def residualSpace (M : TransverseModel F) := M.x.ker ⊓ M.t.ker

def residualProjection (M : TransverseModel F) : V →ₗ[𝔽] M.residualSpace :=
  (LinearMap.id-M.x.smulRight M.a-M.t.smulRight M.b).codRestrict M.residualSpace (by
    intro v
    change M.x (v-M.x v • M.a-M.t v • M.b)=0 ∧ M.t (v-M.x v • M.a-M.t v • M.b)=0
    simp [M.xa,M.ta,M.xb,M.tb])

omit [Fintype V] in
theorem residualProjection_apply (M : TransverseModel F) (v : V) :
    (M.residualProjection v).val=v-M.x v • M.a-M.t v • M.b := rfl

omit [Fintype V] in
theorem residualProjection_inclusion (M : TransverseModel F) (v : M.residualSpace) :
    M.residualProjection v.val=v := by
  apply Subtype.ext
  rw [residualProjection_apply,show M.x v.val=0 from v.property.1,show M.t v.val=0 from v.property.2,
    zero_smul,zero_smul,sub_zero,sub_zero]

omit [Fintype V] in
theorem projected_curry (M : TransverseModel F) {n : ℕ} (G : Form V (n+1))
    (ha : G.curryLeft M.a=0) (hb : G.curryLeft M.b=0) (v : V) :
    G.curryLeft (M.residualProjection v).val=G.curryLeft v := by
  rw [residualProjection_apply,map_sub,map_sub,map_smul,map_smul,ha,hb,smul_zero,smul_zero,sub_zero,sub_zero]

omit [Fintype V] in
theorem pullback_residual (M : TransverseModel F) {n : ℕ} (G : Form V (n+1))
    (ha : G.curryLeft M.a=0) (hb : G.curryLeft M.b=0) :
    G=(restrict G M.residualSpace).compLinearMap M.residualProjection := by
  ext v
  apply apply_eq_of_sub_mem_radical
  intro i
  change G.curryLeft (v i-(M.residualProjection (v i)).val)=0
  rw [map_sub,M.projected_curry G ha hb,sub_self]

theorem residual_rank (M : TransverseModel F) {n : ℕ} (G : Form V (n+1))
    (ha : G.curryLeft M.a=0) (hb : G.curryLeft M.b=0) :
    codim (radical (restrict G M.residualSpace))=codim (radical G) := by
  rw [M.pullback_residual G ha hb] at ⊢
  conv_lhs => rw [← M.pullback_residual G ha hb]
  exact (codim_radical_pullback _ _ (fun w=>⟨w.val,M.residualProjection_inclusion w⟩)).symm

theorem D_ne_zero (M : TransverseModel F) (hs : ∀ a, ¬IsSimple (F.curryLeft a)) : M.D≠0 := by
  obtain ⟨v,hv⟩ : ∃ v, M.ω.curryLeft v≠0 := by
    by_contra! hz
    have h := M.ωrank
    rw [eq_zero_of_curryLeft hz,codim_radical_zero] at h
    omega
  let w := M.residualProjection v
  have hw : pairCovector M.ω w.val≠0 := by
    intro h
    apply hv
    rw [←M.projected_curry M.ω M.ωa M.ωb v]
    exact (pairCovector_zero_iff _ _).mp h
  intro hz
  apply M.nonzero_residual_row w.property.1 w.property.2 hw (hs w.val)
  rw [hz,AlternatingMap.curryLeft_zero,LinearMap.zero_apply]

theorem defect_nonsimple (M : TransverseModel F) (hs : ∀ a, ¬IsSimple (F.curryLeft a)) :
    ¬IsSimple (M.D+dividedSquare M.ω) := by
  let Ω := dividedSquare M.ω
  let E := M.D+Ω
  intro hE
  have hΩ : IsSimple Ω := dividedSquare_rank_four_simple M.ωrank
  have hR : radical M.ω≤radical E := by
    intro z hz
    let w := M.residualProjection z
    have hr : w.val∈radical M.ω := (M.projected_curry M.ω M.ωa M.ωb z).trans hz
    have hwΩ : w.val∈radical Ω := by rw [show radical Ω=radical M.ω from dividedSquare_radical M.ωrank.ge]; exact hr
    have hzΩ : z∈radical Ω := by rw [show radical Ω=radical M.ω from dividedSquare_radical M.ωrank.ge]; exact hz
    have hF : F.curryLeft w.val=M.D.curryLeft w.val := by
      rw [M.zero_row w.property.1 w.property.2,←curry_as_oneForm,mem_radical.mp hr,
        wedge_zero_right,wedge_zero_right,zero_add]
    have hEw : E.curryLeft w.val=F.curryLeft w.val := by
      change (M.D+Ω).curryLeft w.val=_
      rw [AlternatingMap.curryLeft_add,LinearMap.add_apply,mem_radical.mp hwΩ,add_zero,hF]
    have hn : E.curryLeft w.val=0 := by
      by_contra h
      exact hs w.val (hEw ▸ simple_contract_of_ne_zero E hE h)
    change (M.D+Ω).curryLeft z=0
    rw [AlternatingMap.curryLeft_add,LinearMap.add_apply,mem_radical.mp hzΩ,add_zero,
      ←M.projected_curry M.D M.Da M.Db z,←hF,←hEw,hn]
  have he : radical E=radical Ω := by
    rw [show radical Ω=radical M.ω from dividedSquare_radical M.ωrank.ge]
    exact (codim_eq_of_le hR (M.ωrank.trans hE.2.symm)).symm
  have heq := eq_of_simple_radical_eq E Ω hE hΩ he
  exact M.D_ne_zero hs (add_eq_right.mp heq)

theorem quadratic_witness (M : TransverseModel F) (hs : ∀ a, ¬IsSimple (F.curryLeft a))
    (hd : M.D≠dividedSquare M.ω) :
    ∃ v : M.residualSpace, wedge (pairCovector M.ω v.val) (M.D.curryLeft v.val) ≠ 0 := by
  by_contra! hz
  have allz (a : V) : wedge (pairCovector M.ω a) (M.D.curryLeft a)=0 := by
    have h := hz (M.residualProjection a)
    rw [M.projected_curry M.D M.Da M.Db] at h
    have he : pairCovector M.ω (M.residualProjection a).val=pairCovector M.ω a := by
      apply LinearMap.ext
      intro b
      change ((M.ω.curryLeft (M.residualProjection a).val).curryLeft b) 0=((M.ω.curryLeft a).curryLeft b) 0
      rw [M.projected_curry M.ω M.ωa M.ωb]
    rwa [he] at h
  have hle : radical M.ω≤radical M.D := by
    intro z hz
    apply cubic_zero_of_bilinear_factors M.ω M.ωrank.ge
    intro a
    have he : pairCovector M.ω (a+z)=pairCovector M.ω a := by
      ext b
      change pair M.ω (a+z) b=pair M.ω a b
      rw [pair_add_first]
      change _+((M.ω.curryLeft z).curryLeft b) 0=_
      rw [mem_radical.mp hz]; exact add_zero _
    have ha := allz (a+z)
    rw [he,map_add,wedge_add_right,allz a,zero_add] at ha
    exact ha
  have hD := M.D_ne_zero hs
  have h₁ := order_le_codim_radical M.D hD
  have h₂ := codim_antitone hle
  rw [M.ωrank] at h₂
  have hDs : IsSimple M.D := ⟨hD,h₂.antisymm h₁⟩
  apply hd
  apply eq_of_simple_radical_eq _ _ hDs (dividedSquare_rank_four_simple M.ωrank)
  rw [dividedSquare_radical M.ωrank.ge]
  exact (codim_eq_of_le hle (M.ωrank.trans hDs.2.symm)).symm

theorem nonzero_selector_nonbasic (M : TransverseModel F) (hs : ∀ a, ¬IsSimple (F.curryLeft a))
    {v : V} (hx : M.x v=0) (ht : M.t v=0) (hl : pairCovector M.ω v≠0)
    (he : (M.D+dividedSquare M.ω).curryLeft v≠0) : Nonbasic F (M.a+v) := by
  by_contra hn
  rcases low_cases F hs hn with hz|hB
  · have hxc : M.x (M.a+v)=1 := by simp [M.xa,hx]
    have hG := M.second_basic
    have hrr := (basic_transverse_iff hG (fun h=>by simp [h] at hxc)
      (M.second_row ▸ wedge_twice M.x M.ω) (M.a+v)).mp hxc
    rw [contract_comm,hz,AlternatingMap.curryLeft_zero,LinearMap.zero_apply,codim_radical_zero] at hrr
    omega
  · rcases M.first_selector hx ht hl hB with hz|hz
    · exact M.nonzero_residual_row hx ht hl (hs v) hz
    · apply he
      rw [AlternatingMap.curryLeft_add,LinearMap.add_apply,hz]
      ext u
      exact CharTwo.add_self_eq_zero _

theorem zero_selector_nonbasic (M : TransverseModel F) (hs : ∀ a, ¬IsSimple (F.curryLeft a))
    {v : V} (hx : M.x v=0) (ht : M.t v=0) (hQ : wedge (pairCovector M.ω v) (M.D.curryLeft v)≠0) :
    Nonbasic F v := by
  have hl : pairCovector M.ω v≠0 := by
    intro hz; apply hQ; rw [hz]; exact (wedgeFamily _).map_zero
  by_contra hn
  rcases low_cases F hs hn with hz|hB
  · exact M.zero_row_ne ht hl hz
  · exact hQ (M.zero_basic hx ht hl hB)

end AffineEvenCounts.AlternatingForms.QuarticTensor.TransverseModel
