module

public import QuarticResidual
public import PfaffianSplit

/-! Exact finite cardinality estimates in the transverse quartic model. -/

@[expose] public section
open scoped BigOperators Classical
namespace AffineEvenCounts.AlternatingForms.QuarticTensor.TransverseModel
open BinaryExterior QuarticIncidence
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V] {F : Form V 4}

def coordinates (M : TransverseModel F) : V ≃ (𝔽×𝔽) × M.residualSpace where
  toFun v := ((M.x v,M.t v),M.residualProjection v)
  invFun w := w.1.1 • M.a + w.1.2 • M.b + w.2.val
  left_inv v := by
    change M.x v • M.a+M.t v • M.b+(M.residualProjection v).val=v
    rw [M.residualProjection_apply]
    exact (show ∀ p q r : V,p+q+(r-p-q)=r by intros; abel) _ _ _
  right_inv w := by
    rcases w with ⟨⟨s,t⟩,w⟩
    have hx : M.x (s • M.a+t • M.b+w.val)=s := by simp [M.xa,M.xb,show M.x w.val=0 from w.property.1]
    have ht : M.t (s • M.a+t • M.b+w.val)=t := by simp [M.ta,M.tb,show M.t w.val=0 from w.property.2]
    apply Prod.ext (Prod.ext hx ht)
    apply Subtype.ext
    rw [M.residualProjection_apply,hx,ht]
    exact (show ∀ p q r : V,p+q+r-p-q=r by intros; abel) _ _ _

theorem rank_six (M : TransverseModel F) :
    codim (radical (M.ω+wedge M.x (oneForm M.t)))=6 := by
  let R := radical M.ω
  let U := M.residualSpace
  let L := M.x.prod M.t
  have hrad : radical (M.ω+wedge M.x (oneForm M.t)) = R ⊓ U := by
    ext v
    rw [←pairCovector_zero_iff,pairCovector_add,pairCovector_wedge]
    constructor
    · intro h
      have ha := LinearMap.congr_fun h M.a
      have hb := LinearMap.congr_fun h M.b
      simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,M.xa,M.ta,M.xb,M.tb,
        (M.pair_radical v).1,(M.pair_radical v).2,mul_one,mul_zero,zero_add,add_zero,
        LinearMap.zero_apply] at ha hb
      refine ⟨(pairCovector_zero_iff _ _).mp ?_,hb,ha⟩
      simpa [ha,hb] using h
    · rintro ⟨hr,hx,ht⟩
      rw [show M.x v=0 from hx,show M.t v=0 from ht,(pairCovector_zero_iff _ _).mpr hr]
      simp
  have hk : L.ker=U := by ext; simp [L,U,residualSpace]
  have hsur : Function.Surjective L := by
    rintro ⟨s,t⟩
    refine ⟨s • M.a+t • M.b,Prod.ext ?_ ?_⟩ <;> simp [L,M.xa,M.xb,M.ta,M.tb]
  have hU : codim U=2 := by
    rw [←hk]
    unfold codim
    rw [(L.quotKerEquivOfSurjective hsur).finrank_eq]
    simp
  have htop : R ⊔ U=⊤ := by
    apply top_unique
    intro v _
    let w := M.residualProjection v
    have h1 : M.x v • M.a+M.t v • M.b ∈ R := R.add_mem (R.smul_mem _ M.ωa) (R.smul_mem _ M.ωb)
    have h2 : w.val∈U := w.property
    have he : M.x v • M.a+M.t v • M.b+w.val=v := M.coordinates.left_inv v
    exact he ▸ Submodule.add_mem_sup h1 h2
  have hs := codim_dimension_formula R U
  rw [htop] at hs
  have htop0 := codim_add_finrank (⊤:Submodule 𝔽 V)
  rw [finrank_top] at htop0
  have hR : codim R=4 := M.ωrank
  rw [hrad]
  omega

theorem pfaffian_case (M : TransverseModel F) (he : M.D=dividedSquare M.ω) :
    ∃ B : Form V 2, codim (radical B)=6 ∧ F=dividedSquare B := by
  refine ⟨_,M.rank_six,?_⟩
  rw [dividedSquare_add_pair]
  exact M.expansion.trans (by rw [he,add_comm])

omit [Fintype V] in
private theorem quadratic_degree (M : TransverseModel F) (u : Fin 4→V) :
    HasDegreeLE 2 (fun v : M.residualSpace=>wedge (pairCovector M.ω v.val) (M.D.curryLeft v.val) u) := by
  let f (i : Fin 4) := (pairCovector M.ω (u i)).comp M.residualSpace.subtype
  let g (i : Fin 4) := (slice M.D (i.removeNth u)).comp M.residualSpace.subtype
  have hh (S : Finset (Fin 4)) : HasDegreeLE 2 (fun v : M.residualSpace=>∑ i∈S,f i v*g i v) := by
    induction S using Finset.induction_on with
    | empty => simpa using SmallSupport.degree_const (V:=M.residualSpace) 2 (0:𝔽)
    | insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact SmallSupport.degree_add (product_degree (f i) (g i)) ih
  convert hh Finset.univ using 1
  funext v
  rw [wedge_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun s=>s*(M.D.curryLeft v.val) (i.removeNth u)) (pair_comm M.ω v.val (u i))

theorem quadratic_count (M : TransverseModel F) (hs : ∀ a, ¬IsSimple (F.curryLeft a))
    (hd : M.D≠dividedSquare M.ω) :
    ∃ Z : Finset M.residualSpace, Fintype.card M.residualSpace ≤ 4*Z.card ∧
      ∀ v∈Z, Nonbasic F v.val := by
  obtain ⟨w,hw⟩ := M.quadratic_witness hs hd
  obtain ⟨u,hu⟩ : ∃ u, wedge (pairCovector M.ω w.val) (M.D.curryLeft w.val) u≠0 := by
    by_contra! h
    exact hw (AlternatingMap.ext h)
  let Q := fun v : M.residualSpace=>wedge (pairCovector M.ω v.val) (M.D.curryLeft v.val) u
  refine ⟨supportPoints Q,minimumSupport (M.quadratic_degree u) ⟨w,hu⟩,?_⟩
  intro v hv
  apply M.zero_selector_nonbasic hs v.property.1 v.property.2
  intro hz
  have h : Q v≠0 := by simpa only [supportPoints,Finset.mem_filter,Finset.mem_univ,true_and] using hv
  exact h (AlternatingMap.congr_fun hz u)

private theorem selector_count (M : TransverseModel F) (hs : ∀ a, ¬IsSimple (F.curryLeft a))
    (hd : M.D≠dividedSquare M.ω) :
    ∃ A : Finset M.residualSpace, 29*Fintype.card M.residualSpace ≤ 32*A.card ∧
      ∀ v∈A, Nonbasic F (M.a+v.val) ∧ Nonbasic F (M.b+v.val) ∧ Nonbasic F (M.a+M.b+v.val) := by
  let E := M.D+dividedSquare M.ω
  have hE : E≠0 := by
    intro hz
    apply hd
    ext u
    exact (eq_neg_of_add_eq_zero_left (AlternatingMap.congr_fun hz u)).trans (CharTwo.neg_eq _)
  have hns := M.defect_nonsimple hs
  have ht := order_le_codim_radical E hE
  have hdE : 5≤codim (radical E) := by
    have h4 : codim (radical E)≠4 := fun hh=>hns ⟨hE,hh⟩
    omega
  have hdv (v : V) (hD : M.D.curryLeft v=0) (hw : M.ω.curryLeft v=0) : E.curryLeft v=0 := by
    change (M.D+dividedSquare M.ω).curryLeft v=0
    rw [AlternatingMap.curryLeft_add,LinearMap.add_apply,hD,zero_add,dividedSquare_curryLeft,
      (pairCovector_zero_iff _ _).mpr hw]
    exact (wedgeFamily _).map_zero
  let R := radical (restrict M.ω M.residualSpace)
  let K := radical (restrict E M.residualSpace)
  let S := Finset.univ.filter (fun v : M.residualSpace=> v∈R)
  let T := Finset.univ.filter (fun v : M.residualSpace=> v∈K)
  let A := Finset.univ \ (S∪T)
  have hR : codim R=4 := (M.residual_rank M.ω M.ωa M.ωb).trans M.ωrank
  have hK : 5≤codim K := hdE.trans_eq (M.residual_rank E (hdv M.a M.Da M.ωa) (hdv M.b M.Db M.ωb)).symm
  have hS := small_of_mem R S (fun v hv=> (Finset.mem_filter.mp hv).2) hR.ge
  have hT := small_of_mem K T (fun v hv=> (Finset.mem_filter.mp hv).2) hK
  have hcard : A.card+(S∪T).card=Fintype.card M.residualSpace := by
    simpa only [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (S∪T))
  have hu := Finset.card_union_le S T
  refine ⟨A,by omega,?_⟩
  intro v hv
  have hr : v∉R := fun hh=> (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
  have hk : v∉K := fun hh=> (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
  have hx : M.x v.val=0 := v.property.1
  have htv : M.t v.val=0 := v.property.2
  have hl : pairCovector M.ω v.val≠0 := by
    intro hz; apply hr
    change (restrict M.ω M.residualSpace).curryLeft v=0
    rw [contract_restrict,mem_radical.mp ((pairCovector_zero_iff _ _).mp hz),restrict_zero]
  have he : E.curryLeft v.val≠0 := by
    intro hz; apply hk
    change (restrict E M.residualSpace).curryLeft v=0
    rw [contract_restrict,hz,restrict_zero]
  exact ⟨M.nonzero_selector_nonbasic hs hx htv hl he,M.swap.nonzero_selector_nonbasic hs htv hx hl he,
    M.shear.nonzero_selector_nonbasic hs hx (show M.t v.val+M.x v.val=0 by rw [htv,hx,zero_add]) hl he⟩

theorem transverse_count (M : TransverseModel F) (hs : ∀ a, ¬IsSimple (F.curryLeft a))
    (hd : M.D≠dividedSquare M.ω) : 95/128 ≤ uniformFraction (Nonbasic F) := by
  classical
  obtain ⟨A,hA,hgood⟩ := M.selector_count hs hd
  obtain ⟨Z,hZ,hzero⟩ := M.quadratic_count hs hd
  let S : Fin 4→Finset M.residualSpace := ![Z,A,A,A]
  let c : Fin 4→𝔽×𝔽 := ![(0,0),(1,0),(0,1),(1,1)]
  have hcinj : Function.Injective c := by decide
  let f (z : Σ i, ↥(S i)) := M.coordinates.symm (c z.1,z.2.val)
  have hf (z : Σ i, ↥(S i)) : Nonbasic F (f z) := by
    rcases z with ⟨i,v⟩
    have hv := v.property
    change Nonbasic F ((c i).1 • M.a+(c i).2 • M.b+v.val.val)
    fin_cases i
    · simpa [c] using hzero v.val hv
    · simpa [c] using (hgood v.val hv).1
    · simpa [c] using (hgood v.val hv).2.1
    · simpa [c] using (hgood v.val hv).2.2
  let g (z : Σ i, ↥(S i)) : {v : V // Nonbasic F v} := ⟨f z,hf z⟩
  have hinj : Function.Injective g := by
    rintro ⟨i,v⟩ ⟨j,w⟩ h
    have he := M.coordinates.symm.injective (congrArg Subtype.val h)
    have hi := hcinj (congrArg Prod.fst he)
    subst j
    have hv : v=w := Subtype.ext (congrArg Prod.snd he)
    subst w
    rfl
  have count := Nat.card_le_card_of_injective g hinj
  have hsig : Nat.card (Σ i, ↥(S i))=Z.card+3*A.card := by
    rw [Nat.card_sigma]
    simp [Fin.sum_univ_succ,S,Nat.card_eq_fintype_card]
    omega
  rw [hsig,Nat.subtype_card (Finset.univ.filter (Nonbasic F)) (by simp)] at count
  have htot := Fintype.card_congr M.coordinates
  simp only [Fintype.card_prod,ZMod.card] at htot
  have hh : 95*Fintype.card V≤128*(Finset.univ.filter (Nonbasic F)).card := by omega
  unfold uniformFraction
  apply (le_div_iff₀ (show 0<(Fintype.card V:ℚ) by exact_mod_cast Fintype.card_pos)).mpr
  have hq : 95*(Fintype.card V:ℚ)≤128*((Finset.univ.filter (Nonbasic F)).card:ℚ) := by exact_mod_cast hh
  linarith

/-- The density needed in the classical quartic bias bound, together with
the exact exceptional family of rank-six divided squares. -/
theorem quartic_dichotomy (F : Form V 4) (hn : F≠0)
    (hnf : ∀ Y : Submodule 𝔽 V, codim Y=1 → restrict F Y≠0)
    (hs : ∀ a, ¬IsSimple (F.curryLeft a)) :
    (∃ B : Form V 2, codim (radical B)=6 ∧ F=dividedSquare B) ∨
      95/128 ≤ uniformFraction (Nonbasic F) := by
  by_cases ht : Transverse F
  · obtain ⟨M⟩ := transverse_model ht
    by_cases he : M.D=dividedSquare M.ω
    · exact Or.inl (M.pfaffian_case he)
    · exact Or.inr (M.transverse_count hs he)
  · exact Or.inr ((by norm_num : (95:ℚ)/128 ≤ 7/8).trans (no_transverse_count F hn hnf hs ht))

end AffineEvenCounts.AlternatingForms.QuarticTensor.TransverseModel
