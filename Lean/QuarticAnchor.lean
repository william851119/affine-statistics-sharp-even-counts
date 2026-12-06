module

public import QuarticIncidence
public import ExteriorDimension

/-! The seven incidences through the radical of a simple quartic contraction. -/

@[expose] public section
open scoped BigOperators Classical
namespace AffineEvenCounts.AlternatingForms.QuarticIncidence
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

private noncomputable def pencil (F : Form V 4) (K : Submodule 𝔽 V) :
    Module.Dual 𝔽 (V ⧸ K) →ₗ[𝔽] Form V 5 :=
  (wedgeFamily F).comp (LinearMap.lcomp 𝔽 𝔽 K.mkQ)

omit [Fintype V] in
private theorem lift_ne_zero (K : Submodule 𝔽 V) {p : Module.Dual 𝔽 (V ⧸ K)}
    (hp : p≠0) : p.comp K.mkQ ≠ 0 := by
  intro h
  apply hp
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := K.mkQ_surjective x
  exact LinearMap.congr_fun h v

private theorem quartic_pencil_small (F : Form V 4) (K : Submodule 𝔽 V) (hK : codim K=3)
    (hn : ∀ Y : Submodule 𝔽 V, codim Y=1 → restrict F Y≠0)
    (hs : ∀ l : Module.Dual 𝔽 (V ⧸ K), l≠0 → IsSimple (pencil F K l)) :
    codim (radical F) ≤ 8 := by
  let b := Module.finBasisOfFinrankEq 𝔽 (V ⧸ K) hK
  let l := fun i => (b.coord i).comp K.mkQ
  choose u hu using fun i : Fin 3 => K.mkQ_surjective (b i)
  have huv (i j : Fin 3) : l i (u j)=if i=j then 1 else 0 := by
    change b.repr (K.mkQ (u j)) i=_
    rw [hu,b.repr_self]
    by_cases he : i=j <;> simp [he]
  have hl (i : Fin 3) : l i≠0 := by
    intro he
    have h := huv i i
    simp [he] at h
  apply quartic_rank_le_eight F l u huv (fun i => hn _ (codim_ker_of_ne_zero (hl i)))
  · intro i
    apply hs (b.coord i)
    intro hz
    apply hl i
    simp [l,hz]
  · intro i
    have hi : (0 : Fin 3) ≠ i.succ := Fin.succ_ne_zero i |>.symm
    have h : b.coord 0+b.coord i.succ ≠ 0 := by
      intro hz
      have h := LinearMap.congr_fun hz (b 0)
      simp [Ne.symm hi] at h
    have hh := hs _ h
    rw [map_add] at hh
    exact hh

private theorem pencil_too_few (F : Form V 4) (K : Submodule 𝔽 V) (hK : codim K=3)
    (hn : ∀ Y : Submodule 𝔽 V, codim Y=1 → restrict F Y≠0)
    [Fintype (Module.Dual 𝔽 (V ⧸ K))] (hlarge : 8 < codim (radical F)) :
    ((Finset.univ.erase 0).filter (fun l : Module.Dual 𝔽 (V ⧸ K) => IsSimple (pencil F K l))).card ≤ 5 := by
  classical
  obtain ⟨l,hl,hs⟩ : ∃ l : Module.Dual 𝔽 (V ⧸ K), l≠0 ∧ ¬IsSimple (pencil F K l) := by
    by_contra! h
    exact (not_le_of_gt hlarge) (quartic_pencil_small F K hK hn h)
  have hnl : pencil F K l≠0 := wedge_nonzero (lift_ne_zero K hl) (hn _ (codim_ker_of_ne_zero (lift_ne_zero K hl)))
  have hfam := family_simple_three_quarters (pencil F K) hnl hs
  let U := Module.Dual 𝔽 (V ⧸ K)
  have hc : Fintype.card U=8 := by
    rw [Module.card_eq_pow_finrank (K:=𝔽),ZMod.card,Subspace.dual_finrank_eq]
    change 2^codim K=8
    norm_num [hK]
  rw [hc] at hfam
  let B : Finset U := (Finset.univ.erase 0).filter (fun l => IsSimple (pencil F K l))
  have hzero : (0:U)∉B := by simp [B]
  have hsub : insert 0 B ⊆ Finset.univ.filter
      (fun l : U => pencil F K l=0 ∨ IsSimple (pencil F K l)) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · simp
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr (Finset.mem_filter.mp h).2⟩
  let inc (x : ↥(insert 0 B)) : {l : U // pencil F K l=0 ∨ IsSimple (pencil F K l)} :=
    ⟨x.val,(Finset.mem_filter.mp (hsub x.property)).2⟩
  have h := Nat.card_le_card_of_injective inc (fun _ _ he => Subtype.ext
    (congrArg (fun z : {l : U // pencil F K l=0 ∨ IsSimple (pencil F K l)} => z.val) he))
  rw [Nat.card_eq_fintype_card (α:=↥(insert 0 B)),Fintype.card_coe,Finset.card_insert_of_notMem hzero] at h
  change B.card ≤ 5
  change 4 * Nat.card {l : U // pencil F K l=0 ∨ IsSimple (pencil F K l)} ≤ 3*8 at hfam
  omega

private theorem columns {F : Form V 4} {K : Submodule 𝔽 V} (hK : codim K=3)
    (hn : ∀ Y : Submodule 𝔽 V, codim Y=1 → restrict F Y≠0) (l : Module.Dual 𝔽 (V ⧸ K)) (hl : l≠0) :
    uniformFraction (fun b : V => b ∈ radical (pencil F K l) ∧ b∉K) ≤
      (if IsSimple (pencil F K l) then 3/128 else 3/512) := by
  let L := l.comp K.mkQ
  have hL : L≠0 := lift_ne_zero K hl
  have hy := codim_ker_of_ne_zero hL
  let G := pencil F K l
  have hG : G≠0 := wedge_nonzero hL (hn _ hy)
  have hKY : K ≤ L.ker := by
    intro x hx
    change l (K.mkQ x)=0
    rw [show K.mkQ x=0 from (Submodule.Quotient.mk_eq_zero K).mpr hx,map_zero]
  have hHY : radical G ≤ L.ker := radical_le_vanishing_hyperplane _ hG _ hy (wedge_restrict_kernel L F)
  apply (outside_anchor_density _ _ _ hK hy hKY hHY).trans
  change (3/4)/(2:ℚ)^(codim (radical G)) ≤ if IsSimple G then 3/128 else 3/512
  by_cases hs : IsSimple G
  · rw [ite_eq_left hs,hs.2]; norm_num
  · have h₂ := order_le_codim_radical G hG
    have h₃ := BinaryExterior.no_one_extra_dimension (F:=G)
    have h₄ : codim (radical G)≠5 := fun he => hs ⟨hG,he⟩
    have hge : 7≤codim (radical G) := by omega
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hge
    rw [ite_eq_right hs]
    apply (div_le_div_of_nonneg_left (by norm_num) (by positivity : (0:ℚ)<2^7) hp).trans
    norm_num


private theorem row_degree {F : Form V 4} {a b : V} (hs : IsSimple (F.curryLeft a))
    (hb : b∉radical (F.curryLeft a)) [Fintype (Module.Dual 𝔽 (V ⧸ radical (F.curryLeft a)))] :
    let K := radical (F.curryLeft a)
    let G := F.curryLeft b
    let U := Module.Dual 𝔽 (V ⧸ K)
    (if codim (radical G)=5 then 1 else 0) + (if IsSimple G then 3 else 0) ≤
      ((Finset.univ.erase 0).filter (fun p : U => b∈radical (pencil F K p))).card := by
  classical
  dsimp only
  let K := radical (F.curryLeft a)
  let G := F.curryLeft b
  let U := Module.Dual 𝔽 (V ⧸ K)
  let B : Finset U := Finset.univ.erase 0
  let H (p : U) := radical (pencil F K p)
  let θ := G.curryLeft a
  have hθ : IsSimple θ := by
    change IsSimple ((F.curryLeft b).curryLeft a)
    rw [contract_comm]
    exact simple_contract_of_ne_zero _ hs hb
  have hker : radical θ=K ⊔ Submodule.span 𝔽 {b} := by
    change radical ((F.curryLeft b).curryLeft a)=_
    rw [contract_comm]
    exact radical_contract_of_simple _ hs hb
  have hbb : b∈radical G := F.curryLeft_same b
  by_cases hsg : IsSimple G
  · have hdim : codim (radical G)≠5 := by rw [hsg.2]; decide
    change (if codim (radical G)=5 then 1 else 0) + (if IsSimple G then 3 else 0) ≤
      (B.filter (fun p => b∈H p)).card
    rw [ite_eq_right hdim,ite_eq_left hsg,zero_add]
    let rel := fun y : V => fun p : U => p (K.mkQ y)=0
    have hle : B.bipartiteAbove rel b ⊆ B.filter (fun p => b∈H p) := by
      intro p hp
      rw [Finset.mem_bipartiteAbove] at hp
      obtain ⟨hpB,hpb⟩ := hp
      refine Finset.mem_filter.mpr ⟨hpB,?_⟩
      let L := p.comp K.mkQ
      have hK : K≤L.ker := by
        intro v hv
        change p (K.mkQ v)=0
        rw [show K.mkQ v=0 from (Submodule.Quotient.mk_eq_zero K).mpr hv,map_zero]
      have hh : radical θ ≤ L.ker := by
        rw [hker]; exact sup_le hK ((Submodule.span_singleton_le_iff_mem ..).mpr hpb)
      apply (wedge_radical_iff L (show L b=0 from hpb) F).mpr
      exact wedge_of_simple_annihilator hsg ((radical_le_contract G a).trans hh)
    have hc := nonzero_annihilator_count (r:=1) K hs.2 hb
    exact (show 3=(B.bipartiteAbove rel b).card from hc.symm).le.trans (Finset.card_le_card hle)
  · by_cases hdim : codim (radical G)=5
    · change (if codim (radical G)=5 then 1 else 0) + (if IsSimple G then 3 else 0) ≤
        (B.filter (fun p => b∈H p)).card
      rw [ite_eq_left hdim,ite_eq_right hsg,add_zero]
      obtain ⟨L,hL,hkerL,hw⟩ := basic_factor_at_simple G hdim hθ
      have hL' : K≤L.ker := le_trans (hker ▸ le_sup_left) hkerL
      let p := K.liftQ L hL'
      have hlift : p.comp K.mkQ=L := K.liftQ_mkQ L hL'
      have hp : p≠0 := by intro hz; apply hL; rw [←hlift,hz,LinearMap.zero_comp]
      have hbL : L b=0 := hkerL (radical_le_contract G a hbb)
      apply Finset.card_pos.mpr
      refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp,Finset.mem_univ _⟩,?_⟩⟩
      change b∈radical (wedge (p.comp K.mkQ) F)
      rw [hlift]
      exact (wedge_radical_iff L hbL F).mpr hw
    · change (if codim (radical G)=5 then 1 else 0) + (if IsSimple G then 3 else 0) ≤ _
      simp [hdim,hsg]

/-- With a simple contraction as anchor, count simple directions outside its
radical with multiplicity three and five-dimensional ones with multiplicity one. -/
theorem simple_anchor_incidence (F : Form V 4) {a : V} (hs : IsSimple (F.curryLeft a))
    (hn : ∀ Y : Submodule 𝔽 V, codim Y=1 → restrict F Y≠0) :
    let K := radical (F.curryLeft a)
    uniformFraction (fun b => b∉K ∧ codim (radical (F.curryLeft b))=5) +
      3*uniformFraction (fun b => b∉K ∧ IsSimple (F.curryLeft b)) ≤
      if codim (radical F)≤8 then 21/128 else 66/512 := by
  classical
  dsimp only
  let K := radical (F.curryLeft a)
  let U := Module.Dual 𝔽 (V ⧸ K)
  let _ : Fintype U := Fintype.ofInjective (fun u : U => (u : (V ⧸ K) → 𝔽)) DFunLike.coe_injective
  let B : Finset U := Finset.univ.erase 0
  let H (p : U) := radical (pencil F K p)
  let inc := fun (b : V) (p : U) => b∈H p ∧ b∉K
  have hpoint (b : V) : TwoPoint.bit (b∉K ∧ codim (radical (F.curryLeft b))=5) +
      3*TwoPoint.bit (b∉K ∧ IsSimple (F.curryLeft b)) ≤ ∑ p∈B, TwoPoint.bit (inc b p) := by
    by_cases hb : b∈K
    · simp [hb,TwoPoint.bit,inc]
    · have h := row_degree hs hb
      change (if codim (radical (F.curryLeft b))=5 then 1 else 0) +
        (if IsSimple (F.curryLeft b) then 3 else 0) ≤ (B.filter (fun p => b∈H p)).card at h
      have h' := (Nat.cast_le (α:=ℚ)).mpr h
      simp only [Nat.cast_add,Finset.natCast_card_filter,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
        Nat.cast_ofNat] at h'
      simpa [TwoPoint.bit,inc,hb,mul_ite] using h'
  have he := Finset.expect_le_expect (s:=Finset.univ) (fun b _ => hpoint b)
  rw [Finset.expect_sum_comm,Finset.expect_add_distrib] at he
  simp only [←TwoPoint.fraction_eq_expect,←Finset.mul_expect] at he
  apply he.trans
  have hcols : (∑ p∈B, uniformFraction (fun b => inc b p)) ≤
      ∑ p∈B, (if IsSimple (pencil F K p) then (3:ℚ)/128 else 3/512) :=
    Finset.sum_le_sum (fun p hp => columns hs.2 hn p (Finset.mem_erase.mp hp).1)
  apply hcols.trans
  have hcU : Fintype.card U=8 := by
    rw [Module.card_eq_pow_finrank (K:=𝔽),ZMod.card,Subspace.dual_finrank_eq]
    change 2^(codim K)=8
    rw [show codim K=3 from hs.2]
    decide
  have hB : B.card=7 := by simp [B,hcU]
  let E := B.filter (fun p => IsSimple (pencil F K p))
  have hsum : (∑ p∈B, (if IsSimple (pencil F K p) then (3:ℚ)/128 else 3/512)) =
      (7*3+9*(E.card:ℚ))/512 := by
    have h (p : U) : (if IsSimple (pencil F K p) then (3:ℚ)/128 else 3/512) =
        3/512 + (if IsSimple (pencil F K p) then 9/512 else 0) := by split <;> norm_num
    simp_rw [h]
    rw [Finset.sum_add_distrib,←Finset.sum_filter]
    simp [E,hB]; ring
  rw [hsum]
  by_cases h : codim (radical F)≤8
  · rw [ite_eq_left h]
    have hh : (E.card:ℚ)≤7 := by exact_mod_cast (Finset.card_filter_le ..).trans_eq hB
    linarith
  · rw [ite_eq_right h]
    have hh : (E.card:ℚ)≤5 := by exact_mod_cast pencil_too_few F K hs.2 hn (by omega)
    linarith

end AffineEvenCounts.AlternatingForms.QuarticIncidence
