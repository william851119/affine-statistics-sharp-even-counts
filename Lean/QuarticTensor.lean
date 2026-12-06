module

public import BinaryExterior

/-! Rank and factor incidences for binary four-forms with no simple contraction. -/

@[expose] public section
open scoped BigOperators Classical
namespace AffineEvenCounts.AlternatingForms.QuarticTensor
open BinaryExterior QuarticIncidence
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

def Basic (F : Form V 4) (a : V) : Prop := codim (radical (F.curryLeft a))=5

def Nonbasic (F : Form V 4) (a : V) : Prop := 6≤codim (radical (F.curryLeft a))

def Transverse (F : Form V 4) : Prop := ∃ a b : V, Basic F a ∧ Basic F b ∧
  codim (radical ((F.curryLeft a).curryLeft b))=4

theorem low_cases (F : Form V 4) (hs : ∀ a, ¬IsSimple (F.curryLeft a)) {a : V}
    (hh : ¬Nonbasic F a) : F.curryLeft a=0 ∨ Basic F a := by
  by_cases hz : F.curryLeft a=0
  · exact Or.inl hz
  apply Or.inr
  have h₃ := order_le_codim_radical (F.curryLeft a) hz
  have h₄ := no_one_extra_dimension (F:=F.curryLeft a)
  have h₅ : codim (radical (F.curryLeft a))≠3 := fun h=> hs a ⟨hz,h⟩
  unfold Nonbasic at hh
  unfold Basic
  omega

theorem small_of_mem (K : Submodule 𝔽 V) (B : Finset V) (hle : ∀ v∈B, v∈K) {k : ℕ}
    (hk : k≤codim K) : B.card*2^k ≤ Fintype.card V := by
  have h := Nat.card_le_card_of_injective (fun v : B => (⟨v.val,hle v v.property⟩ : K))
    (fun _ _ he => Subtype.ext (congrArg (fun z : K=> z.val) he))
  rw [Nat.card_eq_fintype_card (α:=↥B),Fintype.card_coe] at h
  have hh := card_mul_pow_codim K
  rw [Nat.card_eq_fintype_card (α:=V)] at hh
  exact (Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide) hk)).trans_eq hh

/-- With no transverse pair of basic contractions, at least seven eighths of
the directions have cubic contraction in six or more essential variables. -/
theorem no_transverse_count (F : Form V 4) (hn : F≠0)
    (hnf : ∀ Y : Submodule 𝔽 V, codim Y=1 → restrict F Y≠0)
    (hs : ∀ a, ¬IsSimple (F.curryLeft a)) (htr : ¬ Transverse F) :
    7/8 ≤ uniformFraction (Nonbasic F) := by
  classical
  let B := Finset.univ.filter (fun a=> ¬ Nonbasic F a)
  let K := Submodule.span 𝔽 (↑B : Set V)
  have hB : ∀ b∈B, b∈K := fun b hb=>Submodule.subset_span (show b∈(↑B : Set V) from hb)
  have low (b : V) (hb : b∈B) := low_cases F hs (Finset.mem_filter.mp hb).2
  have hcount : B.card*8≤Fintype.card V := by
    by_cases hlarge : 3≤codim K
    · exact small_of_mem K B hB hlarge
    by_cases hx : ∃ a, Basic F a
    · obtain ⟨u,hu⟩ := hx
      have hK (a : V) (ha : Basic F a) (t : Module.Dual 𝔽 V) (ht : t≠0)
          (hw : wedge t (F.curryLeft a)=0) : K≤t.ker := by
        apply Submodule.span_le.mpr
        intro b hb
        rcases low b hb with hz|hb'
        · have hh : restrict (F.curryLeft a) t.ker=0 := by
            by_contra he; exact wedge_nonzero ht he hw
          have hna : F.curryLeft a≠0 := by
            intro hz'; change codim (radical (F.curryLeft a))=5 at ha
            rw [hz',codim_radical_zero] at ha; omega
          exact radical_le_vanishing_hyperplane _ hna _ (codim_ker_of_ne_zero ht) hh
            (radical_le_contract F a hz)
        · have hnot : t b≠1 := fun h=> htr ⟨a,b,ha,hb',(basic_transverse_iff ha ht hw b).mp h⟩
          exact (show ∀ i : 𝔽, i=0 ∨ i=1 by decide) _ |>.resolve_right hnot
      let U := Module.Dual 𝔽 (V ⧸ K)
      have : Finite U := Module.finite_of_finite 𝔽
      let : Fintype U := Fintype.ofFinite U
      let S := (Finset.univ : Finset U).erase 0
      let H (l : U) := radical (wedge (l.comp K.mkQ) F)
      let E (l : U) := Finset.univ.filter (fun b : V => b∈H l)
      have hcover : B ⊆ S.biUnion E := by
        intro b hb
        have hf : ∃ a, Basic F a ∧ (a=b ∨ F.curryLeft b=0) := by
          rcases low b hb with hz|he
          · exact ⟨u,hu,Or.inr hz⟩
          · exact ⟨b,he,Or.inl rfl⟩
        obtain ⟨a,ha,hor⟩ := hf
        obtain ⟨t,ht,hw⟩ := basic_factor (F.curryLeft a) ha
        let l : U := K.liftQ t (hK a ha t ht hw)
        have hl : l.comp K.mkQ=t := by ext; rfl
        apply Finset.mem_biUnion.mpr
        refine ⟨l,Finset.mem_erase.mpr ⟨fun hz=> ht (by rw [←hl,hz]; rfl),Finset.mem_univ _⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
        change b∈radical (wedge (l.comp K.mkQ) F)
        rw [hl,wedge_radical_iff t (show t b=0 from hK a ha t ht hw (hB b hb))]
        rcases hor with rfl|hz
        · exact hw
        · rw [hz,wedge_zero_right]
      have hsize (l : U) (hl : l∈S) : (E l).card ≤ Fintype.card V/32 := by
        apply Nat.le_div_iff_mul_le (by decide) |>.mpr
        apply small_of_mem (H l) _ (fun b hb=> (Finset.mem_filter.mp hb).2) (k:=5)
        have hln : l.comp K.mkQ≠0 := by
          intro hz
          apply (Finset.mem_erase.mp hl).1
          apply LinearMap.ext
          intro v
          obtain ⟨z,rfl⟩ := K.mkQ_surjective v
          exact LinearMap.congr_fun hz z
        exact order_le_codim_radical _ (wedge_nonzero hln (hnf _ (codim_ker_of_ne_zero hln)))
      have hcS : S.card≤3 := by
        have hc : Fintype.card U=2^codim K := by
          rw [Module.card_eq_pow_finrank (K:=𝔽),ZMod.card,Subspace.dual_finrank_eq]; rfl
        have hk : 2^codim K ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
        simp only [S,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,hc]
        omega
      have hunion := (Finset.card_le_card hcover).trans
        (Finset.card_biUnion_le_card_mul S E _ hsize)
      have hmul := Nat.mul_le_mul_right (Fintype.card V/32) hcS
      have hdiv := Nat.div_mul_le_self (Fintype.card V) 32
      omega
    · apply small_of_mem (radical F) B (fun b hb=> (low b hb).resolve_right (fun h=>hx ⟨b,h⟩)) (k:=3)
      have := order_le_codim_radical F hn
      omega
  have hsum := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset V)) (Nonbasic F)
  change (Finset.univ.filter (Nonbasic F)).card + B.card = _ at hsum
  rw [Finset.card_univ] at hsum
  have hv : 0<(Fintype.card V:ℚ) := by exact_mod_cast Fintype.card_pos
  unfold uniformFraction
  apply (le_div_iff₀ hv).mpr
  have hh : 7*(Fintype.card V)≤8*(Finset.univ.filter (Nonbasic F)).card := by omega
  exact (show 7*(Fintype.card V:ℚ)≤8*((Finset.univ.filter (Nonbasic F)).card:ℚ) by exact_mod_cast hh)
    |> fun h=>by linarith

/-- Coordinates of a transverse pair. The residual four-form and the
rank-four bilinear form both annihilate the two selector directions. -/
structure TransverseModel (F : Form V 4) where
  a : V
  b : V
  x : Module.Dual 𝔽 V
  t : Module.Dual 𝔽 V
  ω : Form V 2
  D : Form V 4
  xa : x a=1
  xb : x b=0
  ta : t a=0
  tb : t b=1
  ωrank : codim (radical ω)=4
  ωa : ω.curryLeft a=0
  ωb : ω.curryLeft b=0
  Da : D.curryLeft a=0
  Db : D.curryLeft b=0
  expansion : F=wedge x (wedge t ω)+D

theorem transverse_model {F : Form V 4} (ht : Transverse F) : Nonempty (TransverseModel F) := by
  obtain ⟨a,b,ha,hb,hr⟩ := ht
  obtain ⟨x,hx,hxw⟩ := basic_factor (F.curryLeft b) hb
  obtain ⟨t,ht,htw⟩ := basic_factor (F.curryLeft a) ha
  let ω := (F.curryLeft a).curryLeft b
  have he := contract_comm F b a
  have hxa : x a=1 := (basic_transverse_iff hb hx hxw a).mpr (he ▸ hr)
  have htb : t b=1 := (basic_transverse_iff ha ht htw b).mpr hr
  have hb₂ : ∀ i : 𝔽, i=0 ∨ i=1 := by decide
  have hta : t a=0 := by
    apply (hb₂ _).resolve_right
    intro h
    have h₁ := (basic_transverse_iff ha ht htw a).mp h
    rw [F.curryLeft_same,codim_radical_zero] at h₁
    omega
  have hxb : x b=0 := by
    apply (hb₂ _).resolve_right
    intro h
    have h₁ := (basic_transverse_iff hb hx hxw b).mp h
    rw [F.curryLeft_same,codim_radical_zero] at h₁
    omega
  have hωa : ω.curryLeft a=0 := by
    change ((F.curryLeft a).curryLeft b).curryLeft a=0
    rw [←he,AlternatingMap.curryLeft_same]
  have hωb : ω.curryLeft b=0 := (F.curryLeft a).curryLeft_same b
  let C := wedge x (wedge t ω)
  have hCa : C.curryLeft a=F.curryLeft a := by
    rw [pair_as_wedge htb htw]
    change (wedge x (wedge t ω)).curryLeft a=wedge t ω
    rw [curry_wedge,hxa,one_smul,curry_wedge,hta,zero_smul,hωa,wedge_zero_right,zero_add,wedge_zero_right,add_zero]
  have hCb : C.curryLeft b=F.curryLeft b := by
    rw [pair_as_wedge hxa hxw,he]
    change (wedge x (wedge t ω)).curryLeft b=wedge x ω
    rw [curry_wedge,hxb,zero_smul,zero_add,curry_wedge,htb,one_smul,hωb,wedge_zero_right,add_zero]
  refine ⟨⟨a,b,x,t,ω,F-C,hxa,hxb,hta,htb,hr,hωa,hωb,?_,?_,?_⟩⟩
  · ext v; exact sub_eq_zero.mpr (AlternatingMap.congr_fun hCa v).symm
  · ext v; exact sub_eq_zero.mpr (AlternatingMap.congr_fun hCb v).symm
  · change F=C+(F-C)
    abel

end AffineEvenCounts.AlternatingForms.QuarticTensor
