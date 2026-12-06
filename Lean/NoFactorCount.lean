module

public import ContractionDensity
public import PluckerQuadratics
public import SimpleFamilies
public import ClassicalIndicator
public import TwoPoint
public import ValuationOneEstimates
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The incidence bound for simple contractions outside the radical of a
fixed simple contraction. -/

@[expose] public section
open scoped BigOperators Classical
namespace AffineEvenCounts.AlternatingForms
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

private noncomputable def elements {W : Type*} [Fintype W] [AddCommGroup W] [Module 𝔽 W]
    (K : Submodule 𝔽 W) : Finset W := Finset.univ.filter (· ∈ K)

private theorem card_elements {W : Type*} [Fintype W] [AddCommGroup W] [Module 𝔽 W] (K : Submodule 𝔽 W) :
    (elements K).card = Nat.card K := (Nat.subtype_card _ (by simp [elements])).symm

private theorem card_pow {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Finite W] :
    Nat.card W = 2^Module.finrank 𝔽 W := by
  rw [Module.natCard_eq_pow_finrank (K := 𝔽) (V := W), Nat.card_zmod]

private theorem outside_size {r : ℕ} (K H Y : Submodule 𝔽 V) (hK : codim K = r+2)
    (hY : codim Y = 1) (hKY : K ≤ Y) (hHY : H ≤ Y) :
    ((elements H \ elements K).card:ℚ) ≤ (Nat.card H:ℚ)*(1-1/(2:ℚ)^(r+1)) := by
  have hs := Submodule.finrank_sup_add_finrank_inf_eq H K
  have hle := Submodule.finrank_mono (sup_le hHY hKY)
  have h1 := codim_add_finrank K
  have h2 := codim_add_finrank Y
  have hdim : Module.finrank 𝔽 H ≤ Module.finrank 𝔽 (H ⊓ K : Submodule 𝔽 V) + (r+1) := by omega
  have hh : Nat.card H ≤ Nat.card (H ⊓ K : Submodule 𝔽 V)*2^(r+1) := by
    rw [card_pow, card_pow, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) hdim
  have hint : elements H ∩ elements K = elements (H ⊓ K) := by ext x; simp [elements]
  have hc := Finset.card_sdiff_add_card_inter (elements H) (elements K)
  rw [hint,card_elements,card_elements] at hc
  have hq : (Nat.card H:ℚ) ≤ (Nat.card (H ⊓ K : Submodule 𝔽 V):ℚ)*(2:ℚ)^(r+1) := by exact_mod_cast hh
  have hq' : ((elements H \ elements K).card:ℚ)+(Nat.card (H ⊓ K : Submodule 𝔽 V):ℚ)=Nat.card H := by
    exact_mod_cast hc
  rw [mul_sub, mul_one, mul_one_div]
  linarith [(div_le_iff₀ (by positivity : 0 < (2:ℚ)^(r+1))).mpr hq]

/-- Density of a subspace outside a codimension-three anchor, when both
subspaces are contained in the same hyperplane. -/
theorem outside_anchor_density (H K Y : Submodule 𝔽 V) (hK : codim K=3) (hY : codim Y=1)
    (hKY : K≤Y) (hHY : H≤Y) :
    uniformFraction (fun b : V => b∈H ∧ b∉K) ≤ (3/4) / (2:ℚ)^(codim H) := by
  classical
  have h := outside_size (r:=1) K H Y hK hY hKY hHY
  have he : (Finset.univ.filter (fun b : V => b∈H ∧ b∉K)) = elements H \ elements K := by
    ext b; simp [elements]
  have hv : 0 < (Fintype.card V : ℚ) := by exact_mod_cast Fintype.card_pos
  have hh := card_mul_pow_codim H
  rw [Nat.card_eq_fintype_card (α:=V)] at hh
  have hh' : (Nat.card H:ℚ)*(2:ℚ)^(codim H)=Fintype.card V := by exact_mod_cast hh
  unfold uniformFraction
  rw [Finset.filter_congr_decidable Finset.univ (fun b : V => b∈H ∧ b∉K) _,he]
  apply (div_le_iff₀ hv).mpr
  apply h.trans
  rw [←hh']
  field_simp
  ring_nf
  exact le_rfl

theorem nonzero_annihilator_count {r : ℕ} (K : Submodule 𝔽 V) (hK : codim K=r+2)
    {x : V} (hx : x ∉ K) [Fintype (Module.Dual 𝔽 (V ⧸ K))] :
    ((Finset.univ.erase 0).bipartiteAbove
      (fun y : V => fun l : Module.Dual 𝔽 (V ⧸ K) => l (K.mkQ y)=0) x).card =
      2^(r+1)-1 := by
  let f := Module.Dual.eval 𝔽 (V ⧸ K) (K.mkQ x)
  have hn : f ≠ 0 := by
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one 𝔽 (show K.mkQ x ≠ 0 from
      fun h => hx ((Submodule.Quotient.mk_eq_zero K).mp h))
    intro hz
    have h := LinearMap.congr_fun hz l
    exact zero_ne_one (h.symm.trans hl)
  have hf := f.finrank_ker_add_one_of_ne_zero hn
  rw [Subspace.dual_finrank_eq] at hf
  have hdim : Module.finrank 𝔽 f.ker=r+1 := by unfold codim at hK; omega
  have he : (Finset.univ.erase 0).bipartiteAbove
      (fun y : V => fun l : Module.Dual 𝔽 (V ⧸ K) => l (K.mkQ y)=0) x = (elements f.ker).erase 0 := by
    ext l
    rw [Finset.mem_bipartiteAbove]
    simp [elements, LinearMap.mem_ker, f, Module.Dual.eval_apply]
  rw [he,Finset.card_erase_of_mem (by simp [elements]),card_elements,card_pow,hdim]

/-- The outside contribution in the no-factor contraction bound (A.6).
Here the original form has order r+3. -/
theorem eligible_outside_simple_radical {r : ℕ} (F : Form V (r+3)) {a : V}
    (ha : IsSimple (F.curryLeft a)) (hY : ∀ Y : Submodule 𝔽 V, codim Y=1 → restrict F Y ≠ 0) :
    uniformFraction (fun b => b ∉ radical (F.curryLeft a) ∧ Eligible F b) ≤
      ValuationOne.dyadic (r+3) - 2*(ValuationOne.dyadic (r+3))^2 := by
  classical
  let K := radical (F.curryLeft a)
  have hK : codim K=r+2 := ha.2
  let U := Module.Dual 𝔽 (V ⧸ K)
  let _ : Fintype U := Fintype.ofInjective (fun u : U => (u : (V ⧸ K) → 𝔽)) DFunLike.coe_injective
  let N := (2:ℚ)^(r+1)
  let M := (Fintype.card V:ℚ)
  have hN : 1 < N := by dsimp [N]; exact one_lt_pow₀ (by norm_num) (by omega)
  have hM : 0 < M := by dsimp [M]; exact_mod_cast Fintype.card_pos
  let S := Finset.univ.filter (fun b : V => b∉K ∧ Eligible F b)
  let B : Finset U := Finset.univ.erase 0
  let rel := fun b : V => fun f : U => f (K.mkQ b)=0
  have rows (x : V) (hx : x ∈ S) : N-1 ≤ ((B.bipartiteAbove rel x).card:ℚ) := by
    rw [nonzero_annihilator_count K hK (Finset.mem_filter.mp hx).2.1]
    dsimp [N]
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide) : 1 ≤ 2^(r+1))]
    push_cast
    rfl
  have columns (f : U) (hf : f ∈ B) :
      ((S.bipartiteBelow rel f).card:ℚ) ≤ (M / (8*N)) * ((N-1)/N) := by
    let Y := (f.comp K.mkQ).ker
    have hne : f.comp K.mkQ ≠ 0 := by
      intro hz
      apply (Finset.mem_erase.mp hf).1
      apply LinearMap.ext
      intro y
      obtain ⟨v, rfl⟩ := K.mkQ_surjective y
      exact LinearMap.congr_fun hz v
    have hy : codim Y=1 := codim_ker_of_ne_zero hne
    have hKY : K ≤ Y := by
      intro b hb
      change f (K.mkQ b)=0
      rw [show K.mkQ b=0 from (Submodule.Quotient.mk_eq_zero K).mpr hb, map_zero]
    let H := restrictedRadical F Y
    have hHY : H ≤ Y := by
      rintro b ⟨y,_,rfl⟩
      exact y.property
    have hi : S.bipartiteBelow rel f ⊆ elements H \ elements K := by
      intro b hb
      rw [Finset.mem_bipartiteBelow] at hb
      obtain ⟨hS,hB⟩ := hb
      obtain ⟨hout,hb'⟩ := (Finset.mem_filter.mp hS).2
      have hrad : b ∈ H := by
        rcases hb' with hz | hs
        · exact (hout (radical_le_contract F a hz)).elim
        · exact ⟨⟨b,hB⟩, good_radical_on_hyperplane F ha hs hout Y hy hKY hB, rfl⟩
      simp [elements, hrad, hout]
    have hi' : ((S.bipartiteBelow rel f).card:ℚ) ≤ ((elements H \ elements K).card:ℚ) := by
      exact_mod_cast Finset.card_le_card hi
    have hc : (Nat.card H:ℚ)*(2:ℚ)^(r+4) ≤ M := by
      dsimp [M]; rw [← Nat.card_eq_fintype_card]; exact_mod_cast restrictedRadical_count F Y hy (hY Y hy)
    have hp : (2:ℚ)^(r+4)=8*N := by dsimp [N]; ring
    rw [hp] at hc
    have hs := (le_div_iff₀ (by dsimp [N]; positivity : 0<8*N)).mpr hc
    calc
      _ ≤ _ := hi'.trans (outside_size K H Y hK hy hKY hHY)
      _ = (Nat.card H:ℚ)*((N-1)/N) := by dsimp [N]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (div_nonneg (by linarith) (by linarith))
  have edges := Finset.card_nsmul_le_card_nsmul rel rows columns
  have hBU : Fintype.card U=2^(r+2) := by
    rw [← Nat.card_eq_fintype_card,card_pow,Subspace.dual_finrank_eq]
    exact congrArg (2^·) hK
  have hB : (B.card:ℚ)=2*N-1 := by
    dsimp [B]; rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,hBU,
      Nat.cast_sub (Nat.one_le_pow _ _ (by decide) : 1 ≤ 2^(r+2))]
    push_cast
    dsimp [N]; ring
  simp only [nsmul_eq_mul, hB] at edges
  have hc : (S.card:ℚ) ≤ (2*N-1)*(M/(8*N))/N := by
    apply (le_of_mul_le_mul_right (a := N-1) ?_ (by linarith))
    calc
      _ ≤ _ := edges
      _ = _ := by ring
  have prob : uniformFraction (fun b => b ∉ radical (F.curryLeft a) ∧ Eligible F b) = (S.card:ℚ)/M := by
    unfold uniformFraction; congr 2; apply congrArg Finset.card; ext b; simp [S,K]
  rw [prob]
  apply (div_le_iff₀ hM).mpr
  have hd : ValuationOne.dyadic (r+3)=1/(4*N) := by
    dsimp [ValuationOne.dyadic,N]; rw [one_div_pow]
    congr 1; ring
  rw [hd]
  apply hc.trans_eq
  field_simp; ring

/-- Lemma A.6 of the even-count manuscript. A nonzero binary alternating
form with no linear factor has at most rho(r) simple or zero contractions. -/
theorem no_factor_contraction_density {r : ℕ} (F : Form V (r+3)) (hn : F≠0)
    (hY : ∀ Y : Submodule 𝔽 V, codim Y=1 → restrict F Y ≠ 0) :
    uniformFraction (Eligible F) ≤ ValuationOne.rho (r+3) := by
  classical
  let d := ValuationOne.dyadic (r+3)
  have hd : 0 < d := ValuationOne.dyadic_pos _
  have hd1 : d ≤ 1/2 := (ValuationOne.dyadic_antitone (by omega : 1 ≤ r+3)).trans
    (by norm_num [ValuationOne.dyadic])
  have hd' : d = 1/(2:ℚ)^(r+3) := by unfold d ValuationOne.dyadic; rw [one_div_pow]
  have hV : 0 < (Fintype.card V:ℚ) := by exact_mod_cast Fintype.card_pos
  by_cases ha : ∃ a, IsSimple (F.curryLeft a)
  · obtain ⟨a,ha⟩ := ha
    let K := radical (F.curryLeft a)
    let _ : Fintype K := Fintype.ofFinite K
    let A := F.curryLeft.comp K.subtype
    obtain ⟨b,hb,hb',hb''⟩ := nonsimple_on_radical F ha hY
    have hfamily := family_simple_three_quarters A (b := (⟨b,hb⟩ : K)) hb' hb''
    let i (x : {b : V // b∈K ∧ Eligible F b}) : {y : K // A y=0 ∨ IsSimple (A y)} :=
      ⟨⟨x.val,x.property.1⟩,x.property.2⟩
    have hinc := Nat.card_le_card_of_injective i (fun _ _ he =>
      Subtype.ext (congrArg (fun z : {y : K // A y=0 ∨ IsSimple (A y)} => z.val.val) he))
    have hi' : 4*(Nat.card {b : V // b∈K ∧ Eligible F b}:ℚ) ≤ 3*Fintype.card K := by
      exact_mod_cast (Nat.mul_le_mul_left 4 hinc).trans hfamily
    have hK := card_mul_pow_codim K
    rw [ha.2, Nat.card_eq_fintype_card (α := K),Nat.card_eq_fintype_card (α := V)] at hK
    have hK' : (Fintype.card K : ℚ)*(2:ℚ)^(r+2)=Fintype.card V := by exact_mod_cast hK
    have hin : uniformFraction (fun b : V => b∈K ∧ Eligible F b) ≤ 3*d/2 := by
      rw [ClassicalPhases.uniform_eq_card,hd']
      apply (div_le_iff₀ hV).mpr
      rw [←hK',pow_succ (2:ℚ) (r+2)]
      field_simp; linarith
    have hout := eligible_outside_simple_radical F ha hY
    have hsum : uniformFraction (Eligible F) =
        uniformFraction (fun b : V => b∈K ∧ Eligible F b) +
          uniformFraction (fun b : V => b∉K ∧ Eligible F b) := by
      simp only [TwoPoint.fraction_eq_expect, ← Finset.expect_add_distrib]
      apply Finset.expect_congr rfl
      intro x _
      by_cases h : x∈K <;> simp [TwoPoint.bit,h]
    change uniformFraction (fun b : V => b∉K ∧ Eligible F b) ≤ d-2*d^2 at hout
    change uniformFraction (Eligible F) ≤ 5*d/2-2*d^2
    linarith
  · have he : (Eligible F) = fun a => a∈radical F := by
      funext a
      apply propext
      exact ⟨fun h => h.resolve_right (fun hs => ha ⟨a,hs⟩), Or.inl⟩
    rw [he, ClassicalPhases.uniform_eq_card]
    have hk : (Nat.card (radical F):ℚ) * (2:ℚ)^(r+3) ≤ Fintype.card V := by
      rw [← Nat.card_eq_fintype_card]; exact_mod_cast radical_card_mul_pow_le F hn
    have hq : (Nat.card (radical F):ℚ)/Fintype.card V ≤ d := by
      rw [hd']
      apply (div_le_div_iff₀ hV (by positivity)).mpr
      simpa only [one_mul] using hk
    apply hq.trans
    change d ≤ 5*d/2-2*d^2
    nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd1)]

end AffineEvenCounts.AlternatingForms
