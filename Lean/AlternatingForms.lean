module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Determinant

/-! Binary alternating forms, their radicals, and contractions.
An order-`r` form is simple when it is nonzero and its radical has codimension `r`.
-/

@[expose] public section

namespace AffineEvenCounts.AlternatingForms

local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

abbrev Form (V : Type*) [AddCommGroup V] [Module 𝔽 V] (r : ℕ) :=
  AlternatingMap 𝔽 V 𝔽 (Fin r)

def radical {r : ℕ} (F : Form V (r+1)) : Submodule 𝔽 V := F.curryLeft.ker

noncomputable def codim (W : Submodule 𝔽 V) : ℕ := Module.finrank 𝔽 (V ⧸ W)

def IsSimple {r : ℕ} (F : Form V (r+1)) : Prop :=
  F ≠ 0 ∧ codim (radical F) = r+1

@[simp] theorem mem_radical {r : ℕ} {F : Form V (r+1)} {a : V} :
    a ∈ radical F ↔ F.curryLeft a = 0 := Iff.rfl

theorem codim_add_finrank [FiniteDimensional 𝔽 V] (W : Submodule 𝔽 V) :
    codim W + Module.finrank 𝔽 W = Module.finrank 𝔽 V :=
  W.finrank_quotient_add_finrank

theorem codim_antitone [FiniteDimensional 𝔽 V] {P Q : Submodule 𝔽 V} (h : P ≤ Q) :
    codim Q ≤ codim P := by
  have := Submodule.finrank_mono h
  have := codim_add_finrank P
  have := codim_add_finrank Q
  omega

theorem eq_zero_of_curryLeft {r : ℕ} {F : Form V (r+1)}
    (h : ∀ a, F.curryLeft a = 0) : F = 0 := by
  apply AlternatingMap.ext
  intro v
  have hh := congrArg (fun g : Form V r => g (Matrix.vecTail v)) (h (Matrix.vecHead v))
  simpa only [AlternatingMap.curryLeft_apply_apply, Matrix.cons_head_tail, zero_apply] using hh

theorem radical_ne_top {r : ℕ} {F : Form V (r+1)} (h : F ≠ 0) : radical F ≠ ⊤ := by
  intro ht
  apply h
  apply eq_zero_of_curryLeft
  intro a
  apply mem_radical.mp
  rw [ht]
  trivial

/-- Contractions commute in characteristic two. -/
theorem contract_comm {r : ℕ} (F : Form V (r+2)) (a b : V) :
    (F.curryLeft a).curryLeft b = (F.curryLeft b).curryLeft a := by
  apply AlternatingMap.ext
  intro v
  have h := congrArg (fun g : Form V r => g v) (F.curryLeft_same (a+b))
  simp only [map_add, AlternatingMap.curryLeft_add, LinearMap.add_apply,
    AlternatingMap.curryLeft_same, zero_add, add_zero, add_apply, zero_apply] at h
  exact ((eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)).symm

theorem radical_le_contract {r : ℕ} (F : Form V (r+2)) (a : V) :
    radical F ≤ radical (F.curryLeft a) := by
  intro b hb
  rw [mem_radical, contract_comm, mem_radical.mp hb, AlternatingMap.curryLeft_zero, LinearMap.zero_apply]

theorem sup_span_le_contract {r : ℕ} (F : Form V (r+2)) (a : V) :
    radical F ⊔ Submodule.span 𝔽 {a} ≤ radical (F.curryLeft a) :=
  sup_le (radical_le_contract F a) ((Submodule.span_singleton_le_iff_mem ..).mpr (F.curryLeft_same a))

/-- A nonzero order-`r` alternating form detects at least `r` independent directions. -/
theorem order_le_codim_radical [FiniteDimensional 𝔽 V] {r : ℕ}
    (F : Form V (r+1)) (hF : F ≠ 0) : r+1 ≤ codim (radical F) := by
  induction r with
  | zero =>
    have hf := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (radical_ne_top hF))
    rw [finrank_top] at hf
    have := codim_add_finrank (radical F)
    omega
  | succ r ih =>
    obtain ⟨a, ha⟩ : ∃ a, F.curryLeft a ≠ 0 := by
      by_contra! hz
      exact hF (eq_zero_of_curryLeft hz)
    have hnot : a ∉ radical F := ha
    have hlt := Submodule.finrank_mono (sup_span_le_contract F a)
    rw [Submodule.finrank_sup_span_singleton hnot] at hlt
    have := ih _ ha
    have := codim_add_finrank (radical F)
    have := codim_add_finrank (radical (F.curryLeft a))
    omega

/-- Contracting a simple form outside its radical adjoins the contracting
direction to the radical. -/
theorem radical_contract_of_simple [FiniteDimensional 𝔽 V] {r : ℕ} (F : Form V (r+2))
    (hF : IsSimple F) {a : V} (ha : F.curryLeft a ≠ 0) :
    radical (F.curryLeft a) = radical F ⊔ Submodule.span 𝔽 {a} := by
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le (sup_span_le_contract F a)
  rw [Submodule.finrank_sup_span_singleton (show a ∉ radical F from ha)]
  have := order_le_codim_radical _ ha
  have := hF.2
  have := codim_add_finrank (radical F)
  have := codim_add_finrank (radical (F.curryLeft a))
  omega

theorem simple_contract_of_ne_zero [FiniteDimensional 𝔽 V] {r : ℕ} (F : Form V (r+2))
    (hF : IsSimple F) {a : V} (ha : F.curryLeft a ≠ 0) : IsSimple (F.curryLeft a) := by
  refine ⟨ha, ?_⟩
  have hh := codim_add_finrank (radical (F.curryLeft a))
  rw [radical_contract_of_simple F hF ha,
    Submodule.finrank_sup_span_singleton (show a ∉ radical F from ha)] at hh
  rw [radical_contract_of_simple F hF ha]
  have := hF.2
  have := codim_add_finrank (radical F)
  omega

/-- Restriction of an alternating form to a subspace. -/
def restrict {r : ℕ} (F : Form V r) (Y : Submodule 𝔽 V) : Form Y r := F.compLinearMap Y.subtype

@[simp] theorem restrict_zero {r : ℕ} (Y : Submodule 𝔽 V) :
    restrict (0 : Form V r) Y = 0 := rfl

@[simp] theorem contract_restrict {r : ℕ} (F : Form V (r+1)) (Y : Submodule 𝔽 V) (a : Y) :
    (restrict F Y).curryLeft a = restrict (F.curryLeft a.val) Y := by
  exact AlternatingMap.curryLeft_compLinearMap .. 

theorem comap_radical_le {r : ℕ} (F : Form V (r+1)) (Y : Submodule 𝔽 V) :
    (radical F).comap Y.subtype ≤ radical (restrict F Y) := by
  intro a ha
  have hz : F.curryLeft a.val = 0 := ha
  rw [mem_radical, contract_restrict, hz, restrict_zero]

theorem codim_comap_subtype_le [FiniteDimensional 𝔽 V] (K Y : Submodule 𝔽 V) :
    codim (K.comap Y.subtype) ≤ codim K := by
  let f := K.mkQ.comp Y.subtype
  have hk : f.ker = K.comap Y.subtype := by ext; simp [f]
  have hh := f.finrank_range_add_finrank_ker
  rw [hk] at hh
  have hl := Submodule.finrank_le f.range
  have hc := codim_add_finrank (K.comap Y.subtype)
  change _ ≤ Module.finrank 𝔽 (V ⧸ K)
  omega

/-- Every nonzero restriction of a simple alternating form is simple. -/
theorem simple_restrict [FiniteDimensional 𝔽 V] {r : ℕ} (F : Form V (r+1)) (hF : IsSimple F)
    (Y : Submodule 𝔽 V) (hn : restrict F Y ≠ 0) : IsSimple (restrict F Y) := by
  refine ⟨hn, le_antisymm ?_ (order_le_codim_radical _ hn)⟩
  exact ((codim_antitone (comap_radical_le F Y)).trans (codim_comap_subtype_le _ _)).trans_eq hF.2

/-- If the restricting hyperplane contains the radical, simplicity forces the
restriction to vanish. -/
theorem restrict_eq_zero_of_radical_le [FiniteDimensional 𝔽 V] {r : ℕ}
    (F : Form V (r+1)) (hF : IsSimple F) (Y : Submodule 𝔽 V) (hy : codim Y = 1)
    (hle : radical F ≤ Y) : restrict F Y = 0 := by
  by_contra hn
  have hmin := order_le_codim_radical _ hn
  have hmono := codim_antitone (comap_radical_le F Y)
  have he := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have h1 := codim_add_finrank ((radical F).comap Y.subtype)
  have h2 := codim_add_finrank Y
  have h3 := codim_add_finrank (radical F)
  have h4 := hF.2
  omega

/-- The exact size of any binary subspace in codimension normalization. -/
theorem card_mul_pow_codim [FiniteDimensional 𝔽 V] (W : Submodule 𝔽 V) :
    Nat.card W * 2 ^ codim W = Nat.card V := by
  rw [Module.natCard_eq_pow_finrank (K := 𝔽) (V := W),
    Module.natCard_eq_pow_finrank (K := 𝔽) (V := V), Nat.card_zmod, ← pow_add]
  congr 1
  rw [add_comm]
  exact codim_add_finrank W

/-- At most `2^(-r)` of directions annihilate a nonzero order-`r` form,
expressed without division. -/
theorem radical_card_mul_pow_le [FiniteDimensional 𝔽 V] {r : ℕ}
    (F : Form V (r+1)) (hn : F ≠ 0) :
    Nat.card (radical F) * 2 ^ (r+1) ≤ Nat.card V := by
  rw [← card_mul_pow_codim (radical F)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (order_le_codim_radical F hn))

/-- An outside vector and a hyperplane together generate the entire space. -/
theorem sup_span_top_of_codim_one [FiniteDimensional 𝔽 V] {Y : Submodule 𝔽 V}
    (hy : codim Y = 1) {v : V} (hv : v ∉ Y) : Y ⊔ Submodule.span 𝔽 {v} = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [Submodule.finrank_sup_span_singleton hv, ← codim_add_finrank Y, hy]
  omega

private theorem zero_form_of_restrict {F : Form V 0} (Y : Submodule 𝔽 V)
    (h : restrict F Y = 0) : F = 0 := by
  apply AlternatingMap.ext
  intro t
  have hz := congrArg (fun A : Form Y 0 => A 0) h
  change F ((Y.subtype : Y → V) ∘ 0) = 0 at hz
  change F t = 0
  rw [Subsingleton.elim t ((Y.subtype : Y → V) ∘ 0)]
  exact hz

theorem contract_restrict_zero {r : ℕ} {F : Form V (r+1)} {Y : Submodule 𝔽 V}
    (h : restrict F Y = 0) {a : V} (ha : a ∈ Y) : restrict (F.curryLeft a) Y = 0 := by
  rw [← contract_restrict F Y (⟨a, ha⟩ : Y), h, AlternatingMap.curryLeft_zero, LinearMap.zero_apply]

private theorem eq_zero_of_generators_radical {r : ℕ} {F : Form V (r+1)}
    {Y : Submodule 𝔽 V} {v : V} (ht : Y ⊔ Submodule.span 𝔽 {v} = ⊤)
    (hY : Y ≤ radical F) (hv : F.curryLeft v = 0) : F = 0 := by
  have hs := sup_le hY ((Submodule.span_singleton_le_iff_mem v (radical F)).mpr hv)
  rw [ht] at hs
  exact eq_zero_of_curryLeft (fun a => mem_radical.mp (hs (Submodule.mem_top : a ∈ ⊤)))

/-- If `Y` and `v` span the space, the restriction to `Y` and the restriction of
the contraction at `v` together determine the form. -/
theorem eq_zero_of_restrict_contract {Y : Submodule 𝔽 V} {v : V}
    (ht : Y ⊔ Submodule.span 𝔽 {v} = ⊤) {r : ℕ} (F : Form V (r+1))
    (hy : restrict F Y = 0) (hv : restrict (F.curryLeft v) Y = 0) : F = 0 := by
  induction r with
  | zero =>
    apply eq_zero_of_generators_radical ht
    · intro a ha
      exact zero_form_of_restrict Y (contract_restrict_zero hy ha)
    · exact zero_form_of_restrict Y hv
  | succ r ih =>
    apply eq_zero_of_generators_radical ht
    · intro a ha
      apply ih (F.curryLeft a) (contract_restrict_zero hy ha)
      rw [contract_comm]
      exact contract_restrict_zero hv ha
    · apply ih (F.curryLeft v) hv
      rw [AlternatingMap.curryLeft_same, restrict_zero]

theorem radical_le_vanishing_hyperplane [FiniteDimensional 𝔽 V] {r : ℕ} (F : Form V (r+1))
    (hF : F ≠ 0) (Y : Submodule 𝔽 V) (hy : codim Y = 1) (hz : restrict F Y = 0) :
    radical F ≤ Y := by
  intro a ha
  by_contra hn
  apply hF
  apply eq_zero_of_restrict_contract (sup_span_top_of_codim_one hy hn) F hz
  rw [mem_radical.mp ha, restrict_zero]

/-- When a hyperplane restriction vanishes, the contraction by a complementary
direction carries exactly the old radical, viewed inside the hyperplane. -/
theorem radical_restrict_contract [FiniteDimensional 𝔽 V] {r : ℕ} (F : Form V (r+2))
    (Y : Submodule 𝔽 V) (hy : codim Y = 1) (hz : restrict F Y = 0)
    {v : V} (hv : v ∉ Y) :
    radical (restrict (F.curryLeft v) Y) = (radical F).comap Y.subtype := by
  ext a
  change (restrict (F.curryLeft v) Y).curryLeft a = 0 ↔ F.curryLeft a.val = 0
  rw [contract_restrict, contract_comm]
  constructor
  · exact eq_zero_of_restrict_contract (sup_span_top_of_codim_one hy hv) _
      (contract_restrict_zero hz a.property)
  · intro h
    rw [h, AlternatingMap.curryLeft_zero, LinearMap.zero_apply, restrict_zero]

theorem nonsimple_restrict_contract [FiniteDimensional 𝔽 V] {r : ℕ} (F : Form V (r+2))
    (hn : F ≠ 0) (hns : ¬ IsSimple F) (Y : Submodule 𝔽 V) (hy : codim Y = 1)
    (hz : restrict F Y = 0) {v : V} (hv : v ∉ Y) :
    restrict (F.curryLeft v) Y ≠ 0 ∧ ¬ IsSimple (restrict (F.curryLeft v) Y) := by
  constructor
  · exact fun hg => hn (eq_zero_of_restrict_contract (sup_span_top_of_codim_one hy hv) F hz hg)
  · intro hg
    apply hns
    refine ⟨hn, ?_⟩
    have he := (Submodule.comapSubtypeEquivOfLe (radical_le_vanishing_hyperplane F hn Y hy hz)).finrank_eq
    have hg' := hg.2
    rw [radical_restrict_contract F Y hy hz hv] at hg'
    have h1 := codim_add_finrank ((radical F).comap Y.subtype)
    have h2 := codim_add_finrank (radical F)
    have h3 := codim_add_finrank Y
    omega

theorem contract_eq_of_sub_mem_radical {r : ℕ} (F : Form V (r+1)) {x y : V}
    (h : x - y ∈ radical F) : F.curryLeft x = F.curryLeft y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact h

theorem apply_eq_of_sub_mem_radical {r : ℕ} (F : Form V (r+1)) (x y : Fin (r+1) → V)
    (h : ∀ i, x i - y i ∈ radical F) : F x = F y := by
  have expand {m : ℕ} (G : Form V (m+1)) (v : Fin (m+1) → V) :
      G v = G.curryLeft (v 0) (Fin.tail v) := congrArg G (Fin.cons_self_tail v).symm
  induction r with
  | zero => rw [expand F x, expand F y, contract_eq_of_sub_mem_radical F (h 0),
      Subsingleton.elim (Fin.tail x) (Fin.tail y)]
  | succ r ih =>
    rw [expand F x, expand F y, contract_eq_of_sub_mem_radical F (h 0)]
    apply ih (F.curryLeft (y 0))
    intro i
    exact radical_le_contract F _ (h i.succ)

/-- A simple binary alternating form is uniquely determined by its radical. -/
theorem eq_of_simple_radical_eq [FiniteDimensional 𝔽 V] {r : ℕ}
    (F G : Form V (r+1)) (hF : IsSimple F) (hG : IsSimple G) (hK : radical F = radical G) :
    F = G := by
  classical
  let K := radical F
  obtain ⟨s, hs⟩ := K.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr K.mkQ_surjective)
  have lift (v : V) : v - s (K.mkQ v) ∈ K := by
    have hz : K.mkQ (s (K.mkQ v)) = K.mkQ v := LinearMap.congr_fun hs _
    apply (Submodule.Quotient.mk_eq_zero K).mp
    change K.mkQ (v - s (K.mkQ v)) = 0
    rw [map_sub, hz, sub_self]
  have hf (x : Fin (r+1) → V) : F x = F.compLinearMap s (K.mkQ ∘ x) :=
    apply_eq_of_sub_mem_radical F _ _ fun i => lift (x i)
  have hg (x : Fin (r+1) → V) : G x = G.compLinearMap s (K.mkQ ∘ x) :=
    apply_eq_of_sub_mem_radical G _ _ fun i => hK ▸ lift (x i)
  let e := Module.finBasisOfFinrankEq 𝔽 (V ⧸ K) hF.2
  have hfn : F.compLinearMap s ≠ 0 := by
    intro hz
    apply hF.1
    exact AlternatingMap.ext (fun x => by simpa [hz] using hf x)
  have hgn : G.compLinearMap s ≠ 0 := by
    intro hz
    apply hG.1
    exact AlternatingMap.ext (fun x => by simpa [hz] using hg x)
  have one (u : 𝔽) : u ≠ 0 → u = 1 := (show ∀ z : 𝔽, z ≠ 0 → z = 1 by decide) u
  have hsame : F.compLinearMap s = G.compLinearMap s := calc
    _ = e.det := by simpa [one _ ((F.compLinearMap s).map_basis_ne_zero_iff e |>.mpr hfn)] using
        (F.compLinearMap s).eq_smul_basis_det e
    _ = _ := by simpa [one _ ((G.compLinearMap s).map_basis_ne_zero_iff e |>.mpr hgn)] using
        ((G.compLinearMap s).eq_smul_basis_det e).symm
  exact AlternatingMap.ext (fun x => (hf x).trans (hsame ▸ (hg x).symm))

end AffineEvenCounts.AlternatingForms
