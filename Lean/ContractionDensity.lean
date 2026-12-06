module

public import AlternatingForms
public import Polarization
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith

/-! The density of simple contractions of a nonsimple binary alternating form.
The induction uses a vanishing hyperplane when one exists. In the complementary
case three hyperplanes containing a fixed radical account for all remaining
simple contractions. -/

@[expose] public section

namespace AffineSixteen.AlternatingForms

local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

/-- A direction qualifies if its contraction is zero or is a nonzero simple form. -/
def Eligible {r : ℕ} (F : Form V (r+2)) (a : V) : Prop :=
  F.curryLeft a = 0 ∨ IsSimple (F.curryLeft a)

theorem codim_ker_of_ne_zero [FiniteDimensional 𝔽 V] {f : Module.Dual 𝔽 V}
    (h : f ≠ 0) : codim f.ker = 1 := by
  have := f.finrank_ker_add_one_of_ne_zero h
  have := codim_add_finrank f.ker
  omega

/-- Two independent quotient coordinates give three hyperplanes through `K`
whose union is the entire binary space. -/
theorem exists_three_hyperplanes [FiniteDimensional 𝔽 V] (K : Submodule 𝔽 V)
    (hk : 2 ≤ codim K) :
    ∃ Y₀ Y₁ Y₂ : Submodule 𝔽 V,
      (codim Y₀ = 1 ∧ K ≤ Y₀) ∧ (codim Y₁ = 1 ∧ K ≤ Y₁) ∧
      (codim Y₂ = 1 ∧ K ≤ Y₂) ∧ ∀ a : V, a ∈ Y₀ ∨ a ∈ Y₁ ∨ a ∈ Y₂ := by
  let e := Module.finBasis 𝔽 (V ⧸ K)
  change 2 ≤ Module.finrank 𝔽 (V ⧸ K) at hk
  let i : Fin (Module.finrank 𝔽 (V ⧸ K)) := ⟨0, by omega⟩
  let j : Fin (Module.finrank 𝔽 (V ⧸ K)) := ⟨1, by omega⟩
  have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let f := (e.coord i).comp K.mkQ
  let g := (e.coord j).comp K.mkQ
  obtain ⟨x, hx⟩ := K.mkQ_surjective (e i)
  obtain ⟨y, hy⟩ := K.mkQ_surjective (e j)
  have hfx : f x = 1 := by
    change e.repr (K.mkQ x) i = 1
    rw [hx, e.repr_self, Finsupp.single_eq_same]
  have hgx : g x = 0 := by
    change e.repr (K.mkQ x) j = 0
    rw [hx, e.repr_self, Finsupp.single_eq_of_ne hij.symm]
  have hgy : g y = 1 := by
    change e.repr (K.mkQ y) j = 1
    rw [hy, e.repr_self, Finsupp.single_eq_same]
  have hf : f ≠ 0 := by intro he; simp [he] at hfx
  have hg : g ≠ 0 := by intro he; simp [he] at hgy
  have hfg : f + g ≠ 0 := by
    intro he
    have hh := congrArg (fun l : Module.Dual 𝔽 V => l x) he
    simp [hfx, hgx] at hh
  have hker : K ≤ f.ker ∧ K ≤ g.ker := by
    constructor <;> intro a ha <;>
      simp [f, g, LinearMap.mem_ker, show K.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ha]
  refine ⟨f.ker, g.ker, (f+g).ker, ⟨codim_ker_of_ne_zero hf, hker.1⟩,
    ⟨codim_ker_of_ne_zero hg, hker.2⟩, ⟨codim_ker_of_ne_zero hfg, ?_⟩, ?_⟩
  · intro a ha
    change f a + g a = 0
    rw [show f a = 0 from hker.1 ha, show g a = 0 from hker.2 ha, zero_add]
  · intro a
    exact (show ∀ p q : 𝔽, p = 0 ∨ q = 0 ∨ p + q = 0 by decide) (f a) (g a)

private theorem eligible_mem_vanishing_hyperplane [FiniteDimensional 𝔽 V] {r : ℕ}
    (F : Form V (r+3)) (hn : F ≠ 0) (hs : ¬ IsSimple F)
    (Y : Submodule 𝔽 V) (hy : codim Y = 1) (hz : restrict F Y = 0)
    {b : V} (hb : Eligible F b) : b ∈ Y := by
  by_contra hout
  have h := nonsimple_restrict_contract F hn hs Y hy hz hout
  rcases hb with hzero | hsimple
  · exact h.1 (by rw [hzero, restrict_zero])
  · exact h.2 (simple_restrict _ hsimple Y h.1)

private theorem eligible_maps_to_hyperplane [FiniteDimensional 𝔽 V] {r : ℕ}
    (F : Form V (r+3)) (Y : Submodule 𝔽 V) (v : V) (b : Y) (hb : Eligible F b.val) :
    Eligible (restrict (F.curryLeft v) Y) b := by
  unfold Eligible
  rw [contract_restrict, contract_comm]
  rcases hb with hz | hs
  · left
    rw [hz, AlternatingMap.curryLeft_zero, LinearMap.zero_apply, restrict_zero]
  · by_cases hc : (F.curryLeft b.val).curryLeft v = 0
    · left
      rw [hc, restrict_zero]
    · by_cases hh : restrict ((F.curryLeft b.val).curryLeft v) Y = 0
      · exact Or.inl hh
      · exact Or.inr (simple_restrict _ (simple_contract_of_ne_zero _ hs hc) Y hh)

theorem good_radical_on_hyperplane [FiniteDimensional 𝔽 V] {r : ℕ}
    (F : Form V (r+3)) {a b : V} (ha : IsSimple (F.curryLeft a))
    (hb : IsSimple (F.curryLeft b)) (hba : b ∉ radical (F.curryLeft a))
    (Y : Submodule 𝔽 V) (hy : codim Y = 1) (haY : radical (F.curryLeft a) ≤ Y)
    (hbY : b ∈ Y) : (⟨b, hbY⟩ : Y) ∈ radical (restrict F Y) := by
  have hnab : (F.curryLeft a).curryLeft b ≠ 0 := hba
  have hnba : (F.curryLeft b).curryLeft a ≠ 0 := by rwa [contract_comm F b a]
  have hrad : radical (F.curryLeft b) ≤ Y := calc
    _ ≤ radical (F.curryLeft b) ⊔ Submodule.span 𝔽 {a} := le_sup_left
    _ = radical ((F.curryLeft b).curryLeft a) := (radical_contract_of_simple _ hb hnba).symm
    _ = radical ((F.curryLeft a).curryLeft b) := by rw [contract_comm F]
    _ = radical (F.curryLeft a) ⊔ Submodule.span 𝔽 {b} := radical_contract_of_simple _ ha hnab
    _ ≤ Y := sup_le haY ((Submodule.span_singleton_le_iff_mem ..).mpr hbY)
  rw [mem_radical, contract_restrict]
  exact restrict_eq_zero_of_radical_le _ hb Y hy hrad

/-- Each radical inside a hyperplane is counted as an ambient subspace. -/
def restrictedRadical {r : ℕ} (F : Form V (r+1)) (Y : Submodule 𝔽 V) :
    Submodule 𝔽 V := (radical (restrict F Y)).map Y.subtype

theorem restrictedRadical_count [FiniteDimensional 𝔽 V] {r : ℕ}
    (F : Form V (r+1)) (Y : Submodule 𝔽 V) (hy : codim Y = 1) (hn : restrict F Y ≠ 0) :
    Nat.card (restrictedRadical F Y) * 2 ^ (r+2) ≤ Nat.card V := by
  let A := radical (restrict F Y)
  have he : Nat.card (restrictedRadical F Y) = Nat.card A :=
    (Nat.card_congr (A.equivMapOfInjective Y.subtype Y.injective_subtype).toEquiv).symm
  have hy' := card_mul_pow_codim Y
  rw [hy, pow_one] at hy'
  rw [he, pow_succ, ← Nat.mul_assoc, ← hy']
  exact Nat.mul_le_mul_right _ (radical_card_mul_pow_le _ hn)

private noncomputable def points [Finite V] (W : Submodule 𝔽 V) : Finset V :=
  (Set.toFinite (W : Set V)).toFinset

private theorem mem_points [Finite V] (W : Submodule 𝔽 V) (v : V) : v ∈ points W ↔ v ∈ W := by
  simp [points]

private theorem card_points [Finite V] (W : Submodule 𝔽 V) : (points W).card = Nat.card W :=
  (Nat.subtype_card (points W) (mem_points W)).symm

private theorem count_covered [Finite V] {p : V → Prop} (K A B C : Submodule 𝔽 V)
    (h : ∀ b, p b → b ∈ K ∨ b ∈ A ∨ b ∈ B ∨ b ∈ C) :
    Nat.card {b : V // p b} ≤ Nat.card K + Nat.card A + Nat.card B + Nat.card C := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S := Finset.univ.filter p
  have hs := Nat.subtype_card (p := p) S (by simp [S])
  have hsub : S ⊆ points K ∪ points A ∪ points B ∪ points C := by
    intro b hb
    have := h b (Finset.mem_filter.mp hb).2
    simpa only [Finset.mem_union, mem_points, or_assoc] using this
  rw [hs]
  have hle := Finset.card_le_card hsub
  have h₁ := Finset.card_union_le (points K) (points A)
  have h₂ := Finset.card_union_le (points K ∪ points A) (points B)
  have h₃ := Finset.card_union_le (points K ∪ points A ∪ points B) (points C)
  simp only [card_points] at h₁ h₂ h₃
  omega

private theorem count_without_vanishing_hyperplane [Finite V] [FiniteDimensional 𝔽 V]
    {r : ℕ} (F : Form V (r+3)) (hn : F ≠ 0)
    (hY : ∀ Y : Submodule 𝔽 V, codim Y = 1 → restrict F Y ≠ 0) :
    Nat.card {b : V // Eligible F b} * 2^(r+1) ≤ Nat.card V := by
  classical
  by_cases hsimple : ∃ a, IsSimple (F.curryLeft a)
  · obtain ⟨a, ha⟩ := hsimple
    let K := radical (F.curryLeft a)
    have hK : codim K = r+2 := ha.2
    obtain ⟨Y₀, Y₁, Y₂, h₀, h₁, h₂, hcover⟩ := exists_three_hyperplanes K (by omega)
    have cover b (hb : Eligible F b) : b ∈ K ∨
        b ∈ restrictedRadical F Y₀ ∨ b ∈ restrictedRadical F Y₁ ∨ b ∈ restrictedRadical F Y₂ := by
      by_cases hbk : b ∈ K
      · exact Or.inl hbk
      right
      cases hb with
      | inl hzero => exact (hbk (radical_le_contract F a hzero)).elim
      | inr hsb =>
        have hmem {Y : Submodule 𝔽 V} (h : codim Y = 1 ∧ K ≤ Y) (hbY : b ∈ Y) :
            b ∈ restrictedRadical F Y :=
          ⟨⟨b, hbY⟩, good_radical_on_hyperplane F ha hsb hbk Y h.1 h.2 hbY, rfl⟩
        rcases hcover b with h | h | h
        · exact Or.inl (hmem h₀ h)
        · exact Or.inr (Or.inl (hmem h₁ h))
        · exact Or.inr (Or.inr (hmem h₂ h))
    have hsum := count_covered K _ _ _ cover
    have hmul := Nat.mul_le_mul_right (2^(r+1)) hsum
    have hsize := card_mul_pow_codim K
    rw [hK] at hsize
    have hA := restrictedRadical_count F Y₀ h₀.1 (hY Y₀ h₀.1)
    have hB := restrictedRadical_count F Y₁ h₁.1 (hY Y₁ h₁.1)
    have hC := restrictedRadical_count F Y₂ h₂.1 (hY Y₂ h₂.1)
    simp only [pow_succ] at hmul hsize hA hB hC ⊢
    nlinarith only [hmul, hsize, hA, hB, hC]
  · have hk (b : {b : V // Eligible F b}) : b.val ∈ radical F := by
      rcases b.property with hz | hs
      · exact hz
      · exact (hsimple ⟨b.val, hs⟩).elim
    let i (b : {b : V // Eligible F b}) : radical F := ⟨b.val, hk b⟩
    have hcard := Nat.card_le_card_of_injective i
      (fun _ _ h => Subtype.ext (congrArg (fun z : radical F => z.val) h))
    exact (Nat.mul_le_mul hcard (Nat.pow_le_pow_right (by decide) (by omega : r+1 ≤ r+3))).trans
      (radical_card_mul_pow_le F hn)

/-- Lemma 4.1 of *Affine intersections divisible by sixteen* and Lemma 3.2
of the divisible-by-four proof. For a nonzero nonsimple form of order `r+2`,
the fraction of simple or zero contractions is at most `2^(-r)`. -/
theorem few_simple_contractions {r : ℕ} [Finite V] [FiniteDimensional 𝔽 V]
    (F : Form V (r+2)) (hn : F ≠ 0) (hns : ¬ IsSimple F) :
    Nat.card {a : V // Eligible F a} * 2^r ≤ Nat.card V := by
  classical
  induction r generalizing V with
  | zero =>
    rw [pow_zero, Nat.mul_one]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  | succ r ih =>
    by_cases hex : ∃ Y : Submodule 𝔽 V, codim Y = 1 ∧ restrict F Y = 0
    · obtain ⟨Y, hy, hz⟩ := hex
      obtain ⟨v, hv⟩ : ∃ v : V, v ∉ Y := by
        by_contra! hall
        have ht : Y = ⊤ := top_unique fun x _ => hall x
        rw [ht] at hy
        have hh := codim_add_finrank (⊤ : Submodule 𝔽 V)
        rw [finrank_top] at hh
        omega
      let G := restrict (F.curryLeft v) Y
      have hg := nonsimple_restrict_contract F hn hns Y hy hz hv
      have hrec := ih G hg.1 hg.2
      let i (b : {a : V // Eligible F a}) : {a : Y // Eligible G a} :=
        let y : Y := ⟨b.val, eligible_mem_vanishing_hyperplane F hn hns Y hy hz b.property⟩
        ⟨y, eligible_maps_to_hyperplane F Y v y b.property⟩
      have hcount := Nat.card_le_card_of_injective i
        (fun _ _ h => Subtype.ext (congrArg (fun z : {a : Y // Eligible G a} => z.val.val) h))
      have htotal := card_mul_pow_codim Y
      rw [hy, pow_one] at htotal
      rw [pow_succ, ← Nat.mul_assoc, ← htotal]
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hcount).trans hrec)
    · exact count_without_vanishing_hyperplane F hn (fun Y hy hz => hex ⟨Y, hy, hz⟩)

theorem uniformFraction_few_simple_contractions {r : ℕ} [Fintype V] [FiniteDimensional 𝔽 V]
    (F : Form V (r+2)) (hn : F ≠ 0) (hns : ¬ IsSimple F) :
    uniformFraction (Eligible F) ≤ 1 / (2 : ℚ)^r := by
  classical
  have h := few_simple_contractions F hn hns
  rw [Nat.subtype_card (Finset.univ.filter (Eligible F)) (by simp), Nat.card_eq_fintype_card] at h
  unfold uniformFraction
  apply (div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast h

end AffineSixteen.AlternatingForms
