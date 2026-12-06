module

public import ContractionDensity
public import PluckerQuadratics
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Radicals of linear families of simple binary alternating forms. -/

@[expose] public section
namespace AffineEvenCounts.AlternatingForms
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]

theorem codim_eq_of_le {X Y : Submodule 𝔽 V} (hxy : X ≤ Y) (h : codim X=codim Y) : X=Y := by
  apply Submodule.eq_of_le_of_finrank_eq hxy
  have := codim_add_finrank X
  have := codim_add_finrank Y
  omega

theorem codim_dimension_formula (X Y : Submodule 𝔽 V) :
    codim (X ⊓ Y) + codim (X ⊔ Y) = codim X + codim Y := by
  have := codim_add_finrank X
  have := codim_add_finrank Y
  have := codim_add_finrank (X ⊓ Y)
  have := codim_add_finrank (X ⊔ Y)
  have := Submodule.finrank_sup_add_finrank_inf_eq X Y
  omega

/-- If two simple forms have simple or zero sum, their radicals intersect
in relative codimension at most one. -/
theorem simple_adjacent {r : ℕ} {F G : Form V (r+2)} (hf : IsSimple F) (hg : IsSimple G)
    (hs : F+G=0 ∨ IsSimple (F+G)) : codim (radical F ⊓ radical G) ≤ r+3 := by
  by_cases hk : radical F=radical G
  · rw [hk, inf_idem, hg.2]; omega
  have hn : ¬radical F ≤ radical G := fun hle => hk (codim_eq_of_le hle (hf.2.trans hg.2.symm))
  obtain ⟨a, ha, ha'⟩ := IsConcreteLE.not_le_iff_exists.mp hn
  have hfa : F.curryLeft a=0 := ha
  have hga : G.curryLeft a≠0 := ha'
  have he : (F+G).curryLeft a = G.curryLeft a := by simp [hfa]
  have hh := hs.resolve_left (fun h => hga (by simpa [h] using he.symm))
  have hle : radical (F+G) ≤ radical G ⊔ Submodule.span 𝔽 {a} := by
    rw [← radical_contract_of_simple G hg hga, ←he]
    exact radical_le_contract _ _
  have hinf : radical (F+G) ⊓ radical G = radical F ⊓ radical G := by
    ext v
    change ((F+G).curryLeft v=0 ∧ G.curryLeft v=0) ↔ F.curryLeft v=0 ∧ G.curryLeft v=0
    simp only [AlternatingMap.curryLeft_add, LinearMap.add_apply]
    constructor <;> rintro ⟨h1,h2⟩ <;> simp_all
  have hinc := codim_antitone (sup_le hle (show radical G ≤ _ from le_sup_left))
  have hd := codim_dimension_formula (radical (F+G)) (radical G)
  rw [hinf, hh.2, hg.2] at hd
  have h1 := codim_add_finrank (radical G ⊔ Submodule.span 𝔽 {a})
  rw [Submodule.finrank_sup_span_singleton ha'] at h1
  have h2 := codim_add_finrank (radical G)
  rw [hg.2] at h2
  omega

private theorem adjacent_dimensions {k : ℕ} {X Y : Submodule 𝔽 V}
    (hx : codim X=k) (hy : codim Y=k) (hne : X≠Y) (hadj : codim (X⊓Y) ≤ k+1) :
    codim (X⊓Y)=k+1 ∧ codim (X⊔Y)+1=k := by
  have h0 := codim_antitone (inf_le_left (a := X) (b := Y))
  have h1 : codim (X⊓Y) ≠ k := by
    intro h
    exact hne ((codim_eq_of_le inf_le_left (h.trans hx.symm)).symm.trans
      (codim_eq_of_le inf_le_right (h.trans hy.symm)))
  have := codim_dimension_formula X Y
  omega

/-- Three pairwise adjacent subspaces in a single Grassmannian either meet
the reference subspace in the same hyperplane, or generate the same extension. -/
private theorem adjacent_triangle {k : ℕ} {K X Y : Submodule 𝔽 V}
    (hk : codim K=k) (hx : codim X=k) (hy : codim Y=k) (hnx : K≠X) (hny : K≠Y)
    (hkx : codim (K⊓X) ≤ k+1) (hky : codim (K⊓Y) ≤ k+1) (hxy : codim (X⊓Y) ≤ k+1) :
    K⊓X=K⊓Y ∨ K⊔X=K⊔Y := by
  obtain ⟨hix,hjx⟩ := adjacent_dimensions hk hx hnx hkx
  obtain ⟨hiy,hjy⟩ := adjacent_dimensions hk hy hny hky
  by_cases hj : K⊔X=K⊔Y
  · exact Or.inr hj
  left
  have hmeet : (K⊔X) ⊓ (K⊔Y) = K := by
    let J := (K⊔X) ⊓ (K⊔Y)
    have hKJ : K ≤ J := le_inf le_sup_left le_sup_left
    have hmin : codim J ≤ k := (codim_antitone hKJ).trans hk.le
    have hjl := codim_antitone (inf_le_left (a := K⊔X) (b := K⊔Y))
    change codim (K⊔X) ≤ codim J at hjl
    have hjn : codim J ≠ codim (K⊔X) := by
      intro he
      exact hj ((codim_eq_of_le (X := J) inf_le_left he).symm.trans
        (codim_eq_of_le (X := J) inf_le_right (by omega)))
    exact (codim_eq_of_le hKJ (by omega)).symm
  have hinc : X⊓Y ≤ K := hmeet ▸ le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)
  have il : X⊓Y ≤ K⊓X := le_inf hinc inf_le_left
  have ir : X⊓Y ≤ K⊓Y := le_inf hinc inf_le_right
  have iid := codim_antitone il
  exact (codim_eq_of_le il (by omega)).symm.trans (codim_eq_of_le ir (by omega))

theorem exists_hyperplane_above (K : Submodule 𝔽 V) (hk : 0<codim K) :
    ∃ Y : Submodule 𝔽 V, codim Y=1 ∧ K≤Y := by
  have hnt : K≠⊤ := by
    intro e
    have h := codim_add_finrank K
    rw [e, finrank_top] at h
    rw [e] at hk
    omega
  obtain ⟨v, _, hv⟩ := IsConcreteLE.not_le_iff_exists.mp
    (show ¬(⊤ : Submodule 𝔽 V)≤K from fun h => hnt (top_le_iff.mp h))
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one 𝔽 (show K.mkQ v≠0 from
    fun h => hv ((Submodule.Quotient.mk_eq_zero K).mp h))
  let g := f.comp K.mkQ
  have hg : g≠0 := by
    intro h
    have h' := LinearMap.congr_fun h v
    exact zero_ne_one (h'.symm.trans hf)
  refine ⟨g.ker, codim_ker_of_ne_zero hg, ?_⟩
  intro x hx
  change f (K.mkQ x)=0
  rw [show K.mkQ x=0 from (Submodule.Quotient.mk_eq_zero K).mpr hx, map_zero]

/-- The star/top dichotomy for a pairwise-adjacent family of binary subspaces,
in the radical formulation. -/
theorem star_or_top {k : ℕ} (D : Set (Submodule 𝔽 V)) (K : Submodule 𝔽 V) (hK : K∈D)
    (hd : ∀ X∈D, codim X=k+2) (hadj : ∀ X∈D, ∀ Y∈D, codim (X⊓Y) ≤ k+3) :
    (∃ Y : Submodule 𝔽 V, codim Y=1 ∧ ∀ X∈D, X≤Y) ∨
    (∃ I : Submodule 𝔽 V, codim I=k+3 ∧ ∀ X∈D, I≤X) := by
  classical
  by_cases hs : ∀ X∈D, X=K
  · obtain ⟨Y,hy,hKY⟩ := exists_hyperplane_above K (by rw [hd K hK]; omega)
    exact Or.inl ⟨Y,hy,fun X hX => hs X hX ▸ hKY⟩
  push Not at hs
  obtain ⟨X,hX,hXK⟩ := hs
  have hdim := adjacent_dimensions (hd K hK) (hd X hX) hXK.symm (hadj K hK X hX)
  by_cases hall : ∀ T∈D, T≤K⊔X
  · obtain ⟨Y,hy,hsp⟩ := exists_hyperplane_above (K⊔X) (by omega)
    exact Or.inl ⟨Y,hy,fun T hT => (hall T hT).trans hsp⟩
  push Not at hall
  obtain ⟨Y,hY,hy⟩ := hall
  have hKY : K ≠ Y := fun he => hy (he ▸ le_sup_left)
  have hsxy : K⊔X ≠ K⊔Y := fun he => hy (he ▸ le_sup_right)
  have triangle {A B : Submodule 𝔽 V} (ha : A∈D) (hb : B∈D) (hna : K≠A) (hnb : K≠B) :=
    adjacent_triangle (hd K hK) (hd A ha) (hd B hb) hna hnb (hadj K hK A ha)
      (hadj K hK B hb) (hadj A ha B hb)
  have hixy := (triangle hX hY hXK.symm hKY).resolve_right hsxy
  refine Or.inr ⟨K⊓X, hdim.1, ?_⟩
  intro T hT
  by_cases he : K=T
  · exact he ▸ inf_le_left
  rcases triangle hX hT hXK.symm he with hi | hj
  · exact hi ▸ inf_le_right
  · have hiy := (triangle hY hT hKY he).resolve_right (fun hy' => hsxy (hj.trans hy'.symm))
    exact (hixy.trans hiy) ▸ inf_le_right

private theorem restrict_zero_of_many_directions {r : ℕ} (F : Form V (r+1)) (Y I : Submodule 𝔽 V)
    (hy : codim Y=1) (hI : I≤Y) (hc : codim I ≤ r+1)
    (hz : ∀ i : I, restrict (F.curryLeft i.val) Y=0) : restrict F Y=0 := by
  by_contra hn
  have hle : I.comap Y.subtype ≤ radical (restrict F Y) := by
    intro y hy'
    rw [mem_radical,contract_restrict]
    exact hz ⟨y.val,hy'⟩
  have hadj := (order_le_codim_radical _ hn).trans (codim_antitone hle)
  have hf := (Submodule.comapSubtypeEquivOfLe hI).finrank_eq
  have h1 := codim_add_finrank (I.comap Y.subtype)
  have h2 := codim_add_finrank I
  have h3 := codim_add_finrank Y
  omega

/-- In the absence of a linear factor, the restriction of the contraction
family to the radical of a simple contraction contains a nonsimple member. -/
theorem nonsimple_on_radical {r : ℕ} (F : Form V (r+3)) {a : V} (ha : IsSimple (F.curryLeft a))
    (hY : ∀ Y : Submodule 𝔽 V, codim Y=1 → restrict F Y ≠ 0) :
    ∃ b ∈ radical (F.curryLeft a), F.curryLeft b≠0 ∧ ¬IsSimple (F.curryLeft b) := by
  classical
  let K := radical (F.curryLeft a)
  by_contra! hbad
  let D := {X : Submodule 𝔽 V | ∃ b∈K, IsSimple (F.curryLeft b) ∧ X=radical (F.curryLeft b)}
  have hK : K∈D := ⟨a,F.curryLeft_same a,ha,rfl⟩
  have hcod : ∀ X∈D, codim X=r+2 := by
    rintro _ ⟨b,_,hb,rfl⟩; exact hb.2
  have hadj : ∀ X∈D, ∀ Y∈D, codim (X⊓Y)≤r+3 := by
    rintro _ ⟨b,hb,hb',rfl⟩ _ ⟨c,hc,hc',rfl⟩
    apply simple_adjacent hb' hc'
    rw [← map_add]
    by_cases hz : F.curryLeft (b+c)=0
    · exact Or.inl hz
    · exact Or.inr (hbad _ (K.add_mem hb hc) hz)
  rcases star_or_top D K hK hcod hadj with ⟨Y,hy,hs⟩ | ⟨I,hi,hs⟩
  · apply hY Y hy
    apply restrict_zero_of_many_directions F Y K hy (hs K hK) (by rw [ha.2]; omega)
    intro b
    by_cases hz : F.curryLeft b.val=0
    · rw [hz,restrict_zero]
    · have hb := hbad _ b.property hz
      exact restrict_eq_zero_of_radical_le _ hb Y hy (hs _ ⟨b.val,b.property,hb,rfl⟩)
  · obtain ⟨Y, hy, hKY⟩ := exists_hyperplane_above K (by change 0<codim (radical _); rw [ha.2]; omega)
    apply hY Y hy
    apply restrict_zero_of_many_directions F Y I hy ((hs K hK).trans hKY) hi.le
    intro i
    have hker : K ≤ radical (F.curryLeft i.val) := by
      intro b hb
      rw [mem_radical, contract_comm]
      by_cases hz : F.curryLeft b=0
      · simp [hz]
      · exact hs _ ⟨b,hb,hbad b hb hz,rfl⟩ i.property
    by_cases hz : F.curryLeft i.val=0
    · rw [hz,restrict_zero]
    · have hdim := (order_le_codim_radical _ hz).antisymm
          ((codim_antitone hker).trans ha.2.le)
      have heq := codim_eq_of_le hker (ha.2.trans hdim)
      exact restrict_eq_zero_of_radical_le _ ⟨hz,hdim.symm⟩ Y hy (heq ▸ hKY)

end AffineEvenCounts.AlternatingForms
