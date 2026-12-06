module

public import SmallSupportCubes
public import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith

/-! Counts for the symmetric difference of two binary affine flats. -/

@[expose] public section
namespace AffineEvenCounts.SmallSupport
open scoped Classical symmDiff

variable {V T U : Type*} [AddCommGroup V] [Module Bit V] [Fintype V]
variable [AddCommGroup T] [Module Bit T] [AddCommGroup U] [Module Bit U]

noncomputable def fiber (L : V →ₗ[Bit] T) (b : T) : Finset V :=
  Finset.univ.filter (fun x => L x = b)

@[simp] theorem mem_fiber (L : V →ₗ[Bit] T) (b : T) (x : V) : x ∈ fiber L b ↔ L x = b := by
  simp [fiber]

omit [Module Bit V] [Fintype V] in
private theorem card_of_shift (S T' : Finset V) (v : V) (he : ∀ x, x ∈ S ↔ x + v ∈ T') :
    S.card = T'.card := by
  refine Finset.card_bij (fun x _ => x + v) (fun x hx => (he x).mp hx)
    (fun _ _ _ _ h => add_right_cancel h) ?_
  intro b hb
  refine ⟨b-v, (he _).mpr ?_, sub_add_cancel _ _⟩
  simpa using hb

theorem card_fiber_at (L : V →ₗ[Bit] T) (v : V) :
    (fiber L (L v)).card = 2 ^ Module.finrank Bit L.ker := by
  classical
  let _ : Fintype L.ker := Fintype.ofFinite _
  have hi : (fiber L 0).card = (fiber L (L v)).card := by
    apply card_of_shift _ _ v
    intro x; simp
  rw [← hi]
  calc
    _ = Fintype.card L.ker := by
      rw [Fintype.card_of_subtype (fiber L 0) (fun x => (mem_fiber L 0 x).trans LinearMap.mem_ker.symm)]
    _ = _ := by rw [Module.card_eq_pow_finrank (K := Bit), ZMod.card]

omit [AddCommGroup V] [Module Bit V] [Fintype V] in
theorem symmDiff_card_relation (H K : Finset V) :
    (H ∆ K).card + 2 * (H ∩ K).card = H.card + K.card := by
  have h₁ := Finset.card_sdiff_add_card_inter H K
  have h₂ := Finset.card_sdiff_add_card_inter K H
  rw [Finset.inter_comm K H] at h₂
  have hdis : Disjoint (H \ K) (K \ H) := by
    rw [Finset.disjoint_left]
    intro x h k
    exact (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp k).1
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdis]
  omega

theorem inter_fiber (L : V →ₗ[Bit] T) (M : V →ₗ[Bit] U) (b : T) (c : U) :
    fiber L b ∩ fiber M c = fiber (L.prod M) (b,c) := by
  ext x; simp [Prod.ext_iff]

/-- The index of a nonempty intersection in either of its two parent flats
is a power of two. -/
theorem intersection_index (L : V →ₗ[Bit] T) (M : V →ₗ[Bit] U) (b : T) (c : U)
    (hi : (fiber L b ∩ fiber M c).Nonempty) :
    ∃ t : ℕ, (fiber L b).card = 2 ^ t * (fiber L b ∩ fiber M c).card := by
  obtain ⟨v,hv⟩ := hi
  obtain ⟨hv₁,hv₂⟩ := Finset.mem_inter.mp hv
  rw [mem_fiber] at hv₁ hv₂
  subst b c
  have hl : LinearMap.ker (L.prod M) ≤ LinearMap.ker L := by
    intro x hx
    exact congrArg Prod.fst (LinearMap.mem_ker.mp hx)
  have hr := Submodule.finrank_mono hl
  refine ⟨Module.finrank Bit L.ker - Module.finrank Bit (L.prod M).ker, ?_⟩
  rw [inter_fiber, ← show (L.prod M) v = (L v, M v) from rfl, card_fiber_at, card_fiber_at,
    ← pow_add, Nat.sub_add_cancel hr]

omit [Fintype V] in
private theorem binary_zero (x : V) : x + x = 0 := by
  simpa only [neg_bitSpace x] using neg_add_cancel x

/-- The ordered Schur triples in a finite set. -/
noncomputable def tripleCount (S : Finset V) : ℕ :=
  (Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∈ S ∧ p.1+p.2 ∈ S)).card

private noncomputable def partners (S : Finset V) (x : V) : Finset V :=
  Finset.univ.filter (fun y => y ∈ S ∧ x+y ∈ S)

omit [Module Bit V] in
private theorem triple_sum (S : Finset V) : tripleCount S = ∑ x ∈ S, (partners S x).card := by
  classical
  unfold tripleCount partners
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  have hu (f : V → ℕ) : (∑ x ∈ S, f x) = ∑ x, if x ∈ S then f x else 0 := by
    rw [← Finset.sum_filter]; simp
  rw [hu]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ S <;> simp [hx]

/-- At index four, a symmetric difference containing zero has the same
number of ordered triples as the square of the size of either parent flat. -/
theorem triple_fiber_symmDiff (L : V →ₗ[Bit] T) (M : V →ₗ[Bit] U) (b : U)
    (hb : b ≠ 0) (hi : (fiber L 0 ∩ fiber M b).Nonempty)
    (hsize : (fiber L 0).card = (fiber M b).card)
    (hindex : (fiber L 0).card = 4 * (fiber L 0 ∩ fiber M b).card) :
    tripleCount (fiber L 0 ∆ fiber M b) = (fiber L 0).card ^ 2 := by
  classical
  let H := fiber L 0
  let K := fiber M b
  let I := H ∩ K
  let C := H ∩ fiber M 0
  let S := H ∆ K
  have memS (y : V) : y ∈ S ↔ (L y = 0 ∧ M y ≠ b) ∨ (M y = b ∧ L y ≠ 0) := by
    simp only [S,H,K,Finset.mem_symmDiff,mem_fiber]
  have memC (y : V) : y ∈ C ↔ L y = 0 ∧ M y = 0 := by simp [C,H]
  have memI (y : V) : y ∈ I ↔ L y = 0 ∧ M y = b := by simp [I,H,K]
  obtain ⟨w, hw⟩ := hi
  obtain ⟨hwL, hwM⟩ := (memI w).mp hw
  have cs : C ⊆ S := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := (memC x).mp hx
    exact (memS x).mpr (Or.inl ⟨h₁, h₂.trans_ne hb.symm⟩)
  have hcardC : C.card = I.card := by
    apply card_of_shift C I w
    intro x
    simp [memC,memI,map_add,hwL,hwM]
  change H.card = 4 * I.card at hindex
  have hcardS : S.card = 6 * I.card := by
    have h := symmDiff_card_relation H K
    change S.card + 2 * I.card = H.card + K.card at h
    change H.card = K.card at hsize
    omega
  have hper (x : V) (hx : x ∈ C) : (partners S x).card = S.card := by
    obtain ⟨hl,hm⟩ := (memC x).mp hx
    congr 1; ext y
    simp [partners, memS, map_add, hl, hm]
  have hnp (x : V) (hx : x ∈ S) (hxc : x ∉ C) : (partners S x).card = 2 * I.card := by
    rcases (memS x).mp hx with ⟨hl,hm⟩ | ⟨hm,hl⟩
    · have hm₀ : M x ≠ 0 := fun h => hxc ((memC x).mpr ⟨hl,h⟩)
      let J := H.filter (fun y => M (y+x) = b)
      have hJ (y : V) : y ∈ J ↔ L y = 0 ∧ M y + M x = b := by simp [J,H]
      have hCardJ : J.card = I.card := by
        apply card_of_shift J I x
        intro y; simp [hJ, memI, hl]
      have dis : Disjoint I J := by
        rw [Finset.disjoint_left]
        intro y hy hz
        obtain ⟨_,hi'⟩ := (memI y).mp hy
        obtain ⟨_,hj'⟩ := (hJ y).mp hz
        rw [hi'] at hj'
        exact hm₀ (by simpa using hj')
      have inc : I ∪ J ⊆ H := by
        intro y hy
        rcases Finset.mem_union.mp hy with hy | hy
        · exact (Finset.mem_inter.mp hy).1
        · exact (Finset.mem_filter.mp hy).1
      have eqp : partners S x = H \ (I ∪ J) := by
        ext y
        simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and, memS, Finset.mem_sdiff,
          Finset.mem_union, memI, hJ, H, mem_fiber, map_add, hl, zero_add, add_comm (M x) (M y)]
        by_cases hy : L y = 0
        · simp [hy, not_or]
        · by_cases hm' : M y = b
          · simp [hy, hm', hm₀]
          · simp [hy, hm']
      have he := Finset.card_sdiff_add_card_eq_card inc
      rw [Finset.card_union_of_disjoint dis, hCardJ, ← eqp] at he
      omega
    · let D := fiber L (L x) ∩ K
      have hD (y : V) : y ∈ D ↔ L y = L x ∧ M y = b := by simp [D,K]
      have hdcard : C.card = D.card := by
        apply card_of_shift C D x
        intro y; simp [memC, hD, map_add, hm]
      have dis : Disjoint C D := by
        rw [Finset.disjoint_left]
        exact fun y hy hz => hl (((hD y).mp hz).1.symm.trans ((memC y).mp hy).1)
      have heq (y : V) : L x + L y = 0 ↔ L y = L x := by
        rw [add_eq_zero_iff_eq_neg, neg_bitSpace, eq_comm]
      have eqp : partners S x = C ∪ D := by
        ext y
        simp only [partners,Finset.mem_filter,Finset.mem_univ,true_and,memS,Finset.mem_union,
          memC,hD,map_add,hm,heq,add_eq_left]
        by_cases hy : L y = 0 <;> by_cases hm' : M y = b <;> simp_all [Ne.symm hl]
      rw [eqp, Finset.card_union_of_disjoint dis, ← hdcard, hcardC]
      omega
  change tripleCount S = H.card ^ 2
  rw [triple_sum, ← Finset.sum_sdiff cs,
    Finset.sum_const_nat (s := C) (fun x hx => hper x hx),
    Finset.sum_const_nat (s := S \ C) (fun x hx =>
      hnp x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2)]
  have he := Finset.card_sdiff_add_card_eq_card cs
  have hc : (S \ C).card = 5 * I.card := by omega
  rw [hc,hcardS,hcardC,hindex]
  ring

end AffineEvenCounts.SmallSupport
