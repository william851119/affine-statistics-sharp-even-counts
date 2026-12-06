module

public import QuadraticFourCertificate
public import CubicLinearWhole

/-! The four-variable survivor counts in the rank-four cubic argument. -/

@[expose] public section
open scoped BigOperators Classical
namespace AffineEvenCounts.QuadraticFour
open CubicEight CubicLinearCore Certificate
local notation "𝔽" => ZMod 2

private theorem bit_inj (a b : Bool) : bit a=bit b ↔ a=b := by revert a b; decide
private theorem bit_zero (a : Bool) : bit a=0 ↔ a=false := by cases a <;> decide

private def encode (e : Space ≃ₗ[𝔽] Space) : Fin 16 ≃ Space := pointEquiv.trans e.toEquiv

private theorem encode_zero (e : Space ≃ₗ[𝔽] Space) : encode e 0=0 := by
  change e (point 0)=0
  rw [show point 0=0 by decide,map_zero]

private theorem same_iff {q : Space→𝔽} (e : Space ≃ₗ[𝔽] Space) {m : ℕ}
    (h : ∀ i : Fin 16, bit (m.testBit i.val)=q (encode e i)) (i j : Fin 16) :
    same m (i,j) ↔ q (encode e i)=q (encode e j) ∧ q (encode e j)=q (encode e i+encode e j) := by
  have ht := h (index (point i+point j))
  change bit (m.testBit (index (point i+point j)).val)=q (e (point (index (point i+point j)))) at ht
  rw [index_add,index_point,index_point,point_index,map_add] at ht
  change bit (m.testBit (i.val ^^^ j.val))=q (encode e i+encode e j) at ht
  rw [←ht,←h i,←h j,bit_inj,bit_inj]
  rfl

private theorem std_rows (q : Space→𝔽) (e : Space ≃ₗ[𝔽] Space) (hq : ∀ v,q (e v)=standard v)
    (p : Row) : p∈rows ↔ independentSurvivor q (encode e p.1) (encode e p.2) := by
  have he (i : Fin 16) : bit ((7918:ℕ).testBit i.val)=q (encode e i) :=
    (standard_table i).trans (hq (point i)).symm
  have hn (i : Fin 16) : encode e i=0 ↔ i=0 := (encode e).injective.eq_iff' (encode_zero e)
  simp only [rows,Finset.mem_filter,Finset.mem_univ,true_and,independentSurvivor,same_iff e he]
  exact and_congr (not_congr (hn p.1)).symm (and_congr (not_congr (hn p.2)).symm
    (and_congr (not_congr (encode e).injective.eq_iff).symm Iff.rfl))

private theorem filtered_equiv {A B : Type*} [Fintype B] (e : A ≃ B) (S : Finset A) (P : B→Prop)
    (hs : ∀ a, a∈S ↔ P (e a)) :
    (Finset.univ.filter P).card=S.card := by
  apply Finset.card_bij' (fun b _=>e.symm b) (fun a _=>e a)
  · intro b hb
    exact (hs _).mpr (by simpa using (Finset.mem_filter.mp hb).2)
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hs _).mp ha⟩
  · intro b _; exact e.apply_symm_apply b
  · intro a _; exact e.symm_apply_apply a

private theorem repro_linear (L : Space→ₗ[𝔽]𝔽) (m : Fin 16) (hm : point m=fun i=>L (basis i))
    (i : Fin 16) : bit ((hyperplaneTable m).testBit i.val)=L (point i) := by
  have table_dot (m i : Fin 16) : bit ((hyperplaneTable m).testBit i.val)=
      point i 0*point m 0+point i 1*point m 1+point i 2*point m 2+point i 3*point m 3 := by
    revert m i; decide +kernel
  have hd : point i 0 • basis 0+point i 1 • basis 1+point i 2 • basis 2+point i 3 • basis 3=point i := by
    funext j; fin_cases j <;> simp [basis]
  rw [table_dot,hm]
  exact (by simpa only [map_add,map_smul,smul_eq_mul] using congrArg L hd)

theorem survivor_counts {q : Space→𝔽} (hq : HasDegreeLE 2 q) (h0 : q 0=0) (hb : bias q= -1/4) :
    (𝔼 i, 𝔼 j, TwoPoint.bit (independentSurvivor q i j)) ≤ 60/256 ∧
    ∀ (L : Space→ₗ[𝔽]𝔽), L≠0 → (𝔼 i, 𝔼 j, TwoPoint.bit (i∈L.ker)*TwoPoint.bit (j∈L.ker)*
      TwoPoint.bit (independentSurvivor q i j))≤24/256 := by
  obtain ⟨e,he⟩ := normal_form hq h0 hb
  let E := (encode e).prodCongr (encode e)
  have hcard : Fintype.card (Space×Space)=256 := by simp [Space,Point,Fintype.card_pi,ZMod.card]
  have hprob (P : Space×Space→Prop) :
      (𝔼 i,𝔼 j,TwoPoint.bit (P (i,j)))=(Finset.univ.filter P).card/(256:ℚ) := by
    have hp : (𝔼 z : Space×Space,TwoPoint.bit (P z))=𝔼 i, 𝔼 j,TwoPoint.bit (P (i,j)) := by
      rw [←Finset.univ_product_univ,Finset.expect_product]
    rw [←hp,←TwoPoint.fraction_eq_expect]
    simp [uniformFraction,hcard]
  constructor
  · have ht := filtered_equiv E rows (fun z=>independentSurvivor q z.1 z.2) (std_rows q e he)
    exact ((hprob (fun z=>independentSurvivor q z.1 z.2)).trans (by rw [ht,rows_card]; norm_num)).le
  · intro L hL
    let l := L.comp e.toLinearMap
    let m := index (fun i=>l (basis i))
    have hh (i : Fin 16) : bit ((hyperplaneTable m).testBit i.val)=L (encode e i) :=
      repro_linear l m (point_index _) i
    have hm : m≠0 := by
      intro hm
      apply hL
      apply LinearMap.ext
      intro v
      obtain ⟨i,rfl⟩ := (encode e).surjective v
      have hx := hh i
      rw [hm,show hyperplaneTable 0=0 by decide,Nat.zero_testBit] at hx
      exact hx.symm
    let P := fun z : Space×Space=>z.1∈L.ker ∧ z.2∈L.ker ∧ independentSurvivor q z.1 z.2
    let S := rows.filter (fun z=> (hyperplaneTable m).testBit z.1.val=false ∧ (hyperplaneTable m).testBit z.2.val=false)
    have ht := filtered_equiv E S P (by
      intro z
      change z∈rows.filter _ ↔ (L (encode e z.1)=0 ∧ L (encode e z.2)=0 ∧ independentSurvivor q (encode e z.1) (encode e z.2))
      rw [Finset.mem_filter,std_rows q e he,←hh z.1,←hh z.2,bit_zero,bit_zero]
      exact ⟨fun h=>⟨h.2.1,h.2.2,h.1⟩,fun h=>⟨h.2.2,h.1,h.2.1⟩⟩)
    have hid (i j : Space) : TwoPoint.bit (i∈L.ker)*TwoPoint.bit (j∈L.ker)*TwoPoint.bit (independentSurvivor q i j)
        = TwoPoint.bit (P (i,j)) := by
      change TwoPoint.bit (i∈L.ker)*TwoPoint.bit (j∈L.ker)*TwoPoint.bit (independentSurvivor q i j)=
        TwoPoint.bit (i∈L.ker ∧ j∈L.ker ∧ independentSurvivor q i j)
      by_cases hi : i∈L.ker <;> by_cases hj : j∈L.ker <;>
        simp only [TwoPoint.bit,hi,hj,ite_true,ite_false,true_and,false_and,zero_mul,mul_zero,one_mul]
    simp only [hid]
    rw [hprob,ht]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hyperplane_count m hm) (by norm_num)

/-- Independent monochromatic ordered pairs common to a normalized elliptic
quadratic and an admissible second quadratic number at most thirty. -/
theorem coloring_bound : CubicLinearWhole.ColoringBound := by
  intro q L hq hq0 hb hL hL0 hn hd hμ hν
  obtain ⟨e,he⟩ := normal_form hq hq0 hb
  let E := (encode e).prodCongr (encode e)
  let g := L ∘ e
  have hg : HasDegreeLE 2 g := hL.compHom e.toLinearMap.toAddMonoidHom
  have hg0 : g 0=0 := by simp [g,hL0]
  obtain ⟨c,hc⟩ := exists_code hg hg0
  let m := table c.val
  have hm (i : Fin 16) : bit (m.testBit i.val)=g (point i) := (table_eval c i).trans (congrFun hc (point i)).symm
  have hm' (i : Fin 16) : bit (m.testBit i.val)=L (encode e i) := hm i
  have hsum (i : Fin 16) : bit ((m ^^^ 7918).testBit i.val)=((L+q)∘e) (point i) := by
    rw [Nat.testBit_xor,bit_xor,hm,standard_table]
    change L (e (point i))+standard (point i)=L (e (point i))+q (e (point i))
    rw [he]
  have hne : m≠0 := by
    intro hz; apply hn
    funext v
    obtain ⟨i,rfl⟩ := (encode e).surjective v
    have h := hm' i; rw [hz,Nat.zero_testBit] at h; exact h.symm
  have hneq : m≠7918 := by
    intro hz; apply hd; funext v
    obtain ⟨i,rfl⟩ := (encode e).surjective v
    have h := hm' i
    rw [hz,standard_table] at h
    exact h.symm.trans (he (point i)).symm
  have h_weight {q' : Space→𝔽} {n : ℕ} (h : ∀ i : Fin 16, bit (n.testBit i.val)=(q'∘e) (point i))
      (hμ' : bias q'≠ -1/2) : weight n≠12 := by
    intro hw
    have ht := bias_table h
    change bias (q'∘e.toLinearMap)=_ at ht
    rw [CubicAnchor.bias_pullback e.toLinearMap e.surjective,hw] at ht
    exact hμ' (by norm_num at ht ⊢; exact ht)
  have good := coloring_count c hne hneq (h_weight hm' hμ) (h_weight hsum hν)
  have ht := filtered_equiv E (rows.filter (same m)) (CubicLinearWhole.surviving q L) (by
    intro z
    rw [Finset.mem_filter,std_rows q e he,same_iff e hm']
    change (_∧_∧_∧_∧_)∧_∧_ ↔ _∧_∧_∧_∧_∧_∧_
    tauto)
  exact ht.trans_le good

end AffineEvenCounts.QuadraticFour
