module

public import CubicSimpleSlices
public import CubicSlopeMatching
public import CubicSeparated
public import SingletonTables

/-! The simple-core case of the sharp nonbasic cubic estimate. -/

@[expose] public section
namespace AffineEvenCounts.CubicSimpleCore
open scoped BigOperators Classical
open CubicRows CubicEight CubicFourRowCore CubicSingleton CubicSimpleSlices
  CubicSlopeMatching ClassicalPhases AlternatingForms SingletonTables
local notation "𝔽" => ZMod 2
variable {Z : Type*} [AddCommGroup Z] [Module 𝔽 Z] [Fintype Z]

private theorem odd_table (p : E) (l : Walsh.Dual E) (a : 𝔽) : oddTable (table p l a) := by
  have h : (∑ e : E,e)=0 := by decide +kernel
  have hc : Fintype.card E=8 := by simp [E,Point,Fintype.card_pi,ZMod.card]
  have ha : (8:ℕ) • a=0 := (show ∀ z : 𝔽,(8:ℕ) • z=0 by decide) a
  have hl : (∑ x : E,l x)=0 := by rw [← map_sum, h, map_zero]
  simp only [oddTable,table,Finset.sum_add_distrib,hl,Finset.sum_const,
    Finset.card_univ,hc,ha,add_zero]
  simp [spike]

private theorem represented (F : B→E×Z→𝔽) (p : B→E) (l : B→Walsh.Dual E)
    (A : B→Z→ₗ[𝔽]Walsh.Dual E) (c : B→Z→𝔽) (hc : ∀ i,HasDegreeLE 2 (c i))
    (he : ∀ i e z,F i (e,z)=spike (p i) e+(l i+A i z) e+c i z)
    (hp : p 0=p I+p J+p K) (hd : HasDegreeLE 3 (F 0)) (h0 : F 0 0=0)
    (ha : HasDegreeLE 1 (fun x => F 0 x+F I x+F J x+F K x)) :
    -35/16≤correlation (F 0) (F 0) (F 0)+6*correlation (F I) (F J) (F K) := by
  let m := fun i z => l i+A i z
  let R := fun i z => table (p i) (m i z) (c i z)
  let L := fun (w : Z×Z) => correlation (R I w.1) (R J w.2) (R K (w.1+w.2))
  let M := fun (w : Z×Z) => m I w.1=m J w.2 ∧ m J w.2=m K (w.1+w.2)
  have hR (i : B) (z : Z) : (fun e => F i (e,z))=R i z := funext fun e => he i e z
  have mix : correlation (F I) (F J) (F K)=𝔼 w,L w := by
    rw [correlation_by_pairs]
    simp only [hR,L]
  have global := CubicDescent.signed_lower hd h0
  have finish (b : |𝔼 w,L w|≤5/16) :
      -35/16≤correlation (F 0) (F 0) (F 0)+6*correlation (F I) (F J) (F K) := by
    rw [mix]; linarith [(abs_le.mp b).1]
  by_cases hcenter : p I+p J+p K=0
  · apply finish
    apply (Finset.abs_expect_le _ _).trans
    exact (Finset.expect_le_expect (s := Finset.univ) (fun w _ =>
      center_zero (p I) (p J) (p K) (m I w.1) (m J w.2) (m K (w.1+w.2))
        (c I w.1) (c J w.2) (c K (w.1+w.2)) hcenter)).trans_eq (Fintype.expect_const _)
  by_cases hn : ∃ w,¬M w
  · apply finish
    have hm := matching_half l A m (fun _ _ => rfl) hn
    change (𝔼 w,TwoPoint.bit (M w))≤1/2 at hm
    have local_bound (w : Z×Z) : |L w| ≤ 3/16+1/4*TwoPoint.bit (M w) := by
      by_cases hmatch : M w
      · have t := three_odd_tables (odd_table (p I) (m I w.1) (c I w.1))
          (odd_table (p J) (m J w.2) (c J w.2)) (odd_table (p K) (m K (w.1+w.2)) (c K (w.1+w.2)))
        change |L w|≤7/16 at t
        rw [TwoPoint.bit,ite_eq_left hmatch]; linarith
      · rw [TwoPoint.bit,ite_eq_right hmatch,mul_zero,add_zero]
        apply center_ne _ _ _ _ _ _ _ _ _ hcenter
        change ¬(_ ∧ _) at hmatch
        tauto
    apply (Finset.abs_expect_le _ _).trans
    have hmean := Finset.expect_le_expect (s := Finset.univ) (fun w _ => local_bound w)
    rw [Finset.expect_add_distrib,Fintype.expect_const,← Finset.mul_expect] at hmean
    linarith
  · have hall (x y : Z) : m I x=m J y ∧ m J y=m K (x+y) := not_not.mp (fun h => hn ⟨(x,y),h⟩)
    have hi (z : Z) : m I z=m I 0 := (hall z 0).1.trans (hall 0 0).1.symm
    have hj (z : Z) : m J z=m J 0 := (hall 0 z).1.symm.trans (hall 0 0).1
    have hk (z : Z) : m K z=m K 0 := by
      simpa using (hall 0 z).2.symm.trans ((hj z).trans (hall 0 0).2)
    let s := fun (i : B) => table (p i) (l i) 0
    apply CubicSeparated.bound F s c
    · intro i ine e z
      have hm' : m i z=m i 0 := by
        rcases (show ∀ i : B,i=0 ∨ i=I ∨ i=J ∨ i=K by decide) i with rfl|rfl|rfl|rfl
        · exact (ine rfl).elim
        · exact hi z
        · exact hj z
        · exact hk z
      have const : l i+A i z=l i := by simpa [m] using hm'
      simp only [he,const,s,table,add_zero]
    · exact fun i _ => hc i
    · exact three_odd_tables (odd_table _ _ _) (odd_table _ _ _) (odd_table _ _ _)
    · exact hd
    · exact h0
    · exact ha
    · have hn0 : p 0≠0 := hp ▸ hcenter
      have hc0 : c 0 0=0 := by
        have h := he 0 0 0
        change F 0 (0,0)=0 at h0
        have neq : (0:E)≠p 0 := Ne.symm hn0
        simpa only [h0,spike,ite_eq_right neq,map_zero,add_zero,zero_add] using h.symm
      have ht (e : E) : F 0 (e,0)=spike (p 0) e+l 0 e := by simp only [he,map_zero,add_zero,hc0]
      change correlation (fun e => F 0 (e,0)) _ _=_
      simp only [ht,CubicDescent.correlation_add_linear,spike_self hn0]

set_option maxHeartbeats 450000 in
theorem simple_core {f : B×Z → 𝔽} (hf : HasDegreeLE 3 f) (h0 : f 0=0)
    (hs : IsSimple (bitForm (row_degree hf 0))) {a : Z} {b : 𝔽}
    (hz : ∀ x,f (0,x+a)=f (0,x)+b) (hn : ∀ i : B,i≠0 → ∀ x,f (i,x+a)=f (i,x)+b+1) :
    -35/256≤correlation f f f := by
  obtain ⟨π,hπ,hK⟩ := quotient_with_kernel (radical (bitForm (row_degree hf 0))) hs.2
  obtain ⟨s,hsec⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  have sec (e : E) : π (s e)=e := LinearMap.congr_fun hsec e
  let u := CubicDescent.coordinates π s sec
  let F := fun (i : B) (x : E×π.ker) => f (i,u.symm x)
  obtain ⟨p,l,A,c,hc,he,hp⟩ := all_rows hf π s sec hK.le hs.1
  have hd : HasDegreeLE 3 (F 0) := SmallSupport.degree_comp (row_degree hf 0) u.symm.toLinearMap.toAddMonoidHom
  have ha : HasDegreeLE 1 (fun x => F 0 x+F I x+F J x+F K x) :=
    SmallSupport.degree_comp (sum_degree hf) u.symm.toLinearMap.toAddMonoidHom
  have hFz : F 0 0=0 := by change f (0,u.symm 0)=0; rw [map_zero]; exact h0
  have hh := represented F p l A c hc he hp hd hFz ha
  have corr (i j k : B) : correlation (F i) (F j) (F k)=correlation
      (fun x => f (i,x)) (fun x => f (j,x)) (fun x => f (k,x)) :=
    CubicDescent.correlation_equiv u.symm (fun x => f (i,x)) (fun x => f (j,x)) (fun x => f (k,x))
  rw [corr 0 0 0,corr I J K] at hh
  rw [corr_split f]
  rw [four_row_formula (fun i x => f (i,x)) hz hn]
  linarith

end AffineEvenCounts.CubicSimpleCore
