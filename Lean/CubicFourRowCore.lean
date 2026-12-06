module

public import QuadraticCorrelation
import Mathlib.Tactic.LinearCombination

/-! The quadratic and nonsimple cubic core cases of the four-row
decomposition for a negative rank-two derivative. -/

@[expose] public section
namespace AffineEvenCounts.CubicFourRowCore
open scoped BigOperators Classical
open CubicRows CubicEight BasicCubic AlternatingForms ClassicalPhases QuadraticCorrelation
local notation "𝔽" => ZMod 2
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]

def rowSum (f : B×W → 𝔽) (x : W) : 𝔽 := f (0,x)+f (I,x)+f (J,x)+f (K,x)

omit [Module 𝔽 W] [Fintype W] in
theorem sum_degree {f : B×W → 𝔽} (hf : HasDegreeLE 3 f) : HasDegreeLE 1 (rowSum f) := by
  have he := ((hf (I,0)) (J,0)).compHom (AddMonoidHom.inr B W)
  convert he using 1
  funext x
  simp only [diff,AddMonoidHom.inr_apply,Prod.mk_add_mk,zero_add,add_zero,
    show J+I=K by decide,SmallSupport.sub_bitSpace,rowSum]
  abel

private theorem tables (i : B) : i=0 ∨ i=I ∨ i=J ∨ i=K :=
  (show ∀ i : B,i=0 ∨ i=I ∨ i=J ∨ i=K by decide) i

omit [Module 𝔽 W] [Fintype W] in
theorem row_degree {f : B×W → 𝔽} (hf : HasDegreeLE 3 f) (i : B) :
    HasDegreeLE 3 (fun x => f (i,x)) := by simpa using (hf.translate (i,0)).compHom (AddMonoidHom.inr B W)

omit [Module 𝔽 W] [Fintype W] in
theorem row_delta {f : B×W → 𝔽} (hf : HasDegreeLE 3 f) (i j : B) :
    HasDegreeLE 2 (fun x => f (i,x)-f (j,x)) := by
  simpa [diff] using ((hf (i-j,0)).translate (j,0)).compHom (AddMonoidHom.inr B W)

omit [Fintype W] in
theorem radical_constant {q : W → 𝔽} (hq : HasDegreeLE 2 q) {z : W}
    (hz : z∈radical (bitForm hq)) (x : W) : diff z q x=q z-q 0 := by
  have e := polar_eval hq z x
  have h : pair (bitForm hq) z x=0 := DFunLike.congr_fun (mem_radical.mp hz) (fun _ => x)
  rw [h,add_comm z x] at e
  unfold diff
  linear_combination -e

theorem row_top_support {f : B×W → 𝔽} (hf : HasDegreeLE 3 f)
    (Y : Submodule 𝔽 W) (h : ∀ z∈Y,∀ i : B,i≠0 → ∀ x,diff z (fun x => f (i,x)) x=
      f (i,z)-f (i,0)) :
    codim (radical (bitForm hf)) ≤ codim Y+3 := by
  let H := rowSum f
  have hd := sum_degree hf
  let l := SmallSupport.linearPart H hd
  let map : B×W →ₗ[𝔽] B×((W⧸Y)×𝔽) :=
    (LinearMap.fst 𝔽 B W).prod ((Y.mkQ.comp (LinearMap.snd 𝔽 B W)).prod (l.comp (LinearMap.snd 𝔽 B W)))
  have hker : map.ker ≤ radical (bitForm hf) := by
    rintro ⟨i,z⟩ hh
    change (i,Y.mkQ z,l z)=0 at hh
    obtain ⟨rfl,hy,hl⟩ := Prod.mk_eq_zero.mp hh |>.imp_right Prod.mk_eq_zero.mp
    have hz : z∈Y := (Submodule.Quotient.mk_eq_zero Y).mp hy
    let v := fun i : B => f (i,z)-f (i,0)
    have sumH (x : W) : diff z H x=0 := by
      change H (x+z)-H x=0
      have hlin (y : W) : H y=l y+H 0 := (sub_add_cancel _ _).symm
      rw [hlin (x+z),hlin x,map_add,hl,add_zero,sub_self]
    have four (x : W) : (diff z (fun w => f (0,w)) x)+v I+v J+v K=0 := by
      have he := sumH x
      change (f (0,x+z)+f (I,x+z)+f (J,x+z)+f (K,x+z))-
        (f (0,x)+f (I,x)+f (J,x)+f (K,x))=0 at he
      dsimp only [v]
      rw [← h z hz I (by decide) x,← h z hz J (by decide) x,← h z hz K (by decide) x]
      unfold diff; linear_combination he
    have he (j : B) (x : W) : diff (0,z) f (j,x)=v j := by
      by_cases hj : j=0
      · subst j
        change diff z (fun w => f (0,w)) x=_
        have he₀ := four 0
        simp only [diff,zero_add] at he₀
        change f (0,x+z)-f (0,x)=f (0,z)-f (0,0)
        have hex := four x
        unfold diff at hex
        linear_combination hex-he₀
      · exact (by simpa [diff] using h z hz j hj x)
    have vv : v 0+v I+v J+v K=0 := by simpa [v,diff] using four 0
    have hv : HasDegreeLE 1 v := by
      have e (i : B) : v i=v 0+i.1*(v I-v 0)+i.2*(v J-v 0) := by
        rcases tables i with rfl|rfl|rfl|rfl
        · simp
        · change v I=v 0+1*(v I-v 0)+0*(v J-v 0); simp
        · change v J=v 0+0*(v I-v 0)+1*(v J-v 0); simp
        · exact (show ∀ a b c d : 𝔽,a+b+c+d=0 → d=a+1*(b-a)+1*(c-a) by decide) _ _ _ _ vv
      have hpoly : HasDegreeLE 1 (fun i : B => v 0+i.1*(v I-v 0)+i.2*(v J-v 0)) := by
        intro a x
        simp only [diff,Prod.fst_add,Prod.snd_add,add_mul]
        abel
      exact (funext e) ▸ hpoly
    apply mem_radical.mpr
    rw [bitForm_curry hf,bitForm_zero_iff]
    have e : diff (0,z) f = fun y => v y.1 := by funext y; exact he y.1 y.2
    rw [e]
    exact hv.compHom (AddMonoidHom.fst B W)
  apply (codim_antitone hker).trans
  have hd₁ := map.finrank_range_add_finrank_ker
  have hd₂ := codim_add_finrank map.ker
  have hbound := Submodule.finrank_le (LinearMap.range map)
  simp only [Module.finrank_prod,Module.finrank_self] at hbound
  unfold codim at *
  omega

private theorem dominant {f g h : W → 𝔽} (hf : HasDegreeLE 2 f) (hg : HasDegreeLE 2 g)
    (hh : HasDegreeLE 2 h) (hl : 1/4 < |correlation f g h|) (hn : ¬HasDegreeLE 1 f) :
    codim (radical (bitForm hf))≤2 ∧ HasDegreeLE 1 g ∧ HasDegreeLE 1 h := by
  refine ⟨?_,not_not.mp (fun hng => hl.not_ge (two_nonaffine hf hg hn hng _)),?_⟩
  · have h4 : ¬4≤codim (radical (bitForm hf)) := fun h₄ => hl.not_ge (rank_four_row hf hh h₄)
    have h3 := BinaryExterior.no_one_extra_dimension (F := bitForm hf)
    omega
  · by_contra nh
    rw [corr_cycle,corr_cycle] at hl
    exact hl.not_ge (two_nonaffine hh hf nh hn _)

private theorem quadratic_subspace {f g h : W → 𝔽} (hf : HasDegreeLE 2 f) (hg : HasDegreeLE 2 g)
    (hh : HasDegreeLE 2 h) (hl : 1/4 < |correlation f g h|) :
    ∃ Y : Submodule 𝔽 W,codim Y≤2 ∧ Y≤radical (bitForm hf) ∧
      Y≤radical (bitForm hg) ∧ Y≤radical (bitForm hh) := by
  have top {p : W → 𝔽} (hp : HasDegreeLE 2 p) (ha : HasDegreeLE 1 p) :
      radical (bitForm hp)=⊤ := by rw [(bitForm_zero_iff hp).mpr ha]; simp [radical]
  by_cases hn : HasDegreeLE 1 f
  · by_cases hn' : HasDegreeLE 1 g
    · rw [top hf hn,top hg hn']
      refine ⟨radical (bitForm hh),?_,le_top,le_top,le_rfl⟩
      by_cases hn'' : HasDegreeLE 1 h
      · rw [(bitForm_zero_iff hh).mpr hn'',BinaryExterior.codim_radical_zero]; decide
      · rw [corr_cycle,corr_cycle] at hl
        exact (dominant hh hf hg hl hn'').1
    · rw [corr_cycle] at hl
      obtain ⟨hr,ha,hb⟩ := dominant hg hh hf hl hn'
      rw [top hh ha,top hf hb]
      exact ⟨_,hr,le_top,le_rfl,le_top⟩
  · obtain ⟨hr,ha,hb⟩ := dominant hf hg hh hl hn
    rw [top hg ha,top hh hb]
    exact ⟨_,hr,le_rfl,le_top,le_top⟩

theorem quadratic_core {f : B×W → 𝔽} (hf : HasDegreeLE 3 f) (h0 : f 0=0)
    (hcore : HasDegreeLE 2 (fun x => f (0,x)))
    (hne : 6≤codim (radical (bitForm hf))) {a : W} {b : 𝔽}
    (hz : ∀ x, f (0,x+a)=f (0,x)+b) (hn : ∀ i : B, i≠0 → ∀ x,f (i,x+a)=f (i,x)+b+1) :
    -3/32≤correlation f f f := by
  let R := fun (i : B) (x : W) => f (i,x)
  have hd (i : B) : HasDegreeLE 2 (R i) := by simpa [R] using (row_delta hf i 0).add hcore
  have hmix : |correlation (R I) (R J) (R K)|≤1/4 := by
    by_contra! bad
    obtain ⟨Y,hY,hI,hJ,hK⟩ := quadratic_subspace (hd I) (hd J) (hd K) bad
    have hr := row_top_support hf Y (by
      intro z hz i hi x
      rcases tables i with rfl|rfl|rfl|rfl
      · exact (hi rfl).elim
      · exact radical_constant (hd I) (hI hz) x
      · exact radical_constant (hd J) (hJ hz) x
      · exact radical_constant (hd K) (hK hz) x)
    omega
  have ht : 0≤correlation (R 0) (R 0) (R 0) := by
    rw [corr_parity,← hitFraction_two (show R 0 0=0 from h0)]
    change 0≤cubeBias 2 (R 0)
    rw [quadratic_cubeBias (hd 0)]; exact (ValuationOne.dyadic_pos _).le
  rw [corr_split]
  change _ ≤ 𝔼 i, 𝔼 j, correlation (R i) (R j) (R (i+j))
  rw [four_row_formula R hz hn]
  linarith [(abs_le.mp hmix).1]

theorem nonsimple_core {f : B×W → 𝔽} (hf : HasDegreeLE 3 f) (h0 : f 0=0)
    (h₁ : bitForm (row_degree hf 0)≠0) (h₂ : ¬IsSimple (bitForm (row_degree hf 0)))
    {a : W} {b : 𝔽} (hz : ∀ x, f (0,x+a)=f (0,x)+b)
    (hn : ∀ i : B,i≠0 → ∀ x,f (i,x+a)=f (i,x)+b+1) :
    -67/512≤correlation f f f := by
  let R := fun (i : B) (x : W) => f (i,x)
  have hd (i : B) : HasDegreeLE 3 (R i) := row_degree hf i
  have ht (i j : B) : bitForm (hd i)=bitForm (hd j) := (bitForm_eq_iff ..).mpr (row_delta hf i j)
  have hm := CommonCubic.nonsimple_top (hd I) (hd J) (hd K) (ht J I) (ht K I)
    (fun z => h₁ ((ht 0 I).trans z)) (fun z => h₂ ((ht I 0) ▸ z))
  have hs := CubicDescent.signed_lower (hd 0) (show R 0 0=0 from h0)
  rw [corr_split]
  change _ ≤ 𝔼 i, 𝔼 j, correlation (R i) (R j) (R (i+j))
  rw [four_row_formula R hz hn]
  linarith [(abs_le.mp hm).1]

end AffineEvenCounts.CubicFourRowCore
