module

public import CubicEight

/-! Common-cubic correlations. Translation-averaging over one odd cubic
slice transfers the eight-point estimate to arbitrary ambient dimension. -/

@[expose] public section
namespace AffineEvenCounts.CommonCubic
open scoped BigOperators Classical
open CubicEight
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

omit [Module 𝔽 V] in
theorem correlation_pair (f g h : V → 𝔽) :
    correlation f g h = 𝔼 v : V×V, Walsh.sign (f v.1 + g v.2 + h (v.1+v.2)) := by
  rw [← Finset.univ_product_univ,Finset.expect_product]
  rfl

theorem correlation_slices {U : Type*} [AddCommGroup U] [Module 𝔽 U] [Fintype U]
    (M : U →ₗ[𝔽] V) (f g h : V → 𝔽) :
    correlation f g h = 𝔼 v : V×V, correlation (fun e => f (v.1+M e))
      (fun e => g (v.2+M e)) (fun e => h ((v.1+v.2)+M e)) := by
  simp_rw [correlation_pair]
  rw [Finset.expect_comm]
  symm
  apply Eq.trans _ (Fintype.expect_const (ι := U×U) _)
  apply Finset.expect_congr rfl
  intro b _
  apply Fintype.expect_equiv (Equiv.addRight (M b.1, M b.2))
  intro x
  change Walsh.sign (f (x.1+M b.1)+g (x.2+M b.2)+h ((x.1+x.2)+M (b.1+b.2))) =
    Walsh.sign (f (x.1+M b.1)+g (x.2+M b.2)+h ((x.1+M b.1)+(x.2+M b.2)))
  rw [map_add]
  congr 3
  abel

/-- With a nonzero common cubic top, arbitrary quadratic lower terms are
allowed in each of the three input functions. -/
theorem nonzero_top {f g h : V → 𝔽} (hf : HasDegreeLE 3 f) (hn : ¬HasDegreeLE 2 f)
    (hg : HasDegreeLE 2 (fun x => g x-f x)) (hh : HasDegreeLE 2 (fun x => h x-f x)) :
    |correlation f g h| ≤ 7/16 := by
  obtain ⟨u,hu⟩ := SmallSupport.exists_odd_slices hf hn
  let M := SmallSupport.vertexMap u
  have spread {k : V → 𝔽} (hk : HasDegreeLE 2 (fun x => k x-f x)) (z : V) :
      oddTable (fun e => k (z+M e)) := by
    have he := hasDegreeLE_iff_cubeDiff.mp hk (List.ofFn u) (by simp) z
    rw [SmallSupport.cube_sum] at he
    simp only [Finset.sum_sub_distrib,sub_eq_zero] at he
    exact he.trans (hu z)
  let localCorr := fun v : V×V => correlation (fun e => f (v.1+M e))
    (fun e => g (v.2+M e)) (fun e => h ((v.1+v.2)+M e))
  have bounds (v : V×V) : -(7/16) ≤ localCorr v ∧ localCorr v ≤ 7/16 :=
    abs_le.mp (three_odd_tables (hu v.1) (spread hg _) (spread hh _))
  rw [correlation_slices M,abs_le]
  change -(7/16) ≤ 𝔼 v, localCorr v ∧ (𝔼 v, localCorr v) ≤ 7/16
  constructor
  · simpa only [Fintype.expect_const] using
      Finset.expect_le_expect (s := Finset.univ) (fun v _ => (bounds v).1)
  · simpa only [Fintype.expect_const] using
      Finset.expect_le_expect (s := Finset.univ) (fun v _ => (bounds v).2)

omit [Module 𝔽 V] in
private theorem quadratic_bias {Q : V → 𝔽} (hq : HasDegreeLE 2 Q)
    (hn : ¬∃ b, ∀x, Q x=b) : |bias Q|≤1/2 := by
  have hn₀ : ∃ x, Q x≠0 := by by_contra! h; exact hn ⟨0,h⟩
  have hn₁ : ∃ x, 1+Q x≠0 := by
    by_contra! hall
    exact hn ⟨1,fun x => by
      rcases (show ∀ a : 𝔽, a=0 ∨ a=1 by decide) (Q x) with h|h
      · have := hall x; simp [h] at this
      · exact h⟩
  have hl := ClassicalCubic.min_density hq hn₀
  have hu := ClassicalCubic.min_density ((HasDegreeLE.const (1:𝔽) 2).add hq) hn₁
  have hc : bias (fun x => 1+Q x) = -bias Q := by
    simp only [bias,Walsh.sign_add,show Walsh.sign (1:𝔽) = -1 by decide,neg_one_mul,
      Finset.expect_neg_distrib]
  have hB := bias_density Q
  have hC := bias_density (fun x => 1+Q x)
  rw [hc] at hC
  rw [abs_le]
  constructor <;> linarith

/-- The mixed cubic correlation dichotomy; the second branch explicitly
identifies the constant exponent, allowing arbitrary constants at the origin. -/
theorem dichotomy {f g h : V → 𝔽} (hf : HasDegreeLE 3 f)
    (hg : HasDegreeLE 2 (fun x => g x-f x)) (hh : HasDegreeLE 2 (fun x => h x-f x)) :
    |correlation f g h| ≤ 1/2 ∨ ∃ b : 𝔽, ∀ x y, f x+g y+h (x+y)=b := by
  by_cases hq : HasDegreeLE 2 f
  · have degree {k : V → 𝔽} (hk : HasDegreeLE 2 (fun x => k x-f x)) : HasDegreeLE 2 k := by
      simpa using hk.add hq
    let R := fun z : V×V => f z.1+g z.2+h (z.1+z.2)
    have hR : HasDegreeLE 2 R := ((SmallSupport.degree_comp hq (AddMonoidHom.fst V V)).add
      (SmallSupport.degree_comp (degree hg) (AddMonoidHom.snd V V))).add
      (SmallSupport.degree_comp (degree hh) (AddMonoidHom.fst V V + AddMonoidHom.snd V V))
    by_cases hc : ∃ b, ∀ z, R z=b
    · obtain ⟨b,hb⟩ := hc
      exact Or.inr ⟨b,fun x y => hb (x,y)⟩
    · exact Or.inl ((correlation_pair f g h) ▸ quadratic_bias hR hc)
  · exact Or.inl ((nonzero_top hf hq hg hh).trans (by norm_num))

end AffineEvenCounts.CommonCubic
