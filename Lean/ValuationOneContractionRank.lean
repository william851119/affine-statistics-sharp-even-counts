module

public import ValuationOne
public import ValuationOneRankDomination

/-! The actual fraction of nonalternating normalized derivatives is
one minus the mass of the first-slot radical of the doubled top form. -/

@[expose] public section
namespace AffineEvenCounts.ValuationOne

local notation "𝔽" => ZMod 2
local notation "𝕋" => AddCircle (1 : ℝ)
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

theorem doubled_derivative_iff {m : ℕ} {P : V → 𝕋} (hd : HasDegreeLE (m+2) (fun x => P x+P x)) (a : V) :
    (¬ HasDegreeLE m (fun x => Complementarity.normalizedDerivative P a x +
      Complementarity.normalizedDerivative P a x)) ↔ (TopForm.multilinear hd).curryLeft a ≠ 0 := by
  let D := fun x => P x+P x
  let Q := Complementarity.normalizedDerivative P a
  have hD : HasDegreeLE (m+2) D := hd
  have hm : (TopForm.multilinear hD).curryLeft a =
      TopForm.multilinear ((hD a).sub_const (D a)) := by
    ext v
    exact TopForm.multilinear_cons_normalized hD a v
  have hq : (fun x => Q x+Q x) = (fun x => diff a D x-D a) := by
    funext x; simp only [Q,D,Complementarity.normalizedDerivative,diff]; abel
  change (¬ HasDegreeLE m (fun x => Q x+Q x)) ↔ (TopForm.multilinear hD).curryLeft a ≠ 0
  rw [hq,hm]
  exact not_congr (TopForm.multilinear_eq_zero_iff ((hD a).sub_const (D a))).symm

theorem nonalternating_derivative_iff {m : ℕ} {P : V → 𝕋} (hp : HasDegreeLE (m+3) P) (a : V) :
    Nonalternating (m+2) (Complementarity.normalizedDerivative P a) ↔
      (TopForm.multilinear (hp.double TopForm.binary_add_self)).curryLeft a ≠ 0 :=
  doubled_derivative_iff (hp.double TopForm.binary_add_self) a

open scoped Classical in
theorem outside_subspace_fraction [Fintype V] (K : Submodule 𝔽 V) :
    uniformFraction (fun a => a∉K) = 1 - dyadic (AlternatingForms.codim K) := by
  classical
  have h : (fun v : V => v∉K) = (fun v => K.mkQ v ≠ 0) := by
    funext v; exact propext (not_congr (Submodule.Quotient.mk_eq_zero K).symm)
  rw [h,RankDomination.uniform_image K.mkQ K.mkQ_surjective (fun x => x≠0)]
  let W := V ⧸ K
  have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W)) (fun w => w=0)
  have hz : (Finset.univ.filter (fun w : W => w=0)).card = 1 := by
    rw [show Finset.univ.filter (fun w : W => w=0) = {0} by ext x; simp]; simp
  rw [hz,Finset.card_univ] at hs
  let S := Finset.univ.filter (fun w : W => w≠0)
  have hsq : 1 + (S.card : ℚ) = Fintype.card W := by exact_mod_cast hs
  have hn : (0:ℚ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  have hc : (Fintype.card W : ℚ) = 2^(AlternatingForms.codim K) := by
    simp [W,Module.card_eq_pow_finrank (K := 𝔽) (V := V ⧸ K),ZMod.card,AlternatingForms.codim]
  unfold uniformFraction
  rw [Finset.filter_congr_decidable Finset.univ (fun w : V ⧸ K => w≠0) _]
  change (S.card : ℚ)/ Fintype.card W = _
  rw [dyadic,one_div_pow,← hc]
  field_simp
  linarith

theorem nonalternating_derivative_density [Fintype V] {m : ℕ} {P : V → 𝕋}
    (hp : HasDegreeLE (m+3) P) :
    uniformFraction (fun a => Nonalternating (m+2) (Complementarity.normalizedDerivative P a)) =
      1 - dyadic (AlternatingForms.codim (TopForm.multilinear (hp.double TopForm.binary_add_self)).curryLeft.ker) := by
  simp only [nonalternating_derivative_iff hp]
  exact outside_subspace_fraction (TopForm.multilinear (hp.double TopForm.binary_add_self)).curryLeft.ker

/-- The subcritical density in the inductive step forces contraction rank at most two. -/
theorem contraction_rank_le_two [Fintype V] {m : ℕ} {P : V → 𝕋} (hp : HasDegreeLE (m+3) P)
    (h : uniformFraction (fun a => Nonalternating (m+2) (Complementarity.normalizedDerivative P a)) < 7/8) :
    AlternatingForms.codim (TopForm.multilinear (hp.double TopForm.binary_add_self)).curryLeft.ker ≤ 2 := by
  rw [nonalternating_derivative_density hp] at h
  by_contra! hn
  have hs := dyadic_antitone hn
  norm_num [dyadic] at hs
  unfold dyadic at h
  linarith

/-- The subcritical density in the cubic base forces contraction rank at most one. -/
theorem cubic_contraction_rank_le_one [Fintype V] {P : V → 𝕋} (hp : HasDegreeLE 3 P)
    (h : uniformFraction (fun a => Nonalternating 2 (Complementarity.normalizedDerivative P a)) < 3/4) :
    AlternatingForms.codim (TopForm.multilinear (hp.double TopForm.binary_add_self)).curryLeft.ker ≤ 1 := by
  rw [nonalternating_derivative_density (m := 0) hp] at h
  by_contra! hn
  have hs := dyadic_antitone hn
  norm_num [dyadic] at hs
  unfold dyadic at h
  linarith

theorem positive_contraction_rank [FiniteDimensional 𝔽 V] {m : ℕ} {P : V → 𝕋}
    (hp : HasDegreeLE (m+3) P) (hn : Nonalternating (m+3) P) :
    0 < AlternatingForms.codim (TopForm.multilinear (hp.double TopForm.binary_add_self)).curryLeft.ker := by
  let F := TopForm.multilinear (hp.double TopForm.binary_add_self)
  let K := F.curryLeft.ker
  change 0 < AlternatingForms.codim K
  by_contra! hz
  have hd := AlternatingForms.codim_add_finrank K
  have htop : K = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  have hzero : F=0 := by
    ext v
    have hker : v 0 ∈ K := by rw [htop]; trivial
    change F.curryLeft (v 0) = 0 at hker
    have hh := MultilinearMap.congr_fun hker (Fin.tail v)
    simpa [MultilinearMap.curryLeft_apply] using hh
  exact hn ((TopForm.multilinear_eq_zero_iff _).mp hzero)

end AffineEvenCounts.ValuationOne
