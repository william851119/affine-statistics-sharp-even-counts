module

public import WalshSpectrum
public import TwoPoint
public import SmallSupports
public import ClassicalExceptions
public import TopForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two-point bound for nonexceptional classical polynomials. -/

@[expose] public section
open scoped BigOperators Classical
namespace AffineEvenCounts.ClassicalTwoPoint
open TwoPoint ClassicalPhases
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

private theorem casesBit (a : 𝔽) : a=0 ∨ a=1 := (show ∀ z : 𝔽, z=0 ∨ z=1 by decide) a
private theorem add11 : (1:𝔽)+1=0 := by decide

noncomputable def parityFraction (f : V → 𝔽) : ℚ :=
  uniformFraction (fun v : V × V => f v.1 + f v.2 + f (v.1+v.2) = 1)

noncomputable def density (q : V → 𝔽) : ℚ := uniformFraction fun x => q x ≠ 0

noncomputable def triples (q : V → 𝔽) : ℚ :=
  uniformFraction fun v : V × V => q v.1≠0 ∧ q v.2≠0 ∧ q (v.1+v.2)≠0

def twist (f : V → 𝔽) (u : Walsh.Dual V) (x : V) : 𝔽 := 1 + (f x + u x)

private theorem sign_eq (a : 𝔽) : Walsh.sign a = 1-2*bit (a=1) := by
  rcases casesBit a with rfl | rfl <;> norm_num [Walsh.sign, bit]

private theorem twist_sign (a b : 𝔽) :
    Walsh.sign a * Walsh.sign b = 2 * bit (1+(a+b) ≠ 0) - 1 := by
  rcases casesBit a with rfl | rfl <;> rcases casesBit b with rfl | rfl <;>
    simp [Walsh.sign, bit, add11] <;> norm_num

theorem exists_sparse_twist (f : V → 𝔽) :
    ∃ u : Walsh.Dual V, density (twist f u) ≤ 1 - parityFraction f := by
  classical
  let g := fun x => Walsh.sign (f x)
  obtain ⟨u, hu⟩ := Walsh.exists_coeff_le_correlation g (fun x => Walsh.sign_sq (f x))
  refine ⟨u, ?_⟩
  have hcoef : Walsh.coeff g u = 2 * density (twist f u) - 1 := by
    unfold Walsh.coeff
    change (𝔼 x, Walsh.sign (f x) * Walsh.sign (u x)) = _
    simp_rw [twist_sign, Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const]
    rw [density, fraction_eq_expect]; rfl
  have hmean : (𝔼 x, 𝔼 y, g x * g y * g (x+y)) = 1 - 2 * parityFraction f := by
    rw [← pairMean_iter (fun x y z => g x * g y * g z)]
    have he (x y z : V) : g x * g y * g z = 1-2*bit (f x+f y+f z=1) := by
      change Walsh.sign _ * Walsh.sign _ * Walsh.sign _ = _
      rw [← Walsh.sign_add, ← Walsh.sign_add, sign_eq]
    simp_rw [he, pairMean_sub, pairMean_const, pairMean_scale]
    rw [parityFraction, fraction_eq_expect]; rfl
  linarith

omit [Fintype V] in
private theorem twist_parity (f : V → 𝔽) (u : Walsh.Dual V) (x y : V) :
    f x + f y + f (x+y) = 1 ↔ twist f u x + twist f u y + twist f u (x+y) = 0 := by
  have h (a : 𝔽) : a+a=0 := TopForm.binary_add_self a
  have he : twist f u x + twist f u y + twist f u (x+y) = 1 + (f x+f y+f (x+y)) := by
    unfold twist
    rw [map_add, show 1+(f x+u x)+(1+(f y+u y))+(1+(f (x+y)+(u x+u y))) =
      1+(f x+f y+f (x+y)) + ((1+1) + (u x+u x) + (u y+u y)) by abel,
      h 1, h (u x), h (u y), add_zero, add_zero, add_zero]
  rw [he]
  rcases casesBit (f x+f y+f (x+y)) with e | e <;> simp [e, add11]

private theorem parity_poly (a b c : 𝔽) :
    bit (a+b+c=0) =
      1-(bit (a≠0) + bit (b≠0) + bit (c≠0)) +
        2*(bit (a≠0)*bit (b≠0) + bit (b≠0)*bit (c≠0) + bit (c≠0)*bit (a≠0)) -
        4*bit (a≠0 ∧ b≠0 ∧ c≠0) := by
  rcases casesBit a with rfl | rfl <;> rcases casesBit b with rfl | rfl <;>
    rcases casesBit c with rfl | rfl <;> simp [add11, bit] <;> norm_num

/-- Exact two-point probability in terms of the density of a twist and its additive triples. -/
theorem parity_eq_density_triples (f : V → 𝔽) (u : Walsh.Dual V) :
    parityFraction f = 1-3*density (twist f u)+6*(density (twist f u))^2-4*triples (twist f u) := by
  classical
  let q := twist f u
  let D := fun x => bit (q x ≠ 0)
  let rho := 𝔼 x, D x
  have hx : pairMean (fun x _ _ : V => D x) = rho := pairMean_first D
  have hy := (pairMean_rotate TopForm.binary_add_self (fun x _ _ => D x)).trans hx
  have hz := (pairMean_rotate TopForm.binary_add_self (fun _ y _ => D y)).trans hy
  have hxy : pairMean (fun x y _ : V => D x * D y) = rho*rho := pairMean_product D D
  have hyz := (pairMean_rotate TopForm.binary_add_self (fun x y _ => D x*D y)).trans hxy
  have hzx := (pairMean_rotate TopForm.binary_add_self (fun _ y z => D y*D z)).trans hyz
  have he : parityFraction f = pairMean (fun x y z => bit (q x+q y+q z=0)) := by
    rw [parityFraction, fraction_eq_expect]
    apply Finset.expect_congr rfl
    intro v _
    exact congrArg bit (propext (twist_parity f u v.1 v.2))
  rw [he]
  simp_rw [parity_poly]
  change pairMean (fun x y z => 1-(D x+D y+D z) +
      2*(D x*D y+D y*D z+D z*D x) - 4*bit (q x≠0 ∧ q y≠0 ∧ q z≠0)) = _
  simp only [pairMean_add, pairMean_sub, pairMean_scale, pairMean_const, hx, hy, hz, hxy, hyz, hzx]
  have hd : density q = rho := fraction_eq_expect _
  have ht : triples q = pairMean (fun x y z => bit (q x≠0 ∧ q y≠0 ∧ q z≠0)) := fraction_eq_expect _
  change _ = 1-3*density q+6*(density q)^2-4*triples q
  rw [hd, ht]; ring

omit [Fintype V] in
private theorem linear_degree (u : Walsh.Dual V) : HasDegreeLE 1 (fun x => u x) := by
  intro a x
  simp [diff]

omit [Fintype V] in
theorem twist_degree {r : ℕ} (hr : 1 ≤ r) {f : V → 𝔽} (hf : HasDegreeLE r f)
    (u : Walsh.Dual V) : HasDegreeLE r (twist f u) :=
  (HasDegreeLE.const 1 r).add (hf.add ((linear_degree u).mono hr))

theorem exceptional_of_fiber {r : ℕ} {f : V → 𝔽} (h0 : f 0=0) (u : Walsh.Dual V)
    (hfiber : SmallSupport.AffineFiber r (supportPoints (twist f u))) :
    Exceptional r 2 f := by
  classical
  obtain ⟨L,b,hs,hb⟩ := hfiber
  have hb0 := (hb 0).mp (by rw [mem_supportPoints]; simp [twist, h0])
  have hb' : b=0 := by simpa using hb0.symm
  subst b
  refine ⟨L,hs,?_⟩
  have he : (fun x => f x - kernelIndicator L x) = fun x => 1 + u x := by
    funext x
    have hx := hb x
    rw [mem_supportPoints] at hx
    simp only [twist] at hx
    unfold kernelIndicator
    rcases casesBit (f x) with h | h <;> rcases casesBit (u x) with k | k <;>
      simp [h, k, add11] at hx ⊢ <;> simp [hx]
  rw [he]
  exact (HasDegreeLE.const 1 1).add (linear_degree u)

/-- The intermediate quadratic estimate from the sharp two-point argument. -/
theorem robust_polynomial_bound {r : ℕ} (hr : 4 ≤ r) {f : V → 𝔽} (h0 : f 0=0)
    (hf : HasDegreeLE r f) (hne : ¬ Exceptional r 2 f) :
    let δ := 1 / (2:ℚ)^r
    parityFraction f ≤ 1 - 9*δ/2 + 19*δ^2/2 := by
  classical
  let δ := 1 / (2:ℚ)^r
  let b := 1 - 9*δ/2 + 19*δ^2/2
  obtain ⟨u, hρ⟩ := exists_sparse_twist f
  let q := twist f u
  let ρ := density q
  let τ := triples q
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hk : 0 < (2:ℚ)^r := by positivity
  have hn : 0 < (Fintype.card V:ℚ) := by exact_mod_cast Fintype.card_pos
  have hd16 : δ ≤ 1/16 := by
    apply (div_le_div_iff₀ hk (by norm_num : (0:ℚ)<16)).mpr
    norm_num at *
    exact (show (16:ℚ)=2^4 by norm_num) ▸ pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hr
  have hb : 3/4 < b := by
    dsimp [b]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd16)
      (show 0 ≤ 9/2 - (19/2:ℚ)*(δ+1/16) by linarith)]
  have he : parityFraction f = 1-3*ρ+6*ρ^2-4*τ := parity_eq_density_triples f u
  have ht : 0 ≤ τ := by dsimp [τ, triples, uniformFraction]; positivity
  have hq0 : q 0 ≠ 0 := by simp [q, twist, h0]
  have hqdeg := twist_degree (by omega : 1 ≤ r) hf u
  have hρdef : ρ = ((supportPoints q).card:ℚ) / Fintype.card V := by
    unfold ρ density uniformFraction
    congr 2
    apply congrArg Finset.card
    ext x
    simp
  change parityFraction f ≤ b
  by_contra! ha
  change b < parityFraction f at ha
  have hρ4 : ρ < 1/4 := by change ρ ≤ _ at hρ; linarith
  by_cases hlow : 4*(2^r * (supportPoints q).card) < 7*Fintype.card V
  · rcases SmallSupport.small_support_gap (by omega : 0<r) hqdeg ⟨0,hq0⟩ hlow with h | ⟨hs,htrip⟩
    · exact hne (exceptional_of_fiber h0 u h.1)
    · have hs' : 2*((2:ℚ)^r * (supportPoints q).card) = 3*Fintype.card V := by exact_mod_cast hs
      have hsρ : ρ = 3*δ/2 := by
        rw [hρdef]; dsimp [δ]; field_simp; linarith
      have ht' : ((2:ℚ)^r)^2 * (Finset.univ.filter (fun v : V × V =>
          q v.1≠0 ∧ q v.2≠0 ∧ q (v.1+v.2)≠0)).card = (Fintype.card V : ℚ)^2 := by
        exact_mod_cast htrip hq0
      have hsτ : τ = δ^2 := by
        dsimp [τ, triples, uniformFraction, δ]
        rw [Fintype.card_prod, Nat.cast_mul]
        field_simp
        rw [mul_comm]
        convert! ht' using 2
        congr 2
        ext v
        simp
      dsimp [b] at ha
      rw [hsρ, hsτ] at he
      linarith
  · have hlarge : 7*(Fintype.card V:ℚ) ≤ 4*((2:ℚ)^r * (supportPoints q).card) := by
      exact_mod_cast (le_of_not_gt hlow)
    have hl : 7*δ/4 ≤ ρ := by
      rw [hρdef]; dsimp [δ]; field_simp; linarith
    have hmono := mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ 3 - 6*(ρ + 7*δ/4) by linarith)
    dsimp [b] at ha
    nlinarith [mul_pos hd (show 0 < 3/4 - 71*δ/8 by linarith)]

/-- Equation (4.1), for a normalized binary polynomial outside the exceptional family. -/
theorem robust_two_point {r : ℕ} (hr : 4 ≤ r) {f : V → 𝔽} (h0 : f 0=0)
    (hf : HasDegreeLE r f) (hne : ¬ Exceptional r 2 f) :
    parityFraction f ≤ RankProducts.basisProbability r 2 * (1 - 5*(1 / (2:ℚ)^r)/4) := by
  let δ := 1/(2:ℚ)^r
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hd16 : δ ≤ 1/16 := by
    apply (div_le_div_iff₀ (by positivity : 0 < (2:ℚ)^r) (by norm_num : (0:ℚ)<16)).mpr
    norm_num
    exact (show (16:ℚ)=2^4 by norm_num) ▸ pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hr
  have hp : RankProducts.basisProbability r 2 = (1-δ)*(1-2*δ) := by
    simp [RankProducts.basisProbability, Finset.prod_range_succ, δ, div_eq_mul_inv]
  rw [hp]
  change parityFraction f ≤ (1-δ)*(1-2*δ)*(1-5*δ/4)
  have h := robust_polynomial_bound hr h0 hf hne
  change parityFraction f ≤ 1-9*δ/2+19*δ^2/2 at h
  have hsq := mul_nonneg hd.le (sub_nonneg.mpr hd16)
  have hpos : 0 ≤ 1-15*δ-10*δ^2 := by nlinarith
  nlinarith [mul_nonneg hd.le hpos]

/-- The circle-valued exceptional family in the two-point theorem. -/
def IsExceptional (r : ℕ) (P : V → TopForm.Circle) : Prop :=
  ∃ (L : V →ₗ[𝔽] Point r) (u : V →+ TopForm.Circle), Function.Surjective L ∧
    ∀ x, P x = (if L x=0 then 0 else half) + u x

omit [Fintype V] [Module 𝔽 V] in
theorem circle_bit_degree {P : V → TopForm.Circle} {r : ℕ} (hp : HasDegreeLE r P)
    (ht : ∀ x, P x + P x=0) : HasDegreeLE r (fun x => TopForm.bit (P x)) := by
  let Q : V → TopForm.twoTorsion := fun x => ⟨P x, ht x⟩
  have hQ : HasDegreeLE r Q := by
    apply hasDegreeLE_iff_cubeDiff.mpr
    intro ds hl x
    apply Subtype.ext
    change TopForm.twoTorsion.subtype (cubeDiff ds Q x) = 0
    rw [← congrFun (cubeDiff_map TopForm.twoTorsion.subtype ds Q) x]
    exact hasDegreeLE_iff_cubeDiff.mp hp ds hl x
  exact SmallSupport.degree_map hQ TopForm.torsionEquiv.toAddMonoidHom

omit [Module 𝔽 V] in
theorem circle_parity {P : V → TopForm.Circle} (h0 : P 0=0) (ht : ∀ x, P x+P x=0) :
    halfProbability 2 P = parityFraction (fun x => TopForm.bit (P x)) := by
  rw [halfProbability_two P h0, parityFraction, fraction_eq_expect]
  apply Finset.expect_congr rfl
  intro v _
  apply congrArg bit
  apply propext
  rcases TopForm.torsion_cases (ht v.1) with h | h <;>
    rcases TopForm.torsion_cases (ht v.2) with k | k <;>
    rcases TopForm.torsion_cases (ht (v.1+v.2)) with m | m <;>
    simp [hit, h, k, m, half_add_half, half_ne_zero, Ne.symm half_ne_zero, add11]

omit [Fintype V] in
theorem circle_exceptional_of_binary {r : ℕ} {P : V → TopForm.Circle} (h0 : P 0=0)
    (ht : ∀ x, P x+P x=0) (he : Exceptional r 2 (fun x => TopForm.bit (P x))) :
    IsExceptional r P := by
  classical
  obtain ⟨L, hL, hg⟩ := he
  let g := fun x => TopForm.bit (P x) - kernelIndicator L x
  have hg' : HasDegreeLE 1 g := hg
  let u : V →+ 𝔽 :=
    { toFun := fun x => g x - g 0
      map_zero' := sub_self _
      map_add' := by
        intro x y
        have h := hg' y x
        change g (x+y) - g x = g (0+y) - g 0 at h
        rw [zero_add] at h
        rw [sub_eq_iff_eq_add.mp h]
        abel }
  let emb := TopForm.twoTorsion.subtype.comp TopForm.torsionEquiv.symm.toAddMonoidHom
  refine ⟨L, emb.comp u, hL, ?_⟩
  intro x
  have hzero : g 0 = 1 := by simp [g, h0, kernelIndicator]
  have emb0 : emb 0 = 0 := map_zero _
  have emb1 : emb 1 = half := by
    change ((TopForm.torsionEquiv.symm 1 : TopForm.twoTorsion) : TopForm.Circle) = half
    change ((if (1:𝔽)=0 then (0:TopForm.twoTorsion) else ⟨half,half_add_half⟩) : TopForm.twoTorsion).val = half
    simp
  change P x = (if L x=0 then 0 else half) + emb (g x-g 0)
  rw [hzero]
  rcases TopForm.torsion_cases (ht x) with h | h <;> by_cases e : L x=0 <;>
    simp [g, h, e, kernelIndicator, emb0, emb1, half_add_half, show -(1:𝔽)=1 by decide]

/-- Equation (4.1) in its normalized circle-valued formulation. -/
theorem circle_robust_two_point {r : ℕ} (hr : 4 ≤ r) {P : V → TopForm.Circle}
    (h0 : P 0=0) (hp : HasDegreeLE r P) (ht : ∀ x, P x+P x=0)
    (hne : ¬ IsExceptional r P) :
    halfProbability 2 P ≤ RankProducts.basisProbability r 2 * (1 - 5*(1 / (2:ℚ)^r)/4) := by
  rw [circle_parity h0 ht]
  exact robust_two_point hr (by simp [h0]) (circle_bit_degree hp ht)
    (fun he => hne (circle_exceptional_of_binary h0 ht he))

end AffineEvenCounts.ClassicalTwoPoint
