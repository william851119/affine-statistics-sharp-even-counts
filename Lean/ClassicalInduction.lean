module

public import ClassicalTransition
public import ClassicalBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Classical induction in the order of the tested cube, including the
stronger bound off the exceptional family. -/

@[expose] public section
open scoped BigOperators Classical
namespace AffineEvenCounts.ClassicalPhases
variable {V : Type*} [AddCommGroup V] [Module Bit V] [Fintype V]

omit [Module Bit V] in
theorem hitFraction_succ (c : ℕ) (f : V → Bit) :
    hitFraction (c+1) f = 𝔼 a, hitFraction c (diff a f) := by
  unfold hitFraction
  rw [uniformFraction_succ, Fintype.expect_eq_sum_div_card]
  simp only [List.ofFn_cons, cubeDiff]

theorem beta_succ_succ (r c : ℕ) :
    beta (r+1) (c+1) = (1-1/(2:ℚ)^(r+1)) * beta r c := by
  rw [beta, Finset.prod_range_succ', beta, pow_zero, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [pow_succ (2:ℚ) i, pow_succ (2:ℚ) r]
  congr 1
  field_simp

theorem weighted_bound {X : Type*} [Fintype X] [Nonempty X] (g : X → ℚ) (E : X → Prop)
    (p loss q : ℚ) (hp : 0 ≤ p) (hl : 0 ≤ loss)
    (hE : uniformFraction E ≤ q) (hin : ∀ x, E x → g x ≤ p)
    (hout : ∀ x, ¬ E x → g x ≤ p*(1-loss)) :
    (𝔼 x, g x) ≤ p * (1-loss*(1-q)) := by
  have hm := Finset.expect_le_expect (s := (Finset.univ : Finset X))
    (f := g) (g := fun x => p*(1-loss) + (p*loss)*TwoPoint.bit (E x)) (by
      intro x _
      by_cases hx : E x
      · simpa [TwoPoint.bit, hx, mul_sub] using hin x hx
      · simpa [TwoPoint.bit, hx] using hout x hx)
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect,
    ← TwoPoint.fraction_eq_expect] at hm
  linarith [mul_le_mul_of_nonneg_left hE (mul_nonneg hp hl)]

private theorem binary_step_inequality {δ q : ℚ} (hd : 0 ≤ δ) (hq : 0 ≤ q) (hq4 : q ≤ 1/4) :
    1-(2*δ*(1+2*q))*(1-q) ≤ (1-δ)*(1-δ*(1+q)) := by
  have hc : 2+q ≤ 2*(1+2*q)*(1-q) := by
    nlinarith [mul_nonneg hq (sub_nonneg.mpr hq4)]
  nlinarith [mul_le_mul_of_nonneg_left hc hd, mul_nonneg (sq_nonneg δ) (show 0 ≤ 1+q by linarith)]

private theorem robust_hitFraction_index :
    ∀ a r : ℕ, a+4 ≤ r → ∀ f : V → Bit, HasDegreeLE r f → ¬ Exceptional r (a+2) f →
      hitFraction (a+2) f ≤ beta r (a+2) * (1-(1/(2:ℚ)^r)*(1+1/(2:ℚ)^(a+2))) := by
  intro a
  induction a with
  | zero => exact fun _ hr _ hf hn => robust_hitFraction_two hr hf hn
  | succ a ih =>
    intro r hr f hf hn
    obtain ⟨m, rfl⟩ : ∃ m, r=m+3 := ⟨r-3, by omega⟩
    let p := beta (m+2) (a+2)
    let δ := 1/(2:ℚ)^(m+3)
    let q := 1/(2:ℚ)^(a+3)
    let E := fun x => Exceptional (m+2) (a+2) (diff x f)
    have hp : 0 ≤ p := (RankProducts.basisProbability_pos (r := m+2) (c := a+2) (by omega)).le
    have hd : 0 ≤ δ := by dsimp [δ]; positivity
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have hq4 : q ≤ 1/4 := by
      apply (div_le_div_iff₀ (by positivity : 0 < (2:ℚ)^(a+3)) (by norm_num : (0:ℚ)<4)).mpr
      norm_num
      exact (show (4:ℚ)=2^2 by norm_num) ▸ pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (by omega)
    have hδ : 1/(2:ℚ)^(m+2) = 2*δ := by dsimp [δ]; rw [pow_succ (2:ℚ) (m+2)]; field_simp
    have hq' : 1/(2:ℚ)^(a+2) = 2*q := by dsimp [q]; rw [pow_succ (2:ℚ) (a+2)]; field_simp
    have hm := weighted_bound (fun x => hitFraction (a+2) (diff x f)) E p (2*δ*(1+2*q)) q hp
      (by positivity) (few_exceptional_derivatives (by omega) hf hn)
      (fun x hx => (exceptional_hitFraction hx (by omega)).le)
      (fun x hx => by
        have hh := ih (m+2) (by omega) (diff x f) (hf x) hx
        rw [hδ,hq'] at hh
        exact hh)
    rw [hitFraction_succ (a+2), beta_succ_succ (m+2) (a+2)]
    change _ ≤ ((1-δ)*p)*(1-δ*(1+q))
    calc
      _ ≤ _ := hm
      _ ≤ p*((1-δ)*(1-δ*(1+q))) := mul_le_mul_of_nonneg_left (binary_step_inequality hd hq hq4) hp
      _ = _ := by ring

/-- The robust classical estimate (5.1) for every cube order at least two. -/
theorem robust_hitFraction {r c : ℕ} (hc : 2 ≤ c) (hcr : c+2 ≤ r) {f : V → Bit}
    (hf : HasDegreeLE r f) (hn : ¬ Exceptional r c f) :
    hitFraction c f ≤ beta r c * (1-(1/(2:ℚ)^r)*(1+1/(2:ℚ)^c)) := by
  obtain ⟨a, rfl⟩ : ∃ a, c=a+2 := ⟨c-2, by omega⟩
  exact robust_hitFraction_index a r (by omega) f hf hn

/-- The sharp classical bound, including exceptional phases with equality. -/
theorem sharp_hitFraction {r c : ℕ} (hc : 2 ≤ c) (hcr : c+2 ≤ r) {f : V → Bit}
    (hf : HasDegreeLE r f) : hitFraction c f ≤ beta r c := by
  obtain ⟨a,rfl⟩ : ∃ a, c=a+1 := ⟨c-1, by omega⟩
  by_cases he : Exceptional r (a+1) f
  · exact (exceptional_hitFraction he (by omega)).le
  · apply (robust_hitFraction hc hcr hf he).trans
    have hb : 0 ≤ beta r (a+1) := (RankProducts.basisProbability_pos (r := r) (c := a+1) (by omega)).le
    have hpos : 0 ≤ (1/(2:ℚ)^r)*(1+1/(2:ℚ)^(a+1)) := by positivity
    nlinarith [mul_nonneg hb hpos]

end AffineEvenCounts.ClassicalPhases
