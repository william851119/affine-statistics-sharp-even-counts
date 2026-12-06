module

public import PolynomialLift
public import RankProducts
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

/-! Two independently sampled directions in a binary group. Cyclic invariance
of the triple of directions gives the nonclassical two-point estimate. -/

@[expose] public section
open scoped BigOperators
namespace AffineEvenCounts.TwoPoint

variable {V : Type*} [AddCommGroup V] [Fintype V]

noncomputable def bit (p : Prop) : ℚ := by classical exact if p then 1 else 0

theorem fraction_eq_expect {α : Type*} [Fintype α] (p : α → Prop) :
    uniformFraction p = 𝔼 x, bit (p x) := by
  classical
  simp only [uniformFraction, Fintype.expect_eq_sum_div_card, bit, Finset.natCast_card_filter]

noncomputable def pairMean (f : V → V → V → ℚ) : ℚ :=
  𝔼 v : V × V, f v.1 v.2 (v.1+v.2)

theorem pairMean_iter (f : V → V → V → ℚ) :
    pairMean f = 𝔼 x, 𝔼 y, f x y (x+y) := by
  unfold pairMean
  rw [← Finset.univ_product_univ, Finset.expect_product]

theorem pairMean_rotate (binary : ∀ a : V, a+a=0) (f : V → V → V → ℚ) :
    pairMean (fun x y z => f y z x) = pairMean f := by
  let e : V × V ≃ V × V :=
    { toFun := fun v => (v.2, v.1+v.2)
      invFun := fun v => (v.1+v.2, v.1)
      left_inv := by rintro ⟨x,y⟩; simp [add_comm y, add_assoc, binary]
      right_inv := by rintro ⟨x,y⟩; simp [add_right_comm x y x, binary] }
  apply Fintype.expect_equiv e
  rintro ⟨x,y⟩
  change f y (x+y) x = f y (x+y) (y+(x+y))
  rw [add_left_comm y x y, binary, add_zero]

theorem pairMean_mono {f g : V → V → V → ℚ}
    (h : ∀ x y z, f x y z ≤ g x y z) : pairMean f ≤ pairMean g :=
  Finset.expect_le_expect fun v _ => h v.1 v.2 (v.1+v.2)

theorem pairMean_add (f g : V → V → V → ℚ) :
    pairMean (fun x y z => f x y z + g x y z) = pairMean f + pairMean g :=
  Finset.expect_add_distrib _ _ _

theorem pairMean_sub (f g : V → V → V → ℚ) :
    pairMean (fun x y z => f x y z - g x y z) = pairMean f - pairMean g :=
  Finset.expect_sub_distrib _ _ _

theorem pairMean_scale (c : ℚ) (f : V → V → V → ℚ) :
    pairMean (fun x y z => c * f x y z) = c * pairMean f := (Finset.mul_expect _ _ _).symm

theorem pairMean_const (c : ℚ) : pairMean (V := V) (fun _ _ _ => c) = c :=
  Fintype.expect_const _

theorem pairMean_first (f : V → ℚ) : pairMean (fun x _ _ => f x) = 𝔼 x, f x := by
  simp only [pairMean_iter, Fintype.expect_const]

theorem pairMean_product (f g : V → ℚ) :
    pairMean (fun x y _ => f x * g y) = (𝔼 x, f x) * (𝔼 y, g y) := by
  rw [pairMean_iter, Finset.expect_mul_expect]

abbrev Circle := AddCircle (1 : ℝ)

/-- The rooted two-point equation for the normalized phase. -/
def hit (a b c : Circle) : Prop := c = a+b+half

theorem halfProbability_two (P : V → Circle) (h0 : P 0 = 0) :
    halfProbability 2 P = pairMean (fun x y z => bit (hit (P x) (P y) (P z))) := by
  rw [pairMean_iter, halfProbability_succ, ← Fintype.expect_eq_sum_div_card]
  apply Finset.expect_congr rfl
  intro x _
  rw [halfProbability_one, fraction_eq_expect]
  apply Finset.expect_congr rfl
  intro y _
  congr 1
  apply propext
  simp only [diff, zero_add, h0, sub_zero, hit]
  rw [add_comm y x]
  constructor
  · intro h
    rw [sub_eq_iff_eq_add] at h
    rw [sub_eq_iff_eq_add] at h
    rw [h]
    abel
  · intro h
    rw [h]
    abel

private theorem hit_double {a b c : Circle} (h : hit a b c) : c+c = (a+a)+(b+b) := by
  rw [show c = a+b+half from h]
  calc
    _ = (a+a)+(b+b)+(half+half) := by abel
    _ = _ := by rw [half_add_half, add_zero]

private theorem hit_pair {a b c : Circle} (h : hit a b c) (h' : hit b c a) : b+b=0 := by
  apply add_left_cancel (a := a)
  rw [add_zero]
  calc
    a+(b+b) = b+(a+b+half)+half := by
      calc
        _ = a+(b+b)+(half+half) := by rw [half_add_half, add_zero]
        _ = _ := by abel
    _ = a := by rw [← show c = a+b+half from h]; exact h'.symm

private theorem one_outside {a b c : Circle} (da : a+a ≠ 0) (db : b+b=0) (dc : c+c=0) :
    ¬(hit a b c ∨ hit b c a ∨ hit c a b) := by
  rintro (h|h|h)
  · exact da (by simpa only [dc, db, add_zero] using (hit_double h).symm)
  · exact da (by simpa only [db, dc, add_zero] using hit_double h)
  · exact da (by simpa only [dc, db, zero_add] using (hit_double h).symm)

set_option maxHeartbeats 1600000 in
private theorem cyclic_indicator (a b c : Circle) :
    bit (hit a b c) + bit (hit b c a) + bit (hit c a b) ≤
      3 - 3 * (bit (a+a≠0) + bit (b+b≠0) + bit (c+c≠0)) +
      5 * (bit (a+a≠0) * bit (b+b≠0) + bit (b+b≠0) * bit (c+c≠0) +
        bit (c+c≠0) * bit (a+a≠0)) := by
  have h1 := @one_outside a b c
  have h2 := @one_outside b c a
  have h3 := @one_outside c a b
  by_cases da : a+a=0 <;> by_cases db : b+b=0 <;> by_cases dc : c+c=0 <;>
    by_cases e : hit a b c <;> by_cases f : hit b c a <;> by_cases g : hit c a b <;>
    norm_num [bit, da, db, dc, e, f, g] <;>
    first
    | exact da (hit_pair g e)
    | exact db (hit_pair e f)
    | exact dc (hit_pair f g)
    | apply h1 da db dc; tauto
    | apply h2 db dc da; tauto
    | apply h3 dc da db; tauto

/-- Second inequality in (4.4). The three cyclic tests have equal means.
Each two of the three directions are independent. -/
theorem cyclic_bound (binary : ∀ a : V, a+a=0) (P : V → Circle) (h0 : P 0=0) :
    halfProbability 2 P ≤ 1 - 3 * uniformFraction (fun x => P x + P x ≠ 0) +
      5 * (uniformFraction (fun x => P x + P x ≠ 0))^2 := by
  let D := fun x => bit (P x + P x ≠ 0)
  let E := fun x y z => bit (hit (P x) (P y) (P z))
  let rho := 𝔼 x, D x
  have hmean := pairMean_mono (V := V)
    (f := fun x y z => E x y z + E y z x + E z x y)
    (g := fun x y z => 3 - 3 * (D x + D y + D z) +
      5 * (D x * D y + D y * D z + D z * D x))
    (fun x y z => cyclic_indicator (P x) (P y) (P z))
  have hy : pairMean (fun _ y _ => D y) = rho :=
    (pairMean_rotate binary (fun x _ _ => D x)).trans (pairMean_first D)
  have hz : pairMean (fun _ _ z => D z) = rho :=
    (pairMean_rotate binary (fun _ y _ => D y)).trans hy
  have hyz : pairMean (fun _ y z => D y * D z) = rho*rho :=
    (pairMean_rotate binary (fun x y _ => D x * D y)).trans (pairMean_product D D)
  have hzx : pairMean (fun x _ z => D z * D x) = rho*rho :=
    (pairMean_rotate binary (fun _ y z => D y * D z)).trans hyz
  have he := pairMean_rotate binary E
  have he' := (pairMean_rotate binary (fun x y z => E y z x)).trans he
  simp only [pairMean_add, pairMean_sub, pairMean_scale, pairMean_const,
    he, he', hy, hz, hyz, hzx, pairMean_first, pairMean_product] at hmean
  rw [halfProbability_two P h0, fraction_eq_expect]
  change pairMean E ≤ 1 - 3*rho + 5*rho^2
  change _ ≤ 3 - 3*(rho+rho+rho) + 5*(rho*rho+rho*rho+rho*rho) at hmean
  nlinarith only [hmean]

private theorem slice_le_half (binary : ∀ x : V, x+x=0) (P : V → Circle)
    (x : V) (hx : P x + P x ≠ 0) :
    (𝔼 y, bit (hit (P x) (P y) (P (x+y)))) ≤ 1/2 := by
  let f := fun y => bit (hit (P x) (P y) (P (x+y)))
  let e : V ≃ V := ⟨fun y => x+y, fun y => x+y,
    fun y => by change x+(x+y)=y; rw [← add_assoc, binary, zero_add],
    fun y => by change x+(x+y)=y; rw [← add_assoc, binary, zero_add]⟩
  have he : (𝔼 y, f (x+y)) = 𝔼 y, f y := Fintype.expect_equiv e _ _ (fun _ => rfl)
  have hs (y : V) : f y + f (x+y) ≤ 1 := by
    have hn : ¬(hit (P x) (P y) (P (x+y)) ∧ hit (P x) (P (x+y)) (P y)) := by
      rintro ⟨h,h'⟩
      apply hx
      have hc : hit (P (x+y)) (P x) (P y) := by
        simpa only [hit, add_comm (P x) (P (x+y))] using h'
      exact hit_pair hc h
    change bit _ + bit (hit (P x) (P (x+y)) (P (x+(x+y)))) ≤ 1
    rw [← add_assoc, binary, zero_add]
    by_cases h : hit (P x) (P y) (P (x+y))
    · have hh : ¬hit (P x) (P (x+y)) (P y) := fun h' => hn ⟨h,h'⟩
      simp [bit, h, hh]
    · by_cases h' : hit (P x) (P (x+y)) (P y) <;> norm_num [bit, h, h']
  have havg := Finset.expect_le Finset.univ_nonempty (fun y _ => hs y)
  rw [Finset.expect_add_distrib, he] at havg
  change (𝔼 y, f y) ≤ 1/2
  linarith

theorem slice_eq (P : V → Circle) (h0 : P 0 = 0) (x : V) :
    (𝔼 y, bit (hit (P x) (P y) (P (x+y)))) = halfProbability 1 (diff x P) := by
  rw [halfProbability_one, fraction_eq_expect]
  apply Finset.expect_congr rfl
  intro y _
  congr 1
  apply propext
  simp only [diff, zero_add, h0, sub_zero, hit, add_comm y x]
  constructor
  · intro h; rw [h]; abel
  · intro h
    rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add] at h
    rw [h]; abel

/-- First inequality in (4.4), by pairing y and x+y inside each slice. -/
theorem linear_bound (binary : ∀ x : V, x+x=0) {r : ℕ} {P : V → Circle}
    (h0 : P 0 = 0) (hp : HasDegreeLE (r+1) P) :
    halfProbability 2 P ≤ 1 - 1/(2:ℚ)^r -
      (1/2 - 1/(2:ℚ)^r) * uniformFraction (fun x => P x + P x ≠ 0) := by
  let u := 1/(2:ℚ)^r
  have h (x : V) : (𝔼 y, bit (hit (P x) (P y) (P (x+y)))) ≤
      1-u - (1/2-u) * bit (P x + P x ≠ 0) := by
    by_cases hx : P x + P x = 0
    · rw [slice_eq P h0]
      simpa [bit, hx, u] using halfProbability_one_le (hp x)
    · have hh := slice_le_half binary P x hx
      rw [show bit (P x + P x ≠ 0) = 1 by simp [bit, hx], mul_one]
      linarith
  rw [halfProbability_two P h0, pairMean_iter, fraction_eq_expect]
  have hh := Finset.expect_le_expect (s := Finset.univ) (fun x _ => h x)
  simpa only [Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.mul_expect, u] using hh

private theorem combine_bounds {a ρ δ : ℚ} (hd : 0 < δ) (hδ : δ ≤ 1/16)
    (hρ : 2*δ ≤ ρ) (hlin : a ≤ 1-2*δ-(1/2-2*δ)*ρ)
    (hquad : a ≤ 1-3*ρ+5*ρ^2) :
    a ≤ (1-δ)*(1-2*δ)*(1-2*δ) := by
  have hB : a ≤ 1-6*δ+20*δ^2 := by
    by_cases h : ρ ≤ 1/2-2*δ/3
    · have h' : 5*ρ+10*δ-3 ≤ 0 := by linarith
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hρ) h']
    · have h' : 0 ≤ (1/2-2*δ)*(ρ-(1/2-2*δ/3)) :=
        mul_nonneg (by linarith) (by linarith)
      have h'' : 0 ≤ (1-16*δ)*(3-16*δ) := mul_nonneg (by linarith) (by linarith)
      nlinarith
  have hd2 : δ^2 ≤ δ/16 := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hδ)]
  have hh : 0 ≤ δ*(1-12*δ-4*δ^2) := mul_nonneg hd.le (by linarith)
  nlinarith

/-- The nonclassical two-point bound (4.2), with the full degree parameter. -/
theorem nonclassical_upper (binary : ∀ x : V, x+x=0) {r : ℕ} (hr : 4 ≤ r)
    {P : V → Circle} (h0 : P 0 = 0) (hp : HasDegreeLE r P) (hne : ∃ x, P x + P x ≠ 0) :
    halfProbability 2 P ≤ RankProducts.basisProbability r 2 * (1-2/(2:ℚ)^r) := by
  cases r with
  | zero => omega
  | succ r =>
    let δ := 1/(2:ℚ)^(r+1)
    let ρ := uniformFraction (fun x => P x + P x ≠ 0)
    have hδ : δ ≤ 1/16 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have hh := pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num) hr
      norm_num at hh ⊢
      exact hh
    have hrec : 1/(2:ℚ)^r = 2*δ := by dsimp [δ]; rw [pow_succ]; field_simp
    have hρ : 1/(2:ℚ)^r ≤ ρ := by
      classical
      have hs := minimumSupport (hp.double binary) hne
      have hv : ρ = ((supportPoints (fun x => P x + P x)).card : ℚ)/Fintype.card V := by
        unfold ρ uniformFraction
        apply congrArg (fun S : Finset V => (S.card : ℚ)/Fintype.card V)
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_supportPoints]
      rw [hv]
      rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr Fintype.card_pos)]
      rw [one_mul, mul_comm]
      exact_mod_cast hs
    rw [hrec] at hρ
    have hl := linear_bound binary h0 hp
    rw [hrec] at hl
    have hh := combine_bounds (δ := δ) (ρ := ρ) (a := halfProbability 2 P)
      (by dsimp [δ]; positivity) hδ hρ hl (cyclic_bound binary P h0)
    convert hh using 1
    simp only [RankProducts.basisProbability, Finset.prod_range_succ, Finset.prod_range_zero,
      one_mul, pow_zero, pow_one, δ]
    ring

end AffineEvenCounts.TwoPoint
