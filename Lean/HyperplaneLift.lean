module

public import EquationPhase
public import PolynomialLift
public import TopForm

/-! The contribution of a single lifted hyperplane to a circle-valued
polynomial. At the top order its difference is the product of the row bits. -/

@[expose] public section
namespace AffineEvenCounts.HyperplaneLift

local notation "𝔽" => ZMod 2
local notation "𝕋" => AddCircle (1 : ℝ)
variable {V : Type*} [AddCommGroup V]

noncomputable def lift (L : V →+ 𝔽) (r : ℕ) (x : V) : 𝕋 :=
  dyadicPhase r (if L x = 1 then 1 else 0)

theorem lift_zero (L : V →+ 𝔽) (r : ℕ) : lift L r 0 = 0 := by simp [lift]

theorem cube_lift (L : V →+ 𝔽) {e : V} (he : L e=1)
    (r : ℕ) (a : V) (ds : List V) (x : V) :
    cubeDiff (a::ds) (lift L r) x = dyadicPhase r ((-2:ℤ)^ds.length *
      (if allOne L (a::ds) then (if L x=0 then 1 else -1) else 0)) := by
  unfold lift
  rw [cubeDiff_map]
  dsimp only
  rw [cubeDiff_integer]
  apply congrArg (dyadicPhase r)
  simpa using weighted_equation_difference (Finset.univ : Finset Unit) (fun _ => 1)
    (fun _ => L) e (fun _ => he) a ds x

theorem lift_degree (L : V →+ 𝔽) {e : V} (he : L e=1) (r : ℕ) : HasDegreeLE r (lift L r) := by
  apply hasDegreeLE_iff_cubeDiff.mpr
  intro ds hlen x
  cases ds with
  | nil => simp at hlen
  | cons a ds =>
    rw [cube_lift L he, show ds.length=r by simpa using hlen, dyadicPhase_multiple]

theorem double_lift (L : V →+ 𝔽) (r : ℕ) (x : V) :
    lift L (r+1) x + lift L (r+1) x = lift L r x := by
  unfold lift
  by_cases h : L x=1
  · simp only [ite_eq_left h, dyadicPhase, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Int.cast_one, ← AddCircle.coe_add]
    apply congrArg (fun a : ℝ => (a : 𝕋))
    rw [pow_succ]
    field_simp
    norm_num
  · simp [h]

theorem cube_lift_top (L : V →+ 𝔽) {e : V} (he : L e=1) (a : V) (ds : List V) :
    cubeDiff (a::ds) (lift L (ds.length+1)) 0 =
      if allOne L (a::ds) then half else 0 := by
  rw [cube_lift L he]
  by_cases h : allOne L (a::ds) = true
  · simp only [h, map_zero, ite_true, mul_one]
    simpa using dyadicPhase_odd ds.length 0 1 (by decide)
  · simp [h]

theorem cubeDiff_add (ds : List V) (P Q : V → 𝕋) :
    cubeDiff ds (fun x => P x + Q x) = fun x => cubeDiff ds P x + cubeDiff ds Q x := by
  induction ds generalizing P Q with
  | nil => rfl
  | cons a ds ih =>
    have hh : diff a (fun x => P x+Q x) = fun x => diff a P x+diff a Q x := by
      funext x; simp only [diff]; abel
    simp only [cubeDiff, hh, ih]

theorem cubeDiff_sub (ds : List V) (P Q : V → 𝕋) :
    cubeDiff ds (fun x => P x - Q x) = fun x => cubeDiff ds P x - cubeDiff ds Q x := by
  induction ds generalizing P Q with
  | nil => rfl
  | cons a ds ih =>
    have hh : diff a (fun x => P x-Q x) = fun x => diff a P x-diff a Q x := by
      funext x; simp only [diff]; abel
    simp only [cubeDiff, hh, ih]

/-- At order c the low-degree summand from splitting the double vanishes
pointwise, with the same conclusion on every restricted row event. -/
theorem low_double_reduction [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    {r c : ℕ} (P : V → 𝕋) (hp : HasDegreeLE r P) (h0 : P 0=0)
    (hd : HasDegreeLE c (fun x => P x+P x)) (hle : c+1 ≤ r) :
    ∃ C, HasDegreeLE r C ∧ C 0=0 ∧ (∀ x, C x+C x=0) ∧
      ∀ a : Fin (c+2) → V, cubeDiff (List.ofFn a) P 0 = cubeDiff (List.ofFn a) C 0 := by
  obtain ⟨C,Q,hC,hQ,hC0,_,h2,hs⟩ := split_double_on_space P hp hd hle h0
  refine ⟨C,hC,hC0,h2,fun a => ?_⟩
  rw [show P = (fun x => C x + Q x) from funext hs, cubeDiff_add]
  dsimp only
  rw [hasDegreeLE_iff_cubeDiff.mp hQ (List.ofFn a) (by simp) 0, add_zero]

end AffineEvenCounts.HyperplaneLift
