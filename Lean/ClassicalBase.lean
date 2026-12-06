module

public import ClassicalIndicator
public import ClassicalTwoPoint
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-! Changing the base value of a binary polynomial and the rooted two-point estimate. -/

@[expose] public section
namespace AffineEvenCounts.ClassicalPhases
open scoped Classical
variable {V : Type*} [AddCommGroup V] [Module Bit V] [Fintype V]

omit [Module Bit V] in
theorem hitFraction_sub_const (c : ℕ) (f : V → Bit) (b : Bit) :
    hitFraction (c+1) (fun x => f x-b) = hitFraction (c+1) f := by
  unfold hitFraction
  congr 1
  funext u
  rw [List.ofFn_succ, cubeDiff_sub_const]

omit [Fintype V] in
theorem exceptional_of_sub_const {r c : ℕ} {f : V → Bit} {b : Bit}
    (h : Exceptional r c (fun x => f x - b)) : Exceptional r c f := by
  obtain ⟨L,hl,hd⟩ := h
  refine ⟨L,hl,?_⟩
  have he : (fun x => f x - kernelIndicator L x) =
      fun x => (f x-b-kernelIndicator L x)+b := by funext x; abel
  rw [he]
  exact SmallSupport.degree_add hd (SmallSupport.degree_const _ _)

omit [Module Bit V] in
theorem hitFraction_two {f : V → Bit} (h0 : f 0 = 0) :
    hitFraction 2 f = ClassicalTwoPoint.parityFraction f := by
  unfold hitFraction ClassicalTwoPoint.parityFraction
  rw [TwoPoint.fraction_eq_expect, TwoPoint.fraction_eq_expect]
  apply Fintype.expect_equiv (finTwoArrowEquiv V)
  intro u
  change TwoPoint.bit (cubeDiff (List.ofFn u) f 0 = 1) =
    TwoPoint.bit (f (u 0)+f (u 1)+f (u 0+u 1) = 1)
  simp only [List.ofFn_succ, List.ofFn_zero, cubeDiff, diff, zero_add, h0,
    SmallSupport.sub_bitSpace, add_zero, Fin.succ_zero_eq_one]
  rw [add_comm (u 1) (u 0)]
  ac_rfl

theorem robust_hitFraction_two {r : ℕ} {f : V → Bit} (hr : 4 ≤ r) (hf : HasDegreeLE r f)
    (hn : ¬ Exceptional r 2 f) :
    hitFraction 2 f ≤ beta r 2 * (1-(1/(2:ℚ)^r)*(1+1/(2:ℚ)^2)) := by
  let g := fun x => f x-f 0
  have h0 : g 0 = 0 := sub_self _
  have hg := ClassicalTwoPoint.robust_two_point hr h0 (hf.sub_const (f 0))
    (fun he => hn (exceptional_of_sub_const he))
  rw [← hitFraction_two h0] at hg
  rw [← hitFraction_sub_const 1 f (f 0)]
  calc
    _ ≤ _ := hg
    _ = _ := by change beta r 2 * _ = _; ring

end AffineEvenCounts.ClassicalPhases
