module

public import DividedSquare

/-! The divided square of a rank-four form extended by a transverse pair. -/

@[expose] public section
namespace AffineEvenCounts.AlternatingForms.BinaryExterior
open QuarticIncidence
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]

omit [FiniteDimensional 𝔽 V] in
private theorem eq_of_curry_eq {n : ℕ} {F G : Form V (n+1)}
    (h : ∀ a,F.curryLeft a=G.curryLeft a) : F=G := by
  ext v
  have he := AlternatingMap.congr_fun (h (v 0)) (Fin.tail v)
  change F (Fin.cons (v 0) (Fin.tail v))=G (Fin.cons (v 0) (Fin.tail v)) at he
  simpa only [Fin.cons_self_tail] using he

set_option maxHeartbeats 700000 in
theorem dividedSquare_add_pair (ω : Form V 2) (x t : Module.Dual 𝔽 V) :
    dividedSquare (ω+wedge x (oneForm t))=dividedSquare ω+wedge x (wedge t ω) := by
  apply eq_of_curry_eq
  intro a
  simp only [AlternatingMap.curryLeft_add,LinearMap.add_apply,dividedSquare_curryLeft,curry_wedge,curry_as_oneForm]
  rw [pairCovector_add ω (wedge x (oneForm t)) a,pairCovector_wedge x t a]
  have ht0 : wedge t (wedge x (oneForm t))=0 := by rw [wedge_comm t x,wedge_one_self,wedge_zero_right]
  have hx0 := wedge_twice x (oneForm t)
  have heq : wedge (pairCovector ω a) (wedge x (oneForm t)) =
      wedge x (wedge t (oneForm (pairCovector ω a))) := by
    rw [wedge_comm (pairCovector ω a) x,wedge_one_comm]
  have hbits : ∀ s : 𝔽,s=0 ∨ s=1 := by decide
  rcases hbits (x a) with hx|hx <;> rcases hbits (t a) with ht|ht <;>
    simp only [hx,ht,zero_smul,one_smul,zero_add,add_zero,wedge_add_right,wedge_add_left,
      heq,ht0,hx0] <;> abel

end AffineEvenCounts.AlternatingForms.BinaryExterior
