module

public import BasicCubic
public import CubicEight
import Mathlib.Tactic.FinCases

/-! Four-dimensional binary quadratics, their ten coefficients, and the
coordinate computations in the negative-rank-four cubic argument. -/

@[expose] public section
namespace AffineEvenCounts.QuadraticFour
open ClassicalPhases BasicCubic
local notation "𝔽" => ZMod 2
abbrev Space := Point 4

def point (n : Fin 16) : Space := fun i => if n.val.testBit i.val then 1 else 0

def index (x : Space) : Fin 16 := Fin.ofNat 16
  ((x 0).val + 2*(x 1).val + 4*(x 2).val + 8*(x 3).val)

theorem point_index (x : Space) : point (index x)=x := by
  revert x; decide +kernel

theorem index_point (n : Fin 16) : index (point n)=n := by
  revert n; decide +kernel

def pointEquiv : Fin 16 ≃ Space := ⟨point,index,index_point,point_index⟩

def coefficient (c : Fin 1024) (i : Fin 10) : 𝔽 := if c.val.testBit i.val then 1 else 0

theorem coefficient_surjective : Function.Surjective coefficient := by
  apply ((Fintype.bijective_iff_injective_and_card coefficient).2 ?_).2
  refine ⟨?_,by simp [Fintype.card_fun,ZMod.card]⟩
  intro x y he
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<10
  · have hh := congrFun he (⟨j,hj⟩ : Fin 10)
    change (if x.val.testBit j then (1 : 𝔽) else 0)=(if y.val.testBit j then 1 else 0) at hh
    cases hx : x.val.testBit j <;> cases hy : y.val.testBit j <;> simp_all
  · have hp : (1024 : ℕ) ≤ 2^j :=
      Nat.pow_le_pow_right (by decide : 0<2) (show 10≤j by omega)
    rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hp),Nat.testBit_lt_two_pow (y.isLt.trans_le hp)]

def polynomial (a : Fin 10 → 𝔽) (x : Space) : 𝔽 :=
  a 0*x 0 + a 1*x 1 + a 2*x 2 + a 3*x 3 +
  a 4*x 0*x 1 + a 5*x 0*x 2 + a 6*x 0*x 3 +
  a 7*x 1*x 2 + a 8*x 1*x 3 + a 9*x 2*x 3

def eval (c : Fin 1024) : Space → 𝔽 := polynomial (coefficient c)

def basis (i : Fin 4) : Space := Pi.single i 1

/-- Squarefree linear and quadratic monomials represent all normalized
degree-at-most-two binary functions in four variables. -/
theorem coefficients {q : Space → 𝔽} (hq : HasDegreeLE 2 q) (h0 : q 0=0) :
    ∃ a : Fin 10 → 𝔽, q=polynomial a := by
  let B := bitForm hq
  let p := pair B
  let e := basis
  let a : Fin 10 → 𝔽 := ![q (e 0),q (e 1),q (e 2),q (e 3),
    p (e 0) (e 1),p (e 0) (e 2),p (e 0) (e 3),
    p (e 1) (e 2),p (e 1) (e 3),p (e 2) (e 3)]
  have add (x y : Space) : q (x+y)=q x+q y+p x y := by
    have hh := polar_eval hq x y
    change p x y=_ at hh
    rw [hh,h0]; abel
  have sm (t : 𝔽) (x : Space) : q (t • x)=t*q x := by
    rcases (show ∀ z : 𝔽, z=0 ∨ z=1 by decide) t with rfl|rfl <;> simp [h0]
  have pa (x y z : Space) : p (x+y) z=p x z+p y z := by
    rw [show p (x+y) z=pairLinear B z (x+y) from (pairLinear_apply B z (x+y)).trans (pair_symm B z (x+y)) |>.symm,
      map_add,pairLinear_apply,pairLinear_apply,pair_symm B z x,pair_symm B z y]
  have ps (t u : 𝔽) (x y : Space) : p (t • x) (u • y)=t*u*p x y := by
    change (B.curryLeft (t • x)) (fun _ => u • y)=_
    rw [map_smul,smul_apply,smul_eq_mul]
    change t*(pair B x (u • y))=_
    rw [←pairLinear_apply,map_smul,smul_eq_mul,pairLinear_apply]; ring
  refine ⟨a,?_⟩
  funext x
  have he : x 0 • e 0 + x 1 • e 1 + x 2 • e 2 + x 3 • e 3=x := by
    funext i
    fin_cases i <;> simp [e,basis]
  calc
    q x = q (x 0 • e 0 + x 1 • e 1 + x 2 • e 2 + x 3 • e 3) := congrArg q he.symm
    _ = polynomial a x := by
      simp only [add,pa,ps,sm]
      dsimp [polynomial,a]
      ring

theorem exists_code {q : Space → 𝔽} (hq : HasDegreeLE 2 q) (hz : q 0=0) :
    ∃ c : Fin 1024, q=eval c := by
  obtain ⟨a,rfl⟩ := coefficients hq hz
  obtain ⟨c,hc⟩ := coefficient_surjective a
  exact ⟨c,congrArg polynomial hc.symm⟩

def standard (v : Space) : 𝔽 := v 0+v 1+v 0*v 1+v 2*v 3

end AffineEvenCounts.QuadraticFour
