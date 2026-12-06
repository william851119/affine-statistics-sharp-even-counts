module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The affine-equation identity

For a binary-valued additive functional, the iterated ordinary difference of
its integral kernel indicator detects precisely the tuples on which every
evaluation is one. Summing over a finite family of functionals gives an exact
formula for the iterated difference of their weighted kernel count.
-/

@[expose] public section

namespace AffineEvenCounts

variable {V : Type*} [AddCommGroup V]

/-- Ordinary additive differences with the indicated list of directions. -/
def iteratedDifference : List V → (V → ℤ) → V → ℤ
  | [], f, x => f x
  | a :: rest, f, x =>
      iteratedDifference rest f (x + a) - iteratedDifference rest f x

/-- Every direction has evaluation one at the point in question. -/
def allOne (ev : V →+ ZMod 2) (directions : List V) : Bool :=
  directions.all fun a => decide (ev a = 1)

private def kernelBit (z : ZMod 2) : ℤ := if z = 0 then 1 else 0

private def signBit (z : ZMod 2) : ℤ := if z = 0 then -1 else 1

private theorem kernelBit_step (z b : ZMod 2) :
    kernelBit (z + b) - kernelBit z = if b = 1 then signBit z else 0 := by
  fin_cases z <;> fin_cases b <;> decide

private theorem signBit_step (z b : ZMod 2) :
    signBit (z + b) - signBit z = if b = 1 then -2 * signBit z else 0 := by
  fin_cases z <;> fin_cases b <;> decide

private theorem kernel_difference_at (ev : V →+ ZMod 2) (a : V) (rest : List V)
    (x : V) :
    iteratedDifference (a :: rest) (fun y => kernelBit (ev y)) x =
      if allOne ev (a :: rest) then (-2 : ℤ) ^ rest.length * signBit (ev x) else 0 := by
  induction rest generalizing a x with
  | nil =>
    simp [iteratedDifference, allOne, map_add, kernelBit_step]
  | cons b tail ih =>
    change iteratedDifference (b :: tail) _ (x + a) -
      iteratedDifference (b :: tail) _ x = _
    rw [ih, ih, map_add]
    change _ = if (decide (ev a = 1) && allOne ev (b :: tail)) then _ else _
    by_cases ht : allOne ev (b :: tail) = true
    · rw [ite_eq_left ht, ite_eq_left ht, ← mul_sub, signBit_step]
      by_cases ha : ev a = 1
      · simp [ha, ht, pow_succ]
        ring
      · simp [ha]
    · have ht' : allOne ev (b :: tail) = false := Bool.eq_false_iff.mpr ht
      simp [ht']

/-- Integral version of the hyperplane lift formula, Lemma 2.3 at base zero. -/
theorem kernel_difference_zero (ev : V →+ ZMod 2) (a : V) (rest : List V) :
    iteratedDifference (a :: rest) (fun x => if ev x = 0 then 1 else 0) 0 =
      if allOne ev (a :: rest) then -((-2 : ℤ) ^ rest.length) else 0 := by
  simpa [kernelBit, signBit] using kernel_difference_at ev a rest 0

private theorem iteratedDifference_sum {ι : Type*} (s : Finset ι) (f : ι → V → ℤ)
    (directions : List V) (x : V) :
    iteratedDifference directions (fun y => ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, iteratedDifference directions (f i) x := by
  induction directions generalizing x with
  | nil => rfl
  | cons a rest ih =>
    simp only [iteratedDifference, ih, Finset.sum_sub_distrib]

/-- For the binary affine equation functions, take `ev i` to be evaluation at
point `i`. The finite set on the right is the intersection in equation (7.1).
The formula holds even for dependent equation systems. Dividing the integer
identity by the power of two used to define the phase and reducing modulo one
gives the identity in the manuscript. -/
theorem affine_equation_count {ι : Type*} (s : Finset ι) (ev : ι → V →+ ZMod 2)
    (a : V) (rest : List V) :
    iteratedDifference (a :: rest)
      (fun x => ∑ i ∈ s, (if ev i x = 0 then (1 : ℤ) else 0)) 0 =
      -((-2 : ℤ) ^ rest.length) *
        ((s.filter fun i => allOne (ev i) (a :: rest)).card : ℤ) := by
  rw [iteratedDifference_sum]
  simp_rw [kernel_difference_zero]
  simp [Finset.sum_ite, mul_comm]

private theorem iteratedDifference_mul (dirs : List V) (w : ℤ) (P : V → ℤ) (x : V) :
    iteratedDifference dirs (fun y => w * P y) x = w * iteratedDifference dirs P x := by
  induction dirs generalizing x with
  | nil => rfl
  | cons a rest ih => simp only [iteratedDifference, ih, mul_sub]

private theorem iteratedDifference_translate (dirs : List V) (P : V → ℤ) (e x : V) :
    iteratedDifference dirs (fun y => P (y + e)) x = iteratedDifference dirs P (x + e) := by
  induction dirs generalizing x with
  | nil => rfl
  | cons a rest ih => simp only [iteratedDifference, ih, add_right_comm x a e]

/-- Integer difference formula for the signed weight of the one-cell of an
affine equation, at an arbitrary base point. The distinguished equation `e`
evaluates to one at every point. -/
theorem weighted_equation_difference {ι : Type*} (s : Finset ι) (w : ι → ℤ)
    (ev : ι → V →+ ZMod 2) (e : V) (he : ∀ i, ev i e = 1)
    (a : V) (rest : List V) (x : V) :
    iteratedDifference (a :: rest)
        (fun y => ∑ i ∈ s, if ev i y = 1 then w i else 0) x =
      (-2 : ℤ) ^ rest.length * ∑ i ∈ s,
        if allOne (ev i) (a :: rest) then (if ev i x = 0 then w i else -w i) else 0 := by
  have hflip : ∀ b : ZMod 2, b + 1 = 0 ↔ b = 1 := by decide
  have hform (i : ι) : (fun y => if ev i y = 1 then w i else 0) =
      fun y => w i * kernelBit (ev i (y + e)) := by
    funext y
    simp [kernelBit, map_add, he, hflip, mul_ite]
  rw [iteratedDifference_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hform, iteratedDifference_mul, iteratedDifference_translate _ (fun y => kernelBit (ev i y)),
    kernel_difference_at, map_add, he]
  have hbit : ∀ b : ZMod 2, signBit (b+1) = (if b = 0 then 1 else -1) := by decide
  rw [hbit]
  split_ifs <;> ring

end AffineEvenCounts
