module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-!
# The minimum support bound

A nonzero function of additive degree at most `r` is nonzero on at least a
`2^(-r)` fraction of its domain. The counting proof of Lemma D.3 works for
every finite abelian domain and every abelian group of values.
-/

@[expose] public section

namespace AffineEvenCounts

variable {V T : Type*} [AddCommGroup V] [AddCommGroup T]

/-- Forward difference in direction `a`. -/
def diff (a : V) (P : V → T) (x : V) : T := P (x + a) - P x

/-- Degree at most zero means constant. Each additional degree allows one
more forward difference before a constant function is reached. -/
def HasDegreeLE : ℕ → (V → T) → Prop
  | 0, P => ∀ x, P x = P 0
  | r + 1, P => ∀ a, HasDegreeLE r (diff a P)

/-- Doubling the values of a polynomial on a binary group lowers its
additive degree by one, equation (2.6). -/
theorem HasDegreeLE.double {r : ℕ} {P : V → T} (h : HasDegreeLE (r + 1) P)
    (hbin : ∀ a : V, a + a = 0) : HasDegreeLE r (fun x => P x + P x) := by
  induction r generalizing P with
  | zero =>
    intro x
    have hx := h x x
    change P (x + x) - P x = P (0 + x) - P 0 at hx
    rw [hbin, zero_add] at hx
    calc
      P x + P x = (P x - P 0) + (P 0 + P x) := by abel
      _ = (P 0 - P x) + (P 0 + P x) := by rw [← hx]
      _ = P 0 + P 0 := by abel
  | succ r ih =>
    intro a
    have heq : diff a (fun x => P x + P x) = fun x => diff a P x + diff a P x := by
      funext x
      simp only [diff]
      abel
    rw [heq]
    exact ih (h a)

variable [Fintype V]

/-- The points on which a function takes a nonzero value. -/
noncomputable def supportPoints (P : V → T) : Finset V := by
  classical exact Finset.univ.filter (fun x => P x ≠ 0)

omit [AddCommGroup V] in
@[simp] theorem mem_supportPoints {P : V → T} {x : V} :
    x ∈ supportPoints P ↔ P x ≠ 0 := by
  classical simp [supportPoints]

private theorem diff_support_card_le (a : V) (P : V → T) :
    (supportPoints (diff a P)).card ≤ 2 * (supportPoints P).card := by
  classical
  let S := supportPoints P
  let tr : V ↪ V := ⟨fun x => x - a, fun _ _ h => sub_left_inj.mp h⟩
  have hsub : supportPoints (diff a P) ⊆ S ∪ S.map tr := by
    intro x hx
    have hn := (mem_supportPoints (P := diff a P)).mp hx
    change P (x + a) - P x ≠ 0 at hn
    by_cases h : P x = 0
    · apply Finset.mem_union_right
      apply Finset.mem_map.mpr
      refine ⟨x + a, mem_supportPoints.mpr ?_, ?_⟩
      · intro e
        exact hn (by rw [e, h, sub_self])
      · exact add_sub_cancel_right x a
    · exact Finset.mem_union_left _ (mem_supportPoints.mpr h)
  calc
    _ ≤ (S ∪ S.map tr).card := Finset.card_le_card hsub
    _ ≤ S.card + (S.map tr).card := Finset.card_union_le _ _
    _ = _ := by simp [S, Nat.two_mul]

private theorem full_of_constant {P : V → T} (hne : ∃ x, P x ≠ 0)
    (hc : ∀ x, P x = P 0) : supportPoints P = Finset.univ := by
  obtain ⟨z, hz⟩ := hne
  have h0 : P 0 ≠ 0 := by rwa [hc z] at hz
  ext x
  simp [hc x, h0]

/-- Every nonzero function of additive degree at most `r` has support
density at least `2⁻ʳ`. Stated in integers to avoid division. -/
theorem minimumSupport {r : ℕ} {P : V → T} (hdeg : HasDegreeLE r P)
    (hne : ∃ x, P x ≠ 0) :
    Fintype.card V ≤ 2 ^ r * (supportPoints P).card := by
  classical
  induction r generalizing P with
  | zero => simp [full_of_constant hne hdeg]
  | succ r ih =>
    by_cases hc : ∀ x, P x = P 0
    · rw [full_of_constant hne hc, Finset.card_univ]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    · obtain ⟨a, ha⟩ := Classical.not_forall.mp hc
      have hn : diff a P 0 ≠ 0 := by simpa [diff] using sub_ne_zero.mpr ha
      have h := ih (hdeg a) ⟨0, hn⟩
      calc
        Fintype.card V ≤ 2 ^ r * (supportPoints (diff a P)).card := h
        _ ≤ 2 ^ r * (2 * (supportPoints P).card) :=
          Nat.mul_le_mul_left _ (diff_support_card_le a P)
        _ = 2 ^ (r + 1) * (supportPoints P).card := by rw [Nat.pow_succ, Nat.mul_assoc]

omit [Fintype V] in
/-- Subtracting a constant preserves an additive degree bound. -/
theorem HasDegreeLE.sub_const {r : ℕ} {P : V → T} (h : HasDegreeLE r P) (b : T) :
    HasDegreeLE r (fun x => P x - b) := by
  cases r with
  | zero =>
    intro x
    exact congrArg (· - b) (h x)
  | succ r =>
    intro a
    have eqdiff : diff a (fun x => P x - b) = diff a P := by
      funext x
      change (P (x + a) - b) - (P x - b) = P (x + a) - P x
      abel
    rw [eqdiff]
    exact h a

open scoped Classical in
/-- Equation (2.9), in exact counts. At least a `2⁻ʳ` fraction of directions
miss every prescribed nonzero value of the first difference at the origin.
In the manuscript the prescribed value is the class of one half in ℝ/ℤ. -/
theorem firstDifference_misses {r : ℕ} {P : V → T} (hdeg : HasDegreeLE r P)
    {target : T} (ht : target ≠ 0) :
    Fintype.card V ≤ 2 ^ r *
      (Finset.univ.filter (fun a : V => diff a P 0 ≠ target)).card := by
  classical
  let Q : V → T := fun x => P x - (P 0 + target)
  have hdegQ : HasDegreeLE r Q := hdeg.sub_const _
  have hne : Q 0 ≠ 0 := by simpa [Q] using ht
  have hs : supportPoints Q = Finset.univ.filter (fun a : V => diff a P 0 ≠ target) := by
    ext a
    simp only [mem_supportPoints, Finset.mem_filter, Finset.mem_univ, true_and, Q, diff, zero_add]
    simp only [ne_eq, sub_eq_iff_eq_add, add_comm target, zero_add]
  simpa only [hs] using minimumSupport hdegQ ⟨0, hne⟩

end AffineEvenCounts
