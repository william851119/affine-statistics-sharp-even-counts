module

public import Polarization
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Additive-degree calculus over a binary coordinate space. The order of
each finite-difference coefficient controls the degree of its dyadic lift. -/

@[expose] public section

namespace AffineEvenCounts

variable {V T : Type*} [AddCommGroup V] [AddCommGroup T]

theorem HasDegreeLE.const (c : T) (r : ℕ) : HasDegreeLE r (fun _ : V => c) := by
  induction r generalizing c with
  | zero => exact fun _ => rfl
  | succ r ih =>
    intro a
    have he : diff a (fun _ : V => c) = fun _ => 0 := by funext x; simp [diff]
    rw [he]
    exact ih 0

theorem HasDegreeLE.add {r : ℕ} {P Q : V → T} (hp : HasDegreeLE r P) (hq : HasDegreeLE r Q) :
    HasDegreeLE r (fun x => P x + Q x) := by
  induction r generalizing P Q with
  | zero => exact fun x => congrArg₂ (· + ·) (hp x) (hq x)
  | succ r ih =>
    intro a
    have h : diff a (fun x => P x + Q x) = fun x => diff a P x + diff a Q x := by
      funext x; simp only [diff]; abel
    rw [h]
    exact ih (hp a) (hq a)

theorem HasDegreeLE.sub {r : ℕ} {P Q : V → T} (hp : HasDegreeLE r P) (hq : HasDegreeLE r Q) :
    HasDegreeLE r (fun x => P x - Q x) := by
  induction r generalizing P Q with
  | zero => exact fun x => congrArg₂ (· - ·) (hp x) (hq x)
  | succ r ih =>
    intro a
    have h : diff a (fun x => P x - Q x) = fun x => diff a P x - diff a Q x := by
      funext x; simp only [diff]; abel
    rw [h]
    exact ih (hp a) (hq a)

theorem HasDegreeLE.translate {r : ℕ} {P : V → T} (hp : HasDegreeLE r P) (b : V) :
    HasDegreeLE r (fun x => P (x+b)) := by
  induction r generalizing P with
  | zero => exact fun x => (hp _).trans (hp _).symm
  | succ r ih =>
    intro a
    have h : diff a (fun x => P (x+b)) = fun x => diff a P (x+b) := by
      funext x; simp only [diff, add_right_comm x a b]
    rw [h]
    exact ih (hp a)

theorem HasDegreeLE.succ {r : ℕ} {P : V → T} (hp : HasDegreeLE r P) : HasDegreeLE (r+1) P := by
  induction r generalizing P with
  | zero =>
    intro a x
    change P (x+a) - P x = P (0+a) - P 0
    rw [hp (x+a), hp x, hp (0+a)]
  | succ r ih => exact fun a => ih (hp a)

theorem HasDegreeLE.mono {r s : ℕ} {P : V → T} (hp : HasDegreeLE r P) (hrs : r ≤ s) :
    HasDegreeLE s P := by
  induction hrs with
  | refl => exact hp
  | step _ ih => exact ih.succ

theorem cubeDiff_degree {r : ℕ} {P : V → T} (hp : HasDegreeLE r P)
    (dirs : List V) (hlen : dirs.length ≤ r) : HasDegreeLE (r-dirs.length) (cubeDiff dirs P) := by
  induction dirs generalizing r P with
  | nil => simpa [cubeDiff] using hp
  | cons a ds ih =>
    cases r with
    | zero => simp at hlen
    | succ r =>
      simpa only [List.length_cons, Nat.succ_sub_succ, cubeDiff] using
        ih (hp a) (by simpa using hlen)

/-- A derivative in a repeated direction is minus twice the previous
derivative. -/
theorem diff_twice (binary : ∀ a : V, a+a=0) (a : V) (P : V → T) (x : V) :
    diff a (diff a P) x = -(diff a P x + diff a P x) := by
  simp only [diff, add_assoc, binary a, add_zero]
  abel

theorem diff_torsion (binary : ∀ a : V, a+a=0) {r : ℕ} {P : V → T}
    (hp : HasDegreeLE r P) (a x : V) : (2^r : ℕ) • diff a P x = 0 := by
  induction r generalizing P with
  | zero => simp [diff, hp (x+a), hp x]
  | succ r ih =>
    have h := ih (hp a)
    rw [diff_twice binary, smul_neg, neg_eq_zero] at h
    rw [Nat.pow_succ, mul_smul, two_nsmul]
    exact h

/-- Equation (2.3) of the short upper-bound proof. -/
theorem cubeDiff_torsion (binary : ∀ a : V, a+a=0) {r : ℕ} {P : V → T}
    (hp : HasDegreeLE r P) (a : V) (ds : List V) (hlen : ds.length ≤ r) (x : V) :
    (2^(r-ds.length) : ℕ) • cubeDiff (a :: ds) P x = 0 := by
  rw [cubeDiff, cubeDiff_diff]
  exact diff_torsion binary (cubeDiff_degree hp ds hlen) a x

theorem HasDegreeLE.compHom {W : Type*} [AddCommGroup W] {r : ℕ} {P : V → T}
    (hp : HasDegreeLE r P) (g : W →+ V) : HasDegreeLE r (fun x => P (g x)) := by
  induction r generalizing P with
  | zero => intro x; simpa using hp (g x)
  | succ r ih =>
    intro a
    have he : diff a (fun x => P (g x)) = fun x => diff (g a) P (g x) := by
      funext x; simp [diff]
    rw [he]
    exact ih (hp (g a))

/-- Extend a function on a binary hyperplane by zero on the zero slice and
place it on the one slice. -/
def oneSlice (P : V → T) (x : ZMod 2 × V) : T := if x.1 = 0 then 0 else P x.2

private theorem bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  exact (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) b

private theorem oneSlice_tail_diff (P : V → T) (a : V) :
    diff (0,a) (oneSlice P) = oneSlice (diff a P) := by
  funext x
  rcases x with ⟨b,v⟩
  rcases bit_cases b with rfl | rfl <;> simp [diff, oneSlice]

private theorem oneSlice_head_diff (P : V → T) :
    diff ((1,0) : ZMod 2 × V) (oneSlice P) =
      fun x => P x.2 - oneSlice (fun y => P y + P y) x := by
  have h11 : (1+1 : ZMod 2) = 0 := by decide
  funext ⟨b,x⟩
  rcases bit_cases b with rfl | rfl <;> simp [diff, oneSlice, h11]

private theorem diff_add_dir (P : V → T) (a b : V) :
    diff (a+b) P = fun x => diff a P (x+b) + diff b P x := by
  funext x
  simp only [diff, add_comm a b, add_assoc]
  abel

/-- Extending by zero across one binary coordinate raises degree by at most
one, provided the constant coefficient has the indicated dyadic order. -/
theorem oneSlice_degree (binary : ∀ a : V, a+a=0) {r : ℕ} {P : V → T}
    (hp : HasDegreeLE r P) (h0 : (2^(r+1) : ℕ) • P 0 = 0) :
    HasDegreeLE (r+1) (oneSlice P) := by
  induction r generalizing P with
  | zero =>
    have ht : P 0 + P 0 = 0 := by simpa [two_nsmul] using h0
    have hn : -(P 0) = P 0 := neg_eq_of_add_eq_zero_left ht
    have hc (x : V) : P x = P 0 := hp x
    have h11 : (1+1 : ZMod 2) = 0 := by decide
    rintro ⟨a,w⟩ ⟨b,x⟩
    rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
      simp [oneSlice, diff, hc, hn, h11]
  | succ r ih =>
    rintro ⟨b,w⟩
    have htail : HasDegreeLE (r+1) (diff (0,w) (oneSlice P)) := by
      rw [oneSlice_tail_diff]
      exact ih (hp w) (diff_torsion binary hp w 0)
    rcases bit_cases b with rfl | rfl
    · exact htail
    · have hzero : (2^(r+1) : ℕ) • (P 0 + P 0) = 0 := by
        rwa [Nat.pow_succ (2 : ℕ) (r+1), mul_smul, two_nsmul] at h0
      have hd := ih (hp.double binary) hzero
      have hhead : HasDegreeLE (r+1) (diff ((1,0) : ZMod 2 × V) (oneSlice P)) := by
        rw [oneSlice_head_diff]
        exact (hp.compHom (AddMonoidHom.snd (ZMod 2) V)).sub hd
      have hw : ((1,w) : ZMod 2 × V) = (1,0) + (0,w) := by simp
      rw [hw, diff_add_dir]
      exact (hhead.translate (0,w)).add htail

private theorem circle_has_half (z : AddCircle (1 : ℝ)) : ∃ w, w+w = z := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective z
  refine ⟨((v/2 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
  rw [← AddCircle.coe_add, add_halves]

private def consEquiv (n : ℕ) :
    ZMod 2 × (Fin n → ZMod 2) ≃+ (Fin (n+1) → ZMod 2) where
  toEquiv := Fin.consEquiv (fun _ => ZMod 2)
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem coord_binary {n : ℕ} (x : Fin n → ZMod 2) : x+x=0 := by
  funext i
  exact (show ∀ t : ZMod 2, t+t=0 by decide) (x i)

/-- Halving a circle-valued polynomial on a finite binary space costs at most
one degree. Splitting along a coordinate also controls the order of the
constant coefficient of the derivative on the zero slice. -/
theorem exists_half_polynomial (n t : ℕ) (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ))
    (hp : HasDegreeLE t P) :
    ∃ R, HasDegreeLE (t+1) R ∧ ∀ x, R x + R x = P x := by
  induction n generalizing t with
  | zero =>
    obtain ⟨w, hw⟩ := circle_has_half (P 0)
    exact ⟨fun _ => w, HasDegreeLE.const _ _, fun x => by rw [Subsingleton.elim x 0, hw]⟩
  | succ n ih =>
    cases t with
    | zero =>
      obtain ⟨w, hw⟩ := circle_has_half (P 0)
      exact ⟨fun _ => w, HasDegreeLE.const _ _, fun x => hw.trans (hp x).symm⟩
    | succ t =>
      let e := consEquiv n
      let P' := fun x => P (e x)
      let head : ZMod 2 × (Fin n → ZMod 2) := (1,0)
      have hp' : HasDegreeLE (t+1) P' := hp.compHom e.toAddMonoidHom
      let inc := AddMonoidHom.inr (ZMod 2) (Fin n → ZMod 2)
      let P0 := fun x => P' (inc x)
      let P1 := fun x => diff head P' (inc x)
      have hP0 : HasDegreeLE (t+1) P0 := hp'.compHom inc
      have hP1 : HasDegreeLE t P1 := (hp' head).compHom inc
      obtain ⟨R0, deg0, double0⟩ := ih (t+1) P0 hP0
      obtain ⟨R1, deg1, double1⟩ := ih t P1 hP1
      have hbinary (x : ZMod 2 × (Fin n → ZMod 2)) : x+x=0 := by
        apply Prod.ext
        · exact (show ∀ b : ZMod 2, b+b=0 by decide) x.1
        · exact coord_binary x.2
      have horder : (2^(t+1+1) : ℕ) • R1 0 = 0 := by
        rw [Nat.pow_succ, mul_smul, two_nsmul, double1]
        exact diff_torsion hbinary hp' head (inc 0)
      let R := fun x : ZMod 2 × (Fin n → ZMod 2) => R0 x.2 + oneSlice R1 x
      have degR : HasDegreeLE (t+1+1) R :=
        (deg0.compHom (AddMonoidHom.snd (ZMod 2) (Fin n → ZMod 2))).add
          (oneSlice_degree coord_binary deg1 horder)
      have doubleR (x : ZMod 2 × (Fin n → ZMod 2)) : R x + R x = P' x := by
        rcases x with ⟨b,x⟩
        rcases bit_cases b with rfl | rfl
        · simpa [R, oneSlice, P0, inc] using double0 x
        · calc
            R (1,x) + R (1,x) = (R0 x + R0 x) + (R1 x + R1 x) := by
              simp only [R, oneSlice, one_ne_zero, ite_false]
              abel
            _ = P' (1,x) := by
              rw [double0, double1]
              change P' (0,x) + (P' ((0,x) + (1,0)) - P' (0,x)) = _
              simp
      exact ⟨fun x => R (e.symm x), degR.compHom e.symm.toAddMonoidHom,
        fun x => by simpa [P'] using doubleR (e.symm x)⟩

/-- Separation into a two-torsion polynomial and a residual of one degree
above that of the double, equation (2.2) of the short proof. -/
theorem split_double {n r t : ℕ} (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ))
    (hp : HasDegreeLE r P) (hdouble : HasDegreeLE t (fun x => P x + P x))
    (hle : t+1 ≤ r) (hzero : P 0 = 0) :
    ∃ C Q, HasDegreeLE r C ∧ HasDegreeLE (t+1) Q ∧ C 0 = 0 ∧ Q 0 = 0 ∧
      (∀ x, C x + C x = 0) ∧ ∀ x, P x = C x + Q x := by
  obtain ⟨R, hR, hval⟩ := exists_half_polynomial n t (fun x => P x + P x) hdouble
  let Q := fun x => R x - R 0
  have hQ : HasDegreeLE (t+1) Q := hR.sub_const _
  have hQ0 : Q 0 = 0 := sub_self _
  have hR0 : R 0 + R 0 = 0 := by simpa [hzero] using hval 0
  refine ⟨fun x => P x - Q x, Q, hp.sub (hQ.mono hle), hQ,
    by simp [hzero, hQ0], hQ0, ?_, fun x => (sub_add_cancel (P x) (Q x)).symm⟩
  intro x
  change (P x - (R x - R 0)) + (P x - (R x - R 0)) = 0
  calc
    _ = (P x + P x) - (R x + R x) + (R 0 + R 0) := by abel
    _ = 0 := by rw [hR0, hval]; simp

/-- Coordinate-free splitting along the double, including affine-equation
spaces and hyperplanes within those spaces. -/
theorem split_double_on_space [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    {r t : ℕ} (P : V → AddCircle (1 : ℝ)) (hp : HasDegreeLE r P)
    (hdouble : HasDegreeLE t (fun x => P x + P x)) (hle : t+1 ≤ r) (hzero : P 0 = 0) :
    ∃ C Q, HasDegreeLE r C ∧ HasDegreeLE (t+1) Q ∧ C 0 = 0 ∧ Q 0 = 0 ∧
      (∀ x, C x + C x = 0) ∧ ∀ x, P x = C x + Q x := by
  let e := (Module.finBasis (ZMod 2) V).equivFun.toAddEquiv
  obtain ⟨C,Q,hC,hQ,hC0,hQ0,h2,h⟩ :=
    split_double (fun x => P (e.symm x)) (hp.compHom e.symm.toAddMonoidHom)
      (hdouble.compHom e.symm.toAddMonoidHom) hle (by simpa using hzero)
  exact ⟨fun x => C (e x), fun x => Q (e x), hC.compHom e.toAddMonoidHom,
    hQ.compHom e.toAddMonoidHom, by simpa using hC0, by simpa using hQ0,
    fun x => h2 (e x), fun x => by simpa using h (e x)⟩

end AffineEvenCounts
