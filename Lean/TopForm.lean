module

public import Polarization
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Binary top forms of circle-valued additive polynomials. The two-torsion
of the circle is identified, additively, with `ZMod 2`. -/

@[expose] public section
namespace AffineEvenCounts.TopForm

abbrev Circle := AddCircle (1 : ℝ)

def twoTorsion : AddSubgroup Circle where
  carrier := {u | u + u = 0}
  zero_mem' := zero_add _
  add_mem' := by intro a b ha hb; change (a+b)+(a+b)=0; change a+a=0 at ha
                 change b+b=0 at hb; rw [show a+b+(a+b) = a+a+(b+b) by abel, ha, hb, zero_add]
  neg_mem' := by intro a ha; change -a + -a = 0; change a+a=0 at ha
                 rw [← neg_add, ha, neg_zero]

theorem torsion_cases {u : Circle} (h : u+u=0) : u=0 ∨ u=half := by
  revert h
  refine QuotientAddGroup.induction_on u fun x h => ?_
  change (x : Circle) + (x : Circle) = 0 at h
  rw [← AddCircle.coe_add, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨z, hz⟩ := h
  simp only [zsmul_eq_mul, mul_one] at hz
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' z
  · left
    apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
    refine ⟨k, ?_⟩
    rw [hk] at hz
    push_cast at hz
    simp only [zsmul_eq_mul, mul_one]
    linarith
  · right
    change (x : Circle) = ((1/2 : ℝ) : Circle)
    apply sub_eq_zero.mp
    rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨k, ?_⟩
    rw [hk] at hz
    push_cast at hz
    simp only [zsmul_eq_mul, mul_one]
    linarith

noncomputable def bit (u : Circle) : ZMod 2 := if u=0 then 0 else 1

@[simp] theorem bit_zero : bit 0 = 0 := by simp [bit]
@[simp] theorem bit_half : bit half = 1 := by simp [bit, half_ne_zero]

theorem bit_add {a b : Circle} (ha : a+a=0) (hb : b+b=0) :
    bit (a+b) = bit a + bit b := by
  rcases torsion_cases ha with rfl | rfl <;> rcases torsion_cases hb with rfl | rfl <;>
    simp [half_add_half, show (1 : ZMod 2)+1=0 by decide]

/-- The additive equivalence used when a half-integral top difference is
regarded as a binary scalar. -/
noncomputable def torsionEquiv : twoTorsion ≃+ ZMod 2 where
  toFun u := bit u
  invFun b := if b=0 then 0 else ⟨half, half_add_half⟩
  left_inv u := by
    apply Subtype.ext
    change (↑(if bit u = 0 then (0 : twoTorsion) else ⟨half, half_add_half⟩) : Circle) = u
    rcases torsion_cases u.property with h | h <;> rw [h] <;> simp
  right_inv b := by
    rcases (show ∀ z : ZMod 2, z=0 ∨ z=1 by decide) b with rfl | rfl <;> simp
  map_add' u v := bit_add u.property v.property

variable {V T : Type*} [AddCommGroup V] [AddCommGroup T]

theorem degree_cubeDiff (ds : List V) {P : V → T} {k : ℕ}
    (h : HasDegreeLE (ds.length+k) P) : HasDegreeLE k (cubeDiff ds P) := by
  induction ds generalizing P with
  | nil => simpa [cubeDiff] using h
  | cons a ds ih =>
    apply ih
    have h' : HasDegreeLE ((ds.length+k)+1) P := by
      simpa only [List.length_cons, Nat.succ_add] using h
    exact h' a

theorem cubeDiff_perm {ds es : List V} (h : ds.Perm es) (P : V → T) :
    cubeDiff ds P = cubeDiff es P := by
  induction h generalizing P with
  | nil => rfl
  | cons a _ ih => exact ih (diff a P)
  | swap a b ds => simp only [cubeDiff, diff_comm a b]
  | trans _ _ h₁ h₂ => exact (h₁ P).trans (h₂ P)

theorem binary_add_self [Module (ZMod 2) V] (a : V) : a+a=0 := by
  calc
    a+a = ((1 : ZMod 2)+1) • a := by simp [add_smul]
    _ = 0 := by rw [show (1 : ZMod 2)+1=0 by decide, zero_smul]

private theorem slope_add {Q : V → T} (h : HasDegreeLE 1 Q) (a b : V) :
    diff (a+b) Q 0 = diff a Q 0 + diff b Q 0 := by
  have hb := h b a
  simp only [diff, zero_add] at hb ⊢
  rw [sub_eq_iff_eq_add.mp hb]
  abel

theorem rooted_first_add (P : V → T) (ds : List V)
    (h : HasDegreeLE (ds.length+1) P) (a b : V) :
    cubeDiff ((a+b)::ds) P 0 = cubeDiff (a::ds) P 0 + cubeDiff (b::ds) P 0 := by
  simp only [cubeDiff, cubeDiff_diff]
  exact slope_add (degree_cubeDiff ds h) a b

theorem top_add_self [Module (ZMod 2) V] (P : V → T) (ds : List V)
    (h : HasDegreeLE (ds.length+1) P) (a : V) :
    cubeDiff (a::ds) P 0 + cubeDiff (a::ds) P 0 = 0 := by
  rw [← rooted_first_add P ds h a a, binary_add_self, cubeDiff, cubeDiff_diff]
  simp [diff]

def rooted {r : ℕ} (P : V → T) (v : Fin r → V) : T := cubeDiff (List.ofFn v) P 0

private theorem rooted_update {m : ℕ} (P : V → T) (v : Fin (m+1) → V)
    (i : Fin (m+1)) (a : V) :
    rooted P (Function.update v i a) =
      cubeDiff (a :: List.ofFn (fun j : Fin m => v (Equiv.swap 0 i j.succ))) P 0 := by
  let σ := Equiv.swap 0 i
  have hs : σ 0 = i := Equiv.swap_apply_left _ _
  have hperm := σ.ofFn_comp_perm (Function.update v i a)
  unfold rooted
  rw [← cubeDiff_perm hperm P, List.ofFn_succ]
  congr 2
  · simp [Function.comp_apply, hs]
  · congr 1
    funext j
    have hj : σ j.succ ≠ i := fun h => (Fin.succ_ne_zero j) (σ.injective (h.trans hs.symm))
    simp [Function.comp_apply, Function.update_of_ne hj, σ]

theorem rooted_update_add {m : ℕ} {P : V → T} (h : HasDegreeLE (m+1) P)
    (v : Fin (m+1) → V) (i : Fin (m+1)) (a b : V) :
    rooted P (Function.update v i (a+b)) =
      rooted P (Function.update v i a) + rooted P (Function.update v i b) := by
  simp only [rooted_update]
  exact rooted_first_add P _ (by simpa) a b

theorem rooted_add_self [Module (ZMod 2) V] {m : ℕ} {P : V → T}
    (h : HasDegreeLE (m+1) P) (v : Fin (m+1) → V) : rooted P v + rooted P v = 0 := by
  unfold rooted
  rw [List.ofFn_succ]
  exact top_add_self P _ (by simpa) _

noncomputable def binaryValue {r : ℕ} (P : V → Circle) (v : Fin r → V) : ZMod 2 :=
  bit (rooted P v)

theorem binary_update_add [Module (ZMod 2) V] {m : ℕ} {P : V → Circle}
    (h : HasDegreeLE (m+1) P) (v : Fin (m+1) → V) (i : Fin (m+1)) (a b : V) :
    binaryValue P (Function.update v i (a+b)) =
      binaryValue P (Function.update v i a) + binaryValue P (Function.update v i b) := by
  unfold binaryValue
  rw [rooted_update_add h, bit_add (rooted_add_self h _) (rooted_add_self h _)]

/-- The binary multilinear top differential in every positive degree. -/
noncomputable def multilinear [Module (ZMod 2) V] {m : ℕ} {P : V → Circle}
    (h : HasDegreeLE (m+1) P) :
    (Fin (m+1) → V) →ₘₗ[ZMod 2] ZMod 2 where
  toFun := binaryValue P
  map_update_add' := by
    intro d
    have hd : d = instDecidableEqFin (m+1) := Subsingleton.elim _ _
    subst d
    exact binary_update_add h
  map_update_smul' := by
    intro d
    have hd : d = instDecidableEqFin (m+1) := Subsingleton.elim _ _
    subst d
    intro v i c a
    have hz := binary_update_add h v i 0 0
    rw [zero_add] at hz
    have hz' : binaryValue P (Function.update v i 0) = 0 := add_eq_left.mp hz.symm
    rcases (show ∀ z : ZMod 2, z=0 ∨ z=1 by decide) c with rfl | rfl
    · simp only [zero_smul, map_zero]
      exact hz'
    · simp

/-- The order of the entries of a top form is immaterial. -/
theorem multilinear_perm [Module (ZMod 2) V] {m : ℕ} {P : V → Circle}
    (h : HasDegreeLE (m+1) P) (σ : Equiv.Perm (Fin (m+1))) (v : Fin (m+1) → V) :
    multilinear h (v ∘ σ) = multilinear h v := by
  change bit (cubeDiff _ P 0) = bit (cubeDiff _ P 0)
  rw [cubeDiff_perm (σ.ofFn_comp_perm v)]

private theorem duplicate_perm {α : Type*} (ds : List α) (h : ¬ ds.Nodup) :
    ∃ a rest, ds.Perm (a::a::rest) := by
  classical
  induction ds with
  | nil => simp at h
  | cons a ds ih =>
    by_cases ha : a ∈ ds
    · exact ⟨a, ds.erase a, (List.perm_cons_erase ha).cons a⟩
    · obtain ⟨b, rest, hp⟩ := ih (fun h' => h (List.nodup_cons.mpr ⟨ha,h'⟩))
      exact ⟨b, a::rest, (hp.cons a).trans
        ((List.Perm.swap b a (b::rest)).trans ((List.Perm.swap b a rest).cons b))⟩

private theorem double_cubeDiff (ds : List V) (P : V → T) :
    cubeDiff ds (fun x => P x + P x) = fun x => cubeDiff ds P x + cubeDiff ds P x :=
  cubeDiff_map (AddMonoidHom.id T + AddMonoidHom.id T) ds P

theorem repeated_zero [Module (ZMod 2) V] (ds : List V) {P : V → T}
    (hd : HasDegreeLE ds.length (fun x => P x + P x)) (a : V) :
    cubeDiff (a::a::ds) P 0 = 0 := by
  let Q := cubeDiff ds P
  have h0 := degree_cubeDiff ds (k := 0) hd
  rw [double_cubeDiff] at h0
  have hh : Q a + Q a = Q 0 + Q 0 := h0 a
  change cubeDiff ds (diff a (diff a P)) 0 = _
  rw [cubeDiff_diff, cubeDiff_diff]
  change diff a (diff a Q) 0 = 0
  simp only [diff, zero_add, binary_add_self]
  calc
    _ = (Q 0 + Q 0) - (Q a + Q a) := by abel
    _ = 0 := by rw [hh, sub_self]

/-- If the doubled degree is at most `r−2`, repeated slots vanish. This is
the alternating binary top form used in the low-rank residual estimates. -/
noncomputable def alternating [Module (ZMod 2) V] {m : ℕ} {P : V → Circle}
    (h : HasDegreeLE (m+2) P) (hd : HasDegreeLE m (fun x => P x + P x)) :
    AlternatingMap (ZMod 2) V (ZMod 2) (Fin (m+2)) where
  toMultilinearMap := multilinear h
  map_eq_zero_of_eq' v i j hv hij := by
    have hdup : ¬ (List.ofFn v).Nodup := fun h' => hij (List.nodup_ofFn.mp h' hv)
    obtain ⟨a, ds, hp⟩ := duplicate_perm _ hdup
    have hlen := hp.length_eq
    simp only [List.length_ofFn, List.length_cons] at hlen
    change bit (cubeDiff (List.ofFn v) P 0) = 0
    rw [cubeDiff_perm hp, repeated_zero ds (by simpa [show ds.length=m by omega] using hd),
      bit_zero]

theorem alternating_apply [Module (ZMod 2) V] {m : ℕ} {P : V → Circle}
    (h : HasDegreeLE (m+2) P) (hd : HasDegreeLE m (fun x => P x + P x))
    (v : Fin (m+2) → V) :
    alternating h hd v = bit (cubeDiff (List.ofFn v) P 0) := rfl

/-- Fixing the first argument is the top differential of the ordinary derivative. -/
theorem multilinear_cons [Module (ZMod 2) V] {m : ℕ} {P : V → Circle}
    (h : HasDegreeLE (m+2) P) (a : V) (v : Fin (m+1) → V) :
    multilinear h (Fin.cons a v) = multilinear (h a) v := by
  change bit (cubeDiff (List.ofFn (Fin.cons a v)) P 0) = _
  rw [List.ofFn_cons]
  rfl

/-- Fixing the first argument also represents the normalized derivative used
in Theorem 5.1; positive-order differences discard the subtracted constant. -/
theorem multilinear_cons_normalized [Module (ZMod 2) V] {m : ℕ} {P : V → Circle}
    (h : HasDegreeLE (m+2) P) (a : V) (v : Fin (m+1) → V) :
    multilinear h (Fin.cons a v) = multilinear ((h a).sub_const (P a)) v := by
  rw [multilinear_cons]
  change bit (cubeDiff (List.ofFn v) (diff a P) 0) =
    bit (cubeDiff (List.ofFn v) (fun x => diff a P x - P a) 0)
  rw [List.ofFn_succ, cubeDiff_sub_const]

@[simp] theorem bit_eq_zero_iff {u : Circle} : bit u = 0 ↔ u = 0 := by
  by_cases hu : u = 0 <;> simp [bit, hu]

/-- A top form vanishes exactly when the original phase has smaller degree. -/
theorem multilinear_eq_zero_iff [Module (ZMod 2) V] {m : ℕ} {P : V → Circle}
    (hp : HasDegreeLE (m+1) P) : multilinear hp = 0 ↔ HasDegreeLE m P := by
  constructor
  · intro hz
    apply hasDegreeLE_iff_cubeDiff.mpr
    intro ds hlen x
    let v := fun i : Fin (m+1) => ds.get (Fin.cast hlen.symm i)
    have hv : List.ofFn v = ds :=
      (List.ofFn_congr hlen ds.get).symm.trans (List.ofFn_get ds)
    have hx := congrArg (fun F : (Fin (m+1) → V) →ₘₗ[ZMod 2] ZMod 2 => F v) hz
    change bit (cubeDiff (List.ofFn v) P 0) = 0 at hx
    rw [hv, bit_eq_zero_iff] at hx
    have hconstant : HasDegreeLE 0 (cubeDiff ds P) :=
      degree_cubeDiff ds (by simpa [hlen] using hp)
    exact (hconstant x).trans hx
  · intro hl
    ext v
    change bit (cubeDiff (List.ofFn _) P 0) = 0
    apply bit_eq_zero_iff.mpr
    exact hasDegreeLE_iff_cubeDiff.mp hl _ (by simp) _

theorem alternating_eq_zero_iff [Module (ZMod 2) V] {m : ℕ} {P : V → Circle}
    (hp : HasDegreeLE (m+2) P) (hd : HasDegreeLE m (fun x => P x + P x)) :
    alternating hp hd = 0 ↔ HasDegreeLE (m+1) P := by
  rw [← multilinear_eq_zero_iff hp]
  constructor
  · intro h
    exact congrArg AlternatingMap.toMultilinearMap h
  · intro h
    ext v
    exact congrArg (fun F : (Fin (m+2) → V) →ₘₗ[ZMod 2] ZMod 2 => F _) h

/-- Contraction is the alternating form of the derivative. -/
theorem alternating_curryLeft [Module (ZMod 2) V] {m : ℕ} {P : V → Circle}
    (hp : HasDegreeLE (m+3) P) (hd : HasDegreeLE (m+1) (fun x => P x + P x)) (a : V)
    (hda : HasDegreeLE m (fun x => diff a P x + diff a P x)) :
    (alternating hp hd).curryLeft a = alternating (hp a) hda := by
  ext v
  exact multilinear_cons hp a _

/-- The distinguished direction of a complementary phase is in the radical
of its alternating top form. -/
theorem complementary_curryLeft_zero [Module (ZMod 2) V] {m : ℕ} {P : V → Circle}
    (hp : HasDegreeLE (m+2) P) (hd : HasDegreeLE m (fun x => P x + P x)) {e : V}
    (he : ∀ y, P (y+e) = P e - P y) : (alternating hp hd).curryLeft e = 0 := by
  let D := fun y => P y + P y
  have hdiff : diff e P = fun y => -(D y - P e) := by
    funext y
    simp only [diff, D, he]
    abel
  have hD : HasDegreeLE m (fun y => -(D y - P e)) := by
    apply hasDegreeLE_iff_cubeDiff.mpr
    intro ds hlen x
    have hm := cubeDiff_map (-(AddMonoidHom.id Circle)) ds
      (fun y => D y - P e)
    have hc := hasDegreeLE_iff_cubeDiff.mp (hd.sub_const (P e)) ds hlen x
    simpa using (congrFun hm x).trans (show -(cubeDiff ds (fun y => D y - P e) x) = 0 by
      rw [hc, neg_zero])
  have hz := (multilinear_eq_zero_iff (hp e)).mpr (hdiff ▸ hD)
  ext v
  rw [AlternatingMap.curryLeft_apply_apply]
  change multilinear hp (Fin.cons e _) = 0
  rw [multilinear_cons, hz]
  rfl

end AffineEvenCounts.TopForm
