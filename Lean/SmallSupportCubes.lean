module

public import Polarization
public import AffineModel
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! The affine selector used in the small-weight gap: an odd slice of a binary
polynomial has a distinguished point given by the sum of its support points. -/

@[expose] public section
namespace AffineEvenCounts.SmallSupport

abbrev Bit := ZMod 2

variable {V W T : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup T]

theorem degree_const (r : ℕ) (k : T) : HasDegreeLE r (fun _ : V => k) := by
  induction r generalizing k with
  | zero => intro x; rfl
  | succ r ih =>
    intro a
    change HasDegreeLE r (fun _ : V => k - k)
    simpa only [sub_self] using ih (0 : T)

theorem degree_add {r : ℕ} {P Q : V → T} (hp : HasDegreeLE r P) (hq : HasDegreeLE r Q) :
    HasDegreeLE r (fun x => P x + Q x) := by
  induction r generalizing P Q with
  | zero => intro x; exact congrArg₂ (· + ·) (hp x) (hq x)
  | succ r ih =>
    intro a
    have he : diff a (fun x => P x + Q x) = fun x => diff a P x + diff a Q x := by
      funext x; simp only [diff]; abel
    rw [he]; exact ih (hp a) (hq a)

theorem degree_translate {r : ℕ} {P : V → T} (hp : HasDegreeLE r P) (a : V) :
    HasDegreeLE r (fun x => P (x + a)) := by
  induction r generalizing P with
  | zero => intro x; exact (hp _).trans (hp _).symm
  | succ r ih =>
    intro b
    have he : diff b (fun x => P (x + a)) = fun x => diff b P (x + a) := by
      funext x; simp only [diff, add_right_comm x b a]
    rw [he]; exact ih (hp b)

theorem degree_map {r : ℕ} {P : V → T} (hp : HasDegreeLE r P) (f : T →+ W) :
    HasDegreeLE r (fun x => f (P x)) := by
  apply hasDegreeLE_iff_cubeDiff.mpr
  intro dirs hlen x
  simp only [cubeDiff_map, hasDegreeLE_iff_cubeDiff.mp hp _ hlen x, map_zero]

theorem degree_cubes {r : ℕ} {P : V → T} (dirs : List V) (hp : HasDegreeLE (r + dirs.length) P) :
    HasDegreeLE r (cubeDiff dirs P) := by
  induction dirs generalizing P with
  | nil => exact hp
  | cons a ds ih => exact ih (hp a)

theorem degree_comp {r : ℕ} {P : V → T} (hp : HasDegreeLE r P) (f : W →+ V) :
    HasDegreeLE r (fun x => P (f x)) := by
  induction r generalizing P with
  | zero => intro x; simpa only [map_zero] using hp (f x)
  | succ r ih =>
    intro a
    have he : diff a (fun x => P (f x)) = fun x => diff (f a) P (f x) := by
      funext x; simp [diff]
    rw [he]; exact ih (hp (f a))

/-- Multiplying an order-r scalar phase by the identity coordinate gives an
order-(r+1) vector-valued phase. The identity also holds after adding an offset. -/
theorem degree_smul_id [Module Bit V] {r : ℕ} {P : V → Bit} (hp : HasDegreeLE r P) :
    HasDegreeLE (r+1) (fun x => P x • x) := by
  induction r generalizing P with
  | zero =>
    intro a x
    change P (x + a) • (x + a) - P x • x = P (0 + a) • (0 + a) - P 0 • 0
    rw [zero_add, hp (x+a), hp x, hp a, smul_add, smul_zero]
    abel
  | succ r ih =>
    intro a
    have he : diff a (fun x => P x • x) = fun x => diff a P x • x + P (x+a) • a := by
      funext x
      simp only [diff, smul_add, sub_smul]; abel
    rw [he]
    apply degree_add (ih (hp a))
    exact degree_map (degree_translate hp a) (LinearMap.toSpanSingleton Bit V a).toAddMonoidHom

theorem neg_bitSpace [Module Bit W] (w : W) : -w = w := by
  calc
    -w = (-1 : Bit) • w := (neg_one_smul _ _).symm
    _ = w := by rw [show (-1 : Bit) = 1 by decide, one_smul]

theorem sub_bitSpace [Module Bit W] (u w : W) : u - w = u + w := by
  rw [sub_eq_add_neg, neg_bitSpace]

private theorem sum_bits {M : Type*} [AddCommMonoid M] (f : Bit → M) :
    ∑ b, f b = f 0 + f 1 := by
  exact Fin.sum_univ_two f

/-- Labeled binary cube vertices written as a linear map of the labels. -/
def vertexMap [Module Bit V] {r : ℕ} (u : Fin r → V) : Point r →ₗ[Bit] V :=
  Fintype.linearCombination Bit u

theorem cube_sum [Module Bit V] [Module Bit W] {r : ℕ} (u : Fin r → V)
    (P : V → W) (x : V) :
    cubeDiff (List.ofFn u) P x = ∑ e : Point r, P (x + vertexMap u e) := by
  induction r generalizing x P with
  | zero => simp [vertexMap, Fintype.linearCombination_apply, Point, cubeDiff]
  | succ r ih =>
    let t : Fin r → V := Fin.tail u
    let e := Fin.consEquiv (fun _ : Fin (r+1) => Bit)
    have split (b : Bit) (z : Point r) :
        vertexMap u (e (b,z)) = b • u 0 + vertexMap t z := by
      simp [vertexMap, Fintype.linearCombination_apply, Fin.sum_univ_succ, e, t, Fin.tail]
    have hs : (∑ z : Point (r+1), P (x + vertexMap u z)) =
        ∑ p : Bit × Point r, P (x + vertexMap u (e p)) := (e.sum_comp _).symm
    rw [hs, Fintype.sum_prod_type, sum_bits]
    simp only [split, zero_smul, zero_add, one_smul]
    rw [List.ofFn_succ, cubeDiff, ih]
    change (∑ e : Point r, diff (u 0) P (x + vertexMap t e)) = _
    simp only [diff, sub_bitSpace, Finset.sum_add_distrib]
    simp [add_left_comm, add_comm]

/-- The support-point sum in label coordinates of a translated cube. -/
def marker [Module Bit V] {r : ℕ} (u : Fin r → V) (P : V → Bit) (x : V) : Point r :=
  ∑ e : Point r, P (x + vertexMap u e) • e

private theorem vertex_label [Module Bit V] {r : ℕ} (u : Fin r → V) (e : Point r) :
    vertexMap (fun i => (u i, Pi.single i (1 : Bit))) e = (vertexMap u e, e) := by
  classical
  ext j
  · simp [vertexMap, Fintype.linearCombination_apply, Prod.fst_sum]
  · simp [vertexMap, Fintype.linearCombination_apply, Prod.snd_sum, Finset.sum_apply,
      Pi.single_apply]

/-- The marker is affine because it is the r-fold difference of a phase of
degree at most r+1. Appending label coordinates avoids choosing a complement. -/
theorem degree_marker [Module Bit V] {r : ℕ} {P : V → Bit} (hp : HasDegreeLE r P)
    (u : Fin r → V) : HasDegreeLE 1 (marker u P) := by
  let Q : V × Point r → Bit := fun p => P p.1
  let f : V × Point r → Point r := fun p => Q p • p.2
  let incl : V →ₗ[Bit] V × Point r := LinearMap.inl _ _ _
  let dirs := List.ofFn (fun i => (u i, Pi.single i (1 : Bit)))
  have hq : HasDegreeLE r Q := degree_comp hp (LinearMap.fst Bit V (Point r)).toAddMonoidHom
  have hf : HasDegreeLE (r+1) f := degree_map (degree_smul_id hq)
    (LinearMap.snd Bit V (Point r)).toAddMonoidHom
  have hc := degree_cubes (r := 1) dirs (by simpa [dirs, Nat.add_comm] using hf)
  have hpre := degree_comp hc incl.toAddMonoidHom
  have he : (fun x => cubeDiff dirs f (incl x)) = marker u P := by
    funext x; rw [show dirs = List.ofFn (fun i => (u i, Pi.single i (1 : Bit))) from rfl, cube_sum]
    simp [vertex_label, incl, f, Q, marker]
  rwa [← he]

theorem marker_shift [Module Bit V] {r : ℕ} {P : V → Bit} {u : Fin r → V}
    (hodd : ∀ x, ∑ e : Point r, P (x + vertexMap u e) = 1) (x : V) (b : Point r) :
    marker u P (x + vertexMap u b) = marker u P x + b := by
  classical
  have hbb : b + b = 0 := by simpa only [neg_bitSpace b] using neg_add_cancel b
  calc
    _ = ∑ e : Point r, P (x + vertexMap u (e + b)) • ((e + b) + b) := by
      unfold marker
      apply Finset.sum_congr rfl
      intro e _
      rw [add_assoc e, hbb, add_zero, map_add]
      rw [add_right_comm x, add_assoc]
    _ = ∑ e : Point r, P (x + vertexMap u e) • (e + b) := by
      exact Equiv.sum_comp (Equiv.addRight b) (fun e => P (x + vertexMap u e) • (e + b))
    _ = _ := by rw [marker]; simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
                  hodd, one_smul]

/-- A degree-one map of binary vector spaces, with its value at zero removed. -/
def linearPart [Module Bit V] [Module Bit W] (g : V → W) (hg : HasDegreeLE 1 g) : V →ₗ[Bit] W where
  toFun x := g x - g 0
  map_add' x y := by
    have h := hg y x
    change g (x + y) - g x = g (0 + y) - g 0 at h
    rw [zero_add] at h
    have he : g (x+y) = (g y - g 0) + g x := sub_eq_iff_eq_add.mp h
    rw [he]; abel
  map_smul' a x := by
    have hb : ∀ t : Bit, t = 0 ∨ t = 1 := by decide
    rcases hb a with rfl | rfl <;> simp

/-- Exact degree supplies a cube with odd intersection in every translated slice. -/
theorem exists_odd_slices [Module Bit V] {r : ℕ} {P : V → Bit}
    (hp : HasDegreeLE (r+1) P) (hex : ¬ HasDegreeLE r P) :
    ∃ u : Fin (r+1) → V, ∀ x, ∑ e : Point (r+1), P (x + vertexMap u e) = 1 := by
  classical
  rw [hasDegreeLE_iff_cubeDiff] at hex
  push Not at hex
  obtain ⟨dirs, hlen, x, hx⟩ := hex
  let u : Fin (r+1) → V := fun i => dirs.get (i.cast hlen.symm)
  have he : List.ofFn u = dirs := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hi'; simp only [List.getElem_ofFn]; rfl
  have hconst : HasDegreeLE 0 (cubeDiff dirs P) :=
    degree_cubes dirs (by simpa only [hlen, Nat.zero_add] using hp)
  refine ⟨u, fun y => ?_⟩
  rw [← cube_sum, he, hconst y, ← hconst x]
  exact (show ∀ b : Bit, b ≠ 0 → b = 1 by decide) _ hx

theorem degree_raise {r : ℕ} {P : V → T} (hp : HasDegreeLE r P) : HasDegreeLE (r+1) P := by
  induction r generalizing P with
  | zero =>
    intro a x
    change P (x+a) - P x = P (0+a) - P 0
    rw [hp (x+a), hp x, hp (0+a)]
  | succ r ih => exact fun a => ih (hp a)

private theorem degree_mul_linear_add [Module Bit V] {r : ℕ} {P : V → Bit}
    (hp : HasDegreeLE r P) (L : V →ₗ[Bit] Bit) (a : Bit) :
    HasDegreeLE (r+1) (fun x => P x * (L x + a)) := by
  have h₁ : HasDegreeLE (r+1) (fun x => P x * L x) := by
    have h := degree_map (degree_smul_id hp) L.toAddMonoidHom
    simpa only [LinearMap.toAddMonoidHom_coe, map_smul, smul_eq_mul] using h
  have h₂ : HasDegreeLE r (fun x => P x * a) :=
    degree_map hp (LinearMap.toSpanSingleton Bit Bit a).toAddMonoidHom
  simpa only [mul_add] using degree_add h₁ (degree_raise h₂)

private theorem degree_prod_bits [Module Bit V] {ι : Type*} (s : Finset ι)
    (L : ι → V →ₗ[Bit] Bit) (b : ι → Bit) :
    HasDegreeLE s.card (fun x => ∏ i ∈ s, (L i x + b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using degree_const (V := V) 0 (1 : Bit)
  | insert a s ha ih =>
    simpa only [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, mul_comm] using
      degree_mul_linear_add ih (L a) (b a)

/-- The indicator of an affine fiber of r binary linear equations has
degree at most r, also when the equations are dependent. -/
theorem degree_fiber_indicator [Module Bit V] {r : ℕ} (L : V →ₗ[Bit] Point r) (b : Point r) :
    HasDegreeLE r (fun x => if L x = b then (1 : Bit) else 0) := by
  classical
  let l (i : Fin r) := (LinearMap.proj (R := Bit) (φ := fun _ : Fin r => Bit) i).comp L
  have hbit : ∀ a b : Bit, a + (1 - b) = if a = b then 1 else 0 := by decide
  have he (x : V) : (∏ i : Fin r, (l i x + (1-b i))) = if L x = b then 1 else 0 := by
    change (∏ i : Fin r, (L x i + (1 - b i))) = _
    simp_rw [hbit]
    by_cases h : L x = b
    · simp [h]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      simp only [h, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simpa only [he, Finset.card_univ, Fintype.card_fin] using
    degree_prod_bits (Finset.univ : Finset (Fin r)) l (fun i => 1 - b i)

end AffineEvenCounts.SmallSupport
