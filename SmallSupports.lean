module

public import SmallSupportCubes
public import SmallSupportGeometry
public import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The first two positive binary support weights, using affine cube markers. -/

@[expose] public section
namespace AffineSixteen.SmallSupport

open scoped symmDiff Classical

variable {V : Type*} [AddCommGroup V] [Module Bit V] [Fintype V]

/-- A fiber of a surjective map to r-dimensional binary space. -/
def AffineFiber (r : ℕ) (H : Finset V) : Prop :=
  ∃ (L : V →ₗ[Bit] Point r) (b : Point r), Function.Surjective L ∧
    ∀ x, x ∈ H ↔ L x = b

open scoped Classical in
noncomputable def bitIndicator (S : Finset V) (x : V) : Bit := if x ∈ S then 1 else 0

omit [Fintype V] in
theorem fiber_indicator_degree {r : ℕ} {H : Finset V} (h : AffineFiber r H) :
    HasDegreeLE r (bitIndicator H) := by
  classical
  obtain ⟨L,b,_,hf⟩ := h
  have he : bitIndicator H = fun x => if L x = b then (1 : Bit) else 0 := by
    funext x; simp [bitIndicator, hf]
  rw [he]
  exact degree_fiber_indicator L b

open scoped Classical in
private theorem sum_slice_counts {r : ℕ} (u : Fin r → V) (P : V → Prop) :
    ∑ x : V, (Finset.univ.filter (fun e : Point r => P (x + vertexMap u e))).card =
      2 ^ r * (Finset.univ.filter P).card := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have h (e : Point r) : (∑ x : V, if P (x + vertexMap u e) then 1 else 0 : ℕ) =
      ∑ x : V, if P x then 1 else 0 :=
    Equiv.sum_comp (Equiv.addRight (vertexMap u e)) (fun x => if P x then 1 else 0)
  simp [h, Point, Fintype.card_pi, ZMod.card]

private theorem sum_support_slices {r : ℕ} (u : Fin r → V) (P : V → Bit) :
    ∑ x : V, (supportPoints (fun e => P (x + vertexMap u e))).card =
      2 ^ r * (supportPoints P).card := by
  classical
  convert! sum_slice_counts u (fun x => P x ≠ 0) using 2
  all_goals congr 1; ext z; simp

theorem summedBits {X : Type*} [Fintype X] (f : X → Bit) :
    (∑ i, f i) = ((supportPoints f).card : Bit) := by
  classical
  rw [supportPoints, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : f i = 0
  · simp [hi]
  · simpa [hi] using (show ∀ b : Bit, b ≠ 0 → b = 1 by decide) _ hi

private theorem local_error {r : ℕ} (p : Point r → Bit) (hp : ∑ e, p e = 1) :
    let g := ∑ e, p e • e
    let residual := fun e : Point r => p e - (if e = g then (1 : Bit) else 0)
    (supportPoints residual).card + 2 ≤ 2 * (supportPoints p).card := by
  classical
  let S := supportPoints p
  let g := ∑ e, p e • e
  let R := supportPoints (fun e : Point r => p e - if e = g then (1 : Bit) else 0)
  change R.card + 2 ≤ 2 * S.card
  by_cases hone : S.card = 1
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hone
    have hp' (e : Point r) : p e = if e = a then 1 else 0 := by
      by_cases he : e = a
      · subst e
        have hmem : a ∈ S := by simp [ha]
        have hv := mem_supportPoints.mp hmem
        simpa using (show ∀ v : Bit, v ≠ 0 → v = 1 by decide) _ hv
      · have hmem : e ∉ S := by simp [ha, he]
        simpa [S, he] using hmem
    have hg : g = a := by simp [g, hp', ite_smul]
    have hR : R = ∅ := by
      ext e
      simp [R, hp', hg]
    simp [hR, hone]
  · have hcast : (S.card : Bit) = 1 := (summedBits p).symm.trans hp
    have h0 : S.card ≠ 0 := by intro he; simp [he] at hcast
    have h2 : S.card ≠ 2 := by intro he; rw [he] at hcast; exact (by decide : (2 : Bit) ≠ 1) hcast
    have hh : R ⊆ insert g S := by
      intro e he
      by_cases heq : e = g
      · simp [heq]
      · exact Finset.mem_insert_of_mem (mem_supportPoints.mpr
          (by simpa [R, heq] using he))
    have hh' := (Finset.card_le_card hh).trans (Finset.card_insert_le _ _)
    omega

/-- In every odd r-dimensional cube foliation, the pointwise support is close
to an affine graph. The estimate includes all constants as cardinalities. -/
theorem graph_approximation {r : ℕ} {P : V → Bit} (hdeg : HasDegreeLE r P)
    (u : Fin r → V) (hodd : ∀ x, ∑ e : Point r, P (x + vertexMap u e) = 1) :
    ∃ H : Finset V, AffineFiber r H ∧ 2 ^ r * H.card = Fintype.card V ∧
      (supportPoints (fun x => P x - bitIndicator H x)).card + 2 * H.card ≤
        2 * (supportPoints P).card := by
  classical
  let g := marker u P
  let H := Finset.univ.filter fun x : V => g x = 0
  let L := linearPart g (degree_marker hdeg u)
  have hg (x : V) (b : Point r) : g (x + vertexMap u b) = g x + b := marker_shift hodd x b
  have hzero (x : V) (b : Point r) : g (x + vertexMap u b) = 0 ↔ b = g x := by
    rw [hg, add_eq_zero_iff_eq_neg, neg_bitSpace, eq_comm]
  have hmem (x : V) : x ∈ H ↔ g x = 0 := by simp [H]
  have hflat : AffineFiber r H := by
    refine ⟨L, -g 0, ?_, ?_⟩
    · intro b
      refine ⟨vertexMap u b, ?_⟩
      have h := hg 0 b
      rw [zero_add] at h
      change g _ - g 0 = b
      rw [h]; abel
    · intro x
      change x ∈ H ↔ g x - g 0 = -g 0
      rw [hmem, sub_eq_iff_eq_add, neg_add_cancel]
  have hcnt : 2 ^ r * H.card = Fintype.card V := by
    have hs := sum_slice_counts u (fun x => x ∈ H)
    simp only [hmem, hzero, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
      Finset.card_singleton, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hs
    simpa [H] using hs.symm
  refine ⟨H, hflat, hcnt, ?_⟩
  let R := fun x => P x - bitIndicator H x
  have hloc (x : V) :
      (supportPoints (fun e => R (x + vertexMap u e))).card + 2 ≤
      2 * (supportPoints (fun e => P (x + vertexMap u e))).card := by
    have hb (e : Point r) : bitIndicator H (x + vertexMap u e) =
        if e = g x then (1 : Bit) else 0 := by simp only [bitIndicator, hmem, hzero]
    have he : (fun e => R (x + vertexMap u e)) = fun e : Point r =>
        P (x + vertexMap u e) - if e = g x then 1 else 0 := by
      funext e; rw [show R (x + vertexMap u e) = _ - bitIndicator H (x + vertexMap u e) from rfl, hb]
    rw [he]
    convert! local_error (fun e : Point r => P (x + vertexMap u e)) (hodd x) using 1
  have hall := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun x _ => hloc x
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Finset.mul_sum] at hall
  rw [sum_support_slices u R, sum_support_slices u P] at hall
  change (supportPoints R).card + 2 * H.card ≤ 2 * (supportPoints P).card
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ r) _ (by positivity)
  rw [Nat.mul_add, Nat.mul_left_comm (2 ^ r) 2, hcnt, Nat.mul_left_comm (2 ^ r) 2]
  simpa [Nat.mul_comm (Fintype.card V) 2] using hall

private theorem small_graph {r : ℕ} (hr : 0 < r) {P : V → Bit} (hp : HasDegreeLE r P)
    (hne : ∃ x, P x ≠ 0) (hs : 2^r * (supportPoints P).card < 2 * Fintype.card V) :
    ∃ H : Finset V, AffineFiber r H ∧ 2 ^ r * H.card = Fintype.card V ∧
      (supportPoints (fun x => P x - bitIndicator H x)).card + 2 * H.card ≤
        2 * (supportPoints P).card := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hex : ¬ HasDegreeLE s P := by
    intro hl
    have h := minimumSupport hl hne
    rw [pow_succ] at hs
    nlinarith
  obtain ⟨u, hu⟩ := exists_odd_slices hp hex
  exact graph_approximation hp u hu

omit [Fintype V] in
private theorem residual_degree {r : ℕ} {P : V → Bit} (hp : HasDegreeLE r P)
    {H : Finset V} (hH : AffineFiber r H) :
    HasDegreeLE r (fun x => P x - bitIndicator H x) := by
  simpa only [sub_bitSpace] using degree_add hp (fiber_indicator_degree hH)

omit [AddCommGroup V] [Module Bit V] in
private theorem support_eq_of_residual_zero {P : V → Bit} {H : Finset V}
    (h : ∀ x, P x - bitIndicator H x = 0) : supportPoints P = H := by
  classical
  ext x
  rw [mem_supportPoints, sub_eq_zero.mp (h x)]
  by_cases hx : x ∈ H <;> simp [bitIndicator, hx]

/-- Every nonzero support strictly below three halves of the minimum scale
is itself an affine flat attaining the minimum. -/
theorem first_support_gap {r : ℕ} (hr : 0 < r) {P : V → Bit} (hp : HasDegreeLE r P)
    (hne : ∃ x, P x ≠ 0) (hs : 2 * (2^r * (supportPoints P).card) < 3 * Fintype.card V) :
    AffineFiber r (supportPoints P) ∧ 2^r * (supportPoints P).card = Fintype.card V := by
  obtain ⟨H,hH,hcnt,herr⟩ := small_graph hr hp hne (by omega)
  by_cases hz : ∀ x, P x - bitIndicator H x = 0
  · rw [support_eq_of_residual_zero hz]; exact ⟨hH,hcnt⟩
  · obtain ⟨x,hx⟩ := Classical.not_forall.mp hz
    have hlow := minimumSupport (residual_degree hp hH) ⟨x,hx⟩
    have he := Nat.mul_le_mul_left (2^r) herr
    rw [← hcnt] at hlow hs
    nlinarith

omit [AddCommGroup V] [Module Bit V] in
private theorem residual_symmDiff (P : V → Bit) (H : Finset V) :
    supportPoints P = H ∆ supportPoints (fun x => P x - bitIndicator H x) := by
  classical
  ext x
  simp only [mem_supportPoints, Finset.mem_symmDiff, bitIndicator]
  by_cases hx : x ∈ H
  · simp [hx, sub_eq_zero]; exact (show ∀ a : Bit, a ≠ 0 ↔ a = 1 by decide) _
  · simp [hx]

/-- Below seven quarters of the minimum scale, every support is one minimal
affine flat or the symmetric difference of two minimal affine flats. -/
theorem second_support_structure {r : ℕ} (hr : 0 < r) {P : V → Bit} (hp : HasDegreeLE r P)
    (hne : ∃ x, P x ≠ 0) (hs : 4 * (2^r * (supportPoints P).card) < 7 * Fintype.card V) :
    (AffineFiber r (supportPoints P) ∧ 2^r * (supportPoints P).card = Fintype.card V) ∨
      ∃ H K : Finset V, AffineFiber r H ∧ AffineFiber r K ∧
        2 ^ r * H.card = Fintype.card V ∧ H.card = K.card ∧ supportPoints P = H ∆ K := by
  classical
  obtain ⟨H,hH,hcnt,herr⟩ := small_graph hr hp hne (by omega)
  by_cases hz : ∀ x, P x - bitIndicator H x = 0
  · exact Or.inl (by rw [support_eq_of_residual_zero hz]; exact ⟨hH,hcnt⟩)
  · obtain ⟨x,hx⟩ := Classical.not_forall.mp hz
    let R := fun x => P x - bitIndicator H x
    have hsR : 2 * (2^r * (supportPoints R).card) < 3 * Fintype.card V := by
      change (supportPoints R).card + _ ≤ _ at herr
      have hh := Nat.mul_le_mul_left (2^r) herr
      rw [← hcnt] at hs ⊢
      nlinarith
    obtain ⟨hK,hcK⟩ := first_support_gap hr (residual_degree hp hH) ⟨x,hx⟩ hsR
    exact Or.inr ⟨H, supportPoints R, hH, hK, hcnt,
      Nat.eq_of_mul_eq_mul_left (by positivity) (hcnt.trans hcK.symm), residual_symmDiff P H⟩

/-- Lemma 3.1 of *Affine intersections divisible by four*. Multiplying out
the densities gives an integral statement for every finite binary space. At
the second weight, if zero lies in the support, the ordered triple density
is exactly the square of `2⁻ʳ`. -/
theorem small_support_gap {r : ℕ} (hr : 0 < r) {P : V → Bit} (hp : HasDegreeLE r P)
    (hne : ∃ x, P x ≠ 0) (hs : 4 * (2^r * (supportPoints P).card) < 7 * Fintype.card V) :
    (AffineFiber r (supportPoints P) ∧ 2^r * (supportPoints P).card = Fintype.card V) ∨
      (2 * (2^r * (supportPoints P).card) = 3 * Fintype.card V ∧
        (P 0 ≠ 0 → (2^r)^2 * (Finset.univ.filter (fun z : V × V =>
          P z.1 ≠ 0 ∧ P z.2 ≠ 0 ∧ P (z.1 + z.2) ≠ 0)).card = (Fintype.card V)^2)) := by
  classical
  rcases second_support_structure hr hp hne hs with h | ⟨H,K,hH,hK,hcnt,hsize,hS⟩
  · exact Or.inl h
  obtain ⟨L,b,_,hH⟩ := hH
  obtain ⟨M,c,_,hK⟩ := hK
  have eqH : H = fiber L b := by ext x; rw [hH, mem_fiber]
  have eqK : K = fiber M c := by ext x; rw [hK, mem_fiber]
  let I := H ∩ K
  have hsum := symmDiff_card_relation H K
  rw [← hS, ← hsize] at hsum
  change (supportPoints P).card + 2*I.card = H.card + H.card at hsum
  have hsmall : 4 * (supportPoints P).card < 7 * H.card := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^r)
    simpa only [← hcnt, Nat.mul_left_comm (2^r)] using hs
  obtain ⟨z,hz⟩ := hne
  have hpos := Finset.card_pos.mpr (show (supportPoints P).Nonempty from ⟨z,mem_supportPoints.mpr hz⟩)
  have hI : I.Nonempty := Finset.card_pos.mp (by omega)
  have index : ∃ t : ℕ, H.card = 2^t * I.card := by
    unfold I at *
    rw [eqH,eqK] at hI ⊢
    exact intersection_index L M b c hI
  obtain ⟨t, ht⟩ := index
  have htlt : 2^t < 8 := by
    by_contra! hh
    have h := Nat.mul_le_mul_right I.card hh
    omega
  have ht_le : t ≤ 2 := by
    by_contra! h
    exact (not_le_of_gt htlt) (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  have htcase : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases htcase with rfl | rfl | rfl
  · simp only [pow_zero, one_mul] at ht
    omega
  · simp only [pow_one] at ht
    have he : (supportPoints P).card = H.card := by omega
    apply Or.inl
    apply first_support_gap hr hp ⟨z,hz⟩
    rw [he, hcnt]
    have := Fintype.card_pos (α := V)
    omega
  · norm_num at ht
    have hw : 2 * (supportPoints P).card = 3 * H.card := by omega
    refine Or.inr ⟨?_, ?_⟩
    · rw [← hcnt, Nat.mul_left_comm 2, hw, Nat.mul_left_comm]
    · intro hz₀
      have hmem := mem_supportPoints.mpr hz₀
      rw [hS, Finset.mem_symmDiff] at hmem
      have htrip : tripleCount (supportPoints P) = H.card ^ 2 := by
        rw [hS]
        rcases hmem with ⟨hzH,hzK⟩ | ⟨hzK,hzH⟩
        · have hb : b = 0 := by simpa using ((hH 0).mp hzH).symm
          subst b
          have hc : c ≠ 0 := by intro hc; apply hzK; apply (hK 0).mpr; simp [hc]
          rw [eqH,eqK]
          apply triple_fiber_symmDiff L M c hc
          · simpa only [← eqH, ← eqK] using hI
          · simpa only [← eqH, ← eqK] using hsize
          · simpa only [← eqH, ← eqK] using ht
        · have hc : c = 0 := by simpa using ((hK 0).mp hzK).symm
          subst c
          have hb : b ≠ 0 := by intro hb; apply hzH; apply (hH 0).mpr; simp [hb]
          rw [symmDiff_comm, hsize, eqK,eqH]
          apply triple_fiber_symmDiff M L b hb
          · simpa only [← eqH, ← eqK, Finset.inter_comm K H] using hI
          · simpa only [← eqH, ← eqK] using hsize.symm
          · simpa only [← eqH, ← eqK, Finset.inter_comm K H, ← hsize] using ht
      have he : (Finset.univ.filter (fun z : V × V =>
          P z.1 ≠ 0 ∧ P z.2 ≠ 0 ∧ P (z.1 + z.2) ≠ 0)).card =
            tripleCount (supportPoints P) := by simp [tripleCount]
      rw [he, htrip, ← hcnt, mul_pow]

end AffineSixteen.SmallSupport
