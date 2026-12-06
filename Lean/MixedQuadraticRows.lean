module

public import CubicSimple

/-! A basic five-dimensional slice bounds the common-cubic correlation.
On a selector row the three factors are quadratic. The product of the
biases on distinct rows is bounded by the square of the largest Walsh
coefficient of the shared four-dimensional quadratic. -/

@[expose] public section
namespace AffineEvenCounts.MixedQuadraticRows
open scoped BigOperators Classical
open CubicRows CubicEight ClassicalPhases
local notation "𝔽" => ZMod 2
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]

/-- The Walsh coefficients of q, including affine changes of sign. -/
def Flat (q : W → 𝔽) : Prop :=
  ∀ l : W → 𝔽, HasDegreeLE 1 l → |bias (fun x => q x+l x)| ≤ 1/4

private theorem char_abs (b : 𝔽) : |Walsh.sign b|=1 := by
  rcases (show ∀ b : 𝔽, b=0 ∨ b=1 by decide) b with rfl|rfl <;> simp [Walsh.sign]

theorem flat_mixed (q f g h : W → 𝔽) (hq : Flat q) (hf : HasDegreeLE 1 (fun x => f x+q x))
    (hg : HasDegreeLE 1 (fun x => g x+q x)) (hh : HasDegreeLE 1 h) :
    |correlation f g h| ≤ 1/16 := by
  let l := SmallSupport.linearPart h hh
  have hlin (x : W) : h x=l x+h 0 := (sub_add_cancel _ _).symm
  let A := fun x => f x+l x
  let B := fun y => g y+l y
  have hA : |bias A| ≤ 1/4 := by
    have ht := hq (fun x => (f x+q x)+l x) (hf.add (ClassicalCubic.degree_linear l))
    have he (x : W) : q x+(f x+q x+l x)=A x := by
      rw [show q x+(f x+q x+l x) = (f x+l x)+(q x+q x) by abel,
        TopForm.binary_add_self,add_zero]
    simpa only [he] using ht
  have hB : |bias B| ≤ 1/4 := by
    have ht := hq (fun x => (g x+q x)+l x) (hg.add (ClassicalCubic.degree_linear l))
    have he (x : W) : q x+(g x+q x+l x)=B x := by
      rw [show q x+(g x+q x+l x) = (g x+l x)+(q x+q x) by abel,TopForm.binary_add_self,add_zero]
    simpa only [he] using ht
  have hval : correlation f g h = Walsh.sign (h 0)*(bias A*bias B) := by
    have he (x y : W) : f x+g y+h (x+y) = h 0+(A x+B y) := by
      rw [hlin (x+y),map_add]; dsimp [A,B]; abel
    unfold correlation
    simp_rw [he,Walsh.sign_add (h 0),Walsh.sign_add (A _), ← Finset.mul_expect,
      ← Finset.expect_mul]
    rfl
  rw [hval,abs_mul,char_abs,one_mul,abs_mul]
  exact (mul_le_mul hA hB (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

omit [Module 𝔽 W] [Fintype W] in
private theorem translated {f g q : W → 𝔽} (hf : HasDegreeLE 2 g)
    (hfg : HasDegreeLE 1 (fun x => f x+g x+q x)) (b : W) :
    HasDegreeLE 1 (fun x => f x+g (x+b)+q x) := by
  have h := hfg.add (hf b)
  convert h using 1
  funext x; simp only [diff]; abel

omit [Module 𝔽 W] [Fintype W] in
private theorem row_difference (F : 𝔽 → W → 𝔽) (q : W → 𝔽) (hF : ∀ i, HasDegreeLE 2 (F i))
    (h : HasDegreeLE 1 (fun x => F 0 x+F 1 x+q x)) {i j : 𝔽} (b : W) :
    HasDegreeLE 1 (fun x => F i x+F j (x+b)+(if i=j then 0 else q x)) := by
  apply translated (hF j)
  by_cases hij : i=j
  · subst j
    simpa only [ite_true,TopForm.binary_add_self,add_zero] using (HasDegreeLE.const (V := W) (0:𝔽) 1)
  · have cc (a : 𝔽) : a=0 ∨ a=1 := (show ∀ z : 𝔽, z=0 ∨ z=1 by decide) a
    simp only [ite_eq_right hij]
    rcases cc i with rfl|rfl <;> rcases cc j with rfl|rfl
    · exact (hij rfl).elim
    · exact h
    · simpa only [add_comm (F 1 _) (F 0 _)] using h
    · exact (hij rfl).elim

private theorem shift_product {U : Type*} [AddCommGroup U] [Module 𝔽 U] [Fintype U]
    (P Q : U → 𝔽) : bias P*bias Q = 𝔼 a, bias (fun x => P x+Q (x+a)) := by
  unfold bias
  simp_rw [Walsh.sign_add]
  rw [Finset.expect_comm]
  have he (x : U) : (𝔼 a, Walsh.sign (Q (x+a))) = 𝔼 a, Walsh.sign (Q a) :=
    Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  simp_rw [← Finset.mul_expect,he,← Finset.expect_mul]

omit [Module 𝔽 W] in
private theorem small_average {U : Type*} [Fintype U] [Nonempty U] (f : U → ℚ) (c : ℚ)
    (h : ∀ x, |f x|≤c) : |𝔼 x,f x| ≤ c := by
  rw [abs_le]
  constructor
  · simpa only [Fintype.expect_const] using
      Finset.expect_le_expect (s := Finset.univ) (fun x _ => (abs_le.mp (h x)).1)
  · simpa only [Fintype.expect_const] using
      Finset.expect_le_expect (s := Finset.univ) (fun x _ => (abs_le.mp (h x)).2)

/-- On two different selector rows the corresponding signed correlations
have product of absolute value at most 1/16. -/
theorem row_product (F G H : 𝔽 → W → 𝔽) (q : W → 𝔽) (hq : Flat q)
    (hf : ∀ i, HasDegreeLE 2 (F i)) (hg : ∀ i, HasDegreeLE 2 (G i)) (hh : ∀ i, HasDegreeLE 2 (H i))
    (hF : HasDegreeLE 1 (fun x => F 0 x+F 1 x+q x)) (hG : HasDegreeLE 1 (fun x => G 0 x+G 1 x+q x))
    (hH : HasDegreeLE 1 (fun x => H 0 x+H 1 x+q x)) (u v : B) (huv : u≠v) :
    |correlation (F u.1) (G u.2) (H (u.1+u.2))*correlation (F v.1) (G v.2) (H (v.1+v.2))| ≤ 1/16 := by
  let R := fun (j : B) (p : W×W) => F j.1 p.1+G j.2 p.2+H (j.1+j.2) (p.1+p.2)
  change |correlation _ _ _ * correlation _ _ _| ≤ _
  rw [CommonCubic.correlation_pair, CommonCubic.correlation_pair]
  change |bias (R u)*bias (R v)| ≤ _
  rw [shift_product]
  apply small_average
  intro a
  let f := fun x => F u.1 x+F v.1 (x+a.1)
  let g := fun y => G u.2 y+G v.2 (y+a.2)
  let h := fun z => H (u.1+u.2) z+H (v.1+v.2) (z+(a.1+a.2))
  have he : bias (fun x => R u x+R v (x+a)) = correlation f g h := by
    rw [CommonCubic.correlation_pair]
    unfold bias
    apply Finset.expect_congr rfl
    intro x _
    apply congrArg Walsh.sign
    change (_+_+_)+(_+_+H _ ((x.1+a.1)+(x.2+a.2))) = _
    rw [show (x.1+a.1)+(x.2+a.2)=(x.1+x.2)+(a.1+a.2) by abel]
    dsimp [f,g,h,R]; abel
  rw [he]
  have df := row_difference F q hf hF (i := u.1) (j := v.1) a.1
  have dg := row_difference G q hg hG (i := u.2) (j := v.2) a.2
  have dh := row_difference H q hh hH (i := u.1+u.2) (j := v.1+v.2) (a.1+a.2)
  by_cases hx : u.1=v.1
  · have hy : u.2≠v.2 := fun h => huv (Prod.ext hx h)
    have hz : u.1+u.2≠v.1+v.2 := hx ▸ fun e => hy (add_left_cancel e)
    rw [corr_cycle f g h]
    exact flat_mixed q g h f hq (by simpa only [hy,ite_false] using dg)
      (by simpa only [hz,ite_false] using dh) (by simpa only [ite_eq_left hx,add_zero] using df)
  · by_cases hy : u.2=v.2
    · have hz : u.1+u.2≠v.1+v.2 := hy ▸ fun e => hx (add_right_cancel e)
      rw [← corr_cycle h f g]
      exact flat_mixed q h f g hq (by simpa only [hz,ite_false] using dh)
        (by simpa only [hx,ite_false] using df) (by simpa only [ite_eq_left hy,add_zero] using dg)
    · have hz := (show ∀ i j k l : 𝔽, i≠k → j≠l → i+j=k+l by decide) _ _ _ _ hx hy
      exact flat_mixed q f g h hq (by simpa only [hx,ite_false] using df)
        (by simpa only [hy,ite_false] using dg) (by simpa only [ite_eq_left hz,add_zero] using dh)

private theorem four_numbers (R : B → ℚ) (hmax : ∀ u, |R u|≤1)
    (hp : ∀ u v, u≠v → |R u*R v| ≤ 1/16) : |𝔼 u,R u| ≤ 19/64 := by
  classical
  obtain ⟨u,_,hU⟩ := Finset.exists_max_image (Finset.univ : Finset B) (fun u => |R u|) Finset.univ_nonempty
  let m := |R u|
  have hM (v : B) : |R v| ≤ m := hU v (Finset.mem_univ _)
  have hcap : m≤1 := hmax u
  by_cases hm : m≤1/4
  · exact (small_average R (1/4) (fun v => (hM v).trans hm)).trans (by norm_num)
  have hm' : 0<m := by linarith
  have hv (v : B) (h : v≠u) : |R v| ≤ 1/(16*m) := by
    have h' := hp v u h
    rw [abs_mul] at h'
    apply (le_div_iff₀ (by positivity)).mpr
    change |R v| * m≤1/16 at h'
    linarith
  have hsum : ∑ v : B, |R v| ≤ m+3*(1/(16*m)) := by
    rw [← Finset.sum_erase_add (Finset.univ : Finset B) _ (Finset.mem_univ u)]
    have hh := Finset.sum_le_sum (s := Finset.univ.erase u)
      (fun v h => hv v (Finset.ne_of_mem_erase h))
    have hc : (Finset.univ.erase u).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u),Finset.card_univ]
      simp [B,Fintype.card_prod,ZMod.card]
    rw [Finset.sum_const,hc,nsmul_eq_mul] at hh
    dsimp [m] at hh ⊢
    linarith
  have hnum : m+3*(1/(16*m)) ≤ 19/16 := by
    apply (mul_le_mul_iff_of_pos_right hm').mp
    have he : (m+3*(1/(16*m)))*m=m^2+3/16 := by field_simp
    rw [he]
    nlinarith [mul_nonneg (sub_nonneg.mpr hcap) (show 0 ≤ m-3/16 by linarith)]
  rw [Fintype.expect_eq_sum_div_card,abs_div,show Fintype.card B=4 by simp [B,Fintype.card_prod,ZMod.card]]
  rw [show |((4:ℕ):ℚ)|=4 by norm_num]
  apply (div_le_iff₀ (by norm_num)).mpr
  linarith [(Finset.abs_sum_le_sum_abs R (Finset.univ : Finset B)).trans (hsum.trans hnum)]

private theorem prodMean {X Y : Type*} [Fintype X] [Fintype Y] (P : X×Y → ℚ) :
    (𝔼 z,P z) = 𝔼 x, 𝔼 y,P (x,y) := by rw [← Finset.univ_product_univ,Finset.expect_product]

theorem basic_mixed (F G H : 𝔽 → W → 𝔽) (q : W → 𝔽) (hq : Flat q)
    (hf : ∀ i, HasDegreeLE 2 (F i)) (hg : ∀ i, HasDegreeLE 2 (G i)) (hh : ∀ i, HasDegreeLE 2 (H i))
    (hF : HasDegreeLE 1 (fun x => F 0 x+F 1 x+q x)) (hG : HasDegreeLE 1 (fun x => G 0 x+G 1 x+q x))
    (hH : HasDegreeLE 1 (fun x => H 0 x+H 1 x+q x)) :
    |correlation (fun w : 𝔽×W => F w.1 w.2) (fun w => G w.1 w.2) (fun w => H w.1 w.2)| ≤ 19/64 := by
  let R := fun v : B => correlation (F v.1) (G v.2) (H (v.1+v.2))
  have he : correlation (fun w : 𝔽×W => F w.1 w.2) (fun w => G w.1 w.2) (fun w => H w.1 w.2) =
      𝔼 v : B,R v := by
    unfold correlation
    rw [prodMean (X := 𝔽) (Y := 𝔽)]
    simp_rw [prodMean (X := 𝔽) (Y := W)]
    apply Finset.expect_congr rfl; intro i _
    rw [Finset.expect_comm]; rfl
  rw [he]
  apply four_numbers
  · intro u
    unfold R
    rw [CommonCubic.correlation_pair]
    apply small_average
    intro x
    rw [char_abs]
  · exact row_product F G H q hq hf hg hh hF hG hH

end AffineEvenCounts.MixedQuadraticRows
