module

public import ValuationOneSmallRank
public import ValuationOneContractionRank
public import RowEstimates
public import RankOneRows
public import PurePowerLift
public import ClassicalCubic

/-! The rank-one branch of the nonclassical cubic estimate, Lemma A.5. -/

@[expose] public section
namespace AffineEvenCounts.ValuationOne.Cubic
open ClassicalPhases HyperplaneLift HyperplaneRows Residuals RankDomination SmallRank
open scoped Classical
local notation "𝔽" => ZMod 2
local notation "𝕋" => AddCircle (1 : ℝ)
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

noncomputable def success (f : V → 𝔽) (v : Fin 2 → V) : Bool := decide (successes f v)
noncomputable def row (X : V →ₗ[𝔽] 𝔽) : (Fin 2 → V) → Bool := ones (rowForm X 2)

omit [Module 𝔽 V] in
private theorem success_mass [Fintype V] (f : V → 𝔽) : mass (success f) = booleanProbability 2 f := by
  simp only [mass_eq_uniformFraction,success,decide_eq_true_eq,booleanProbability]

private theorem row_iff (X : V →ₗ[𝔽] 𝔽) (v : Fin 2 → V) : row X v=true ↔ tag X v=1 := by
  simp only [row,ones,decide_eq_true_eq,rowForm_one_iff]
  exact funext_iff.symm

private theorem row_identity [Fintype V] (X : V →ₗ[𝔽] 𝔽) {u : V} (hu : X u=1) (f : V → 𝔽) :
    3 * mass (joint (success f) (row X)) =
      booleanProbability 2 f - booleanProbability 2 (fun t : X.ker => f t.val)/4 := by
  have h := clipped_joint_identity (c := 2) X hu f (1 : Point 2) one_ne_zero
  simp only [mass_eq_uniformFraction,joint,Bool.and_eq_true,row_iff,success,decide_eq_true_eq]
  norm_num only [show (2:ℚ)^2=4 by norm_num,show (4:ℚ)-1=3 by norm_num,and_comm] at h
  exact h

private theorem kernel_fraction [Fintype V] (S : V →ₗ[𝔽] 𝔽) (hS : S≠0)
    (p : (Fin 2 → V) → Prop) :
    uniformFraction (fun v => (∀ i, S (v i)=0) ∧ p v) =
      uniformFraction (fun v : Fin 2 → S.ker => p (fun i => ↑(v i)))/4 := by
  let e : {v : Fin 2 → V // (∀ i, S (v i)=0) ∧ p v} ≃ {v : Fin 2 → S.ker // p (fun i => ↑(v i))} :=
    { toFun := fun v => ⟨fun i => ⟨v.val i,v.property.1 i⟩,v.property.2⟩
      invFun := fun v => ⟨fun i => v.val i,(fun i => (v.val i).property),v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsur : Function.Surjective S := surjective_of_ne_zero_of_finrank_eq_one (K := 𝔽) (by simp) hS
  have hK := RankDomination.uniform_image S hsur (fun x => x=0)
  rw [uniformFraction_subtype,uniformFraction_subtype] at hK
  change (Nat.card S.ker : ℚ)/Fintype.card V = _ at hK
  simp only [Nat.card_eq_fintype_card,Fintype.card_unique,ZMod.card,Nat.cast_one,Nat.cast_ofNat] at hK
  have hVN : (0 : ℚ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hKN : (0 : ℚ) < Fintype.card S.ker := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : (Fintype.card V : ℚ) = 2*Fintype.card S.ker := by
    rw [div_eq_iff hVN.ne'] at hK; linarith
  rw [uniformFraction_subtype,uniformFraction_subtype,Nat.card_congr e]
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,hcard]
  ring

private theorem triple_upper [Fintype V] (X L : V →ₗ[𝔽] 𝔽) (hpair : Function.Surjective (X.prod L))
    (f : V → 𝔽) :
    12 * mass (joint (joint (success f) (row L)) (row X)) ≤
      booleanProbability 2 (fun t : (X+L).ker => f t.val) := by
  let S := X+L
  obtain ⟨s,hs⟩ := hpair (1,0)
  obtain ⟨u,hu⟩ := hpair (1,1)
  have hsX : X s = 1 := congrArg Prod.fst hs
  have hsL : L s = 0 := congrArg Prod.snd hs
  have huX : X u = 1 := congrArg Prod.fst hu
  have huL : L u = 1 := congrArg Prod.snd hu
  have hSn : S ≠ 0 := by intro h; have hs' := LinearMap.congr_fun h s; simp [S,hsX,hsL] at hs'
  let X' := X.comp S.ker.subtype
  let u' : S.ker := ⟨u,by simp [S,LinearMap.mem_ker,huX,huL,show (1:𝔽)+1=0 by decide]⟩
  let fg (t : S.ker) := f t.val
  let p (v : Fin 2 → V) := successes f v ∧ ∀ i, X (v i)=1
  have hevent : mass (joint (joint (success f) (row L)) (row X)) =
      uniformFraction (fun v => (∀ i, S (v i)=0) ∧ p v) := by
    simp only [mass_eq_uniformFraction,joint,Bool.and_eq_true,success,decide_eq_true_eq,row,ones,rowForm_one_iff]
    congr 1
    funext v
    apply propext
    constructor
    · rintro ⟨⟨hf,hl⟩,hx⟩
      exact ⟨fun i => by simp [S,hx i,hl i,show (1:𝔽)+1=0 by decide],hf,hx⟩
    · rintro ⟨hs',hf,hx⟩
      refine ⟨⟨hf,fun i => ?_⟩,hx⟩
      have hi := hs' i
      change X _+L _=0 at hi
      rw [hx i] at hi
      rcases (show ∀ z : 𝔽, z=0 ∨ z=1 by decide) (L (v i)) with h|h
      · simp [h] at hi
      · exact h
  have hrest : uniformFraction (fun v : Fin 2 → S.ker => p (fun i => ↑(v i))) =
      mass (joint (success fg) (row X')) := by
    simp only [mass_eq_uniformFraction,joint,Bool.and_eq_true,success,decide_eq_true_eq,row,ones,rowForm_one_iff]
    congr 1
  rw [hevent,kernel_fraction S hSn p,hrest]
  have hi := row_identity X' (u := u') huX fg
  have hnn : 0 ≤ booleanProbability 2 (fun t : X'.ker => fg t.val) := by
    unfold booleanProbability uniformFraction; positivity
  linarith

private theorem clip_toggle_identity {Ω : Type*} [Fintype Ω] (A X L : Ω → Bool) :
    mass (clip (symDiff A L) X) = mass A - mass (joint A X) - 2*mass (joint A L) +
      2*mass (joint (joint A L) X) + mass L - mass (joint L X) := by
  have hj : joint (symDiff A L) X = symDiff (joint A X) (joint L X) := by
    funext v; cases ha : A v <;> cases hx : X v <;> cases hl : L v <;> simp [joint,symDiff,ha,hx,hl]
  have hj' : joint (joint A X) (joint L X) = joint (joint A L) X := by
    funext v; simp [joint,Bool.and_assoc,Bool.and_left_comm]
  rw [clip_mass,hj,symDiff_mass,symDiff_mass,hj']
  ring

private theorem classical_bound [Fintype V] (f : V → 𝔽) (hf : HasDegreeLE 3 f) :
    booleanProbability 2 f ≤ 21/32 := ClassicalCubic.binary_two_le hf

private theorem classical_clipped [Fintype V] (X : V →ₗ[𝔽] 𝔽) {e : V} (hX : X e=1)
    (f : V → 𝔽) (hf : HasDegreeLE 3 f) :
    mass (clip (success f) (row X)) ≤ 63/128 := by
  rw [clip_mass,success_mass]
  have h := row_identity X hX f
  have hb := classical_bound f hf
  have hk := classical_bound (fun t : X.ker => f t.val) (hf.compHom X.ker.subtype.toAddMonoidHom)
  linarith

/-- The independent-row case in Appendix A.5. Each surviving positive
coefficient is bounded by the sharp classical cubic probability on a kernel. -/
theorem independent_clipped [Fintype V] (X L : V →ₗ[𝔽] 𝔽) (hpair : Function.Surjective (X.prod L))
    (f : V → 𝔽) (hf : HasDegreeLE 3 f) :
    mass (clip (symDiff (success f) (row L)) (row X)) ≤ 59/128 := by
  obtain ⟨u,hu⟩ := hpair (1,1)
  have hx : X u=1 := congrArg Prod.fst hu
  have hl : L u=1 := congrArg Prod.snd hu
  have hLn : L≠0 := by intro h; simp [h] at hl
  have hpair' : Function.Surjective (L.prod X) := by
    rintro ⟨a,b⟩
    obtain ⟨v,hv⟩ := hpair (b,a)
    exact ⟨v,Prod.ext (congrArg Prod.snd hv) (congrArg Prod.fst hv)⟩
  have hJL := row_identity L hl f
  have hJX := row_identity X hx f
  have hJLX := triple_upper X L hpair f
  have hk (K : Submodule 𝔽 V) : booleanProbability 2 (fun t : K => f t.val) ≤ 21/32 :=
    classical_bound _ (hf.compHom K.subtype.toAddMonoidHom)
  have hML : mass (row L) = 1/4 := by unfold row; rw [row_mass L hLn 2]; norm_num [dyadic]
  have hMX : mass (joint (row L) (row X)) = 1/16 := by
    unfold row; rw [joint_row_mass L X hpair' 2]
    norm_num [dyadic]
  rw [clip_toggle_identity,success_mass,hML,hMX]
  linarith [hk L.ker,hk X.ker,hk (X+L).ker]

private theorem dual_surj (L : V →ₗ[𝔽] 𝔽) (hL : L≠0) : Function.Surjective L :=
  surjective_of_ne_zero_of_finrank_eq_one (K := 𝔽) (by simp) hL

private theorem binary : ∀ a : 𝔽, a=0 ∨ a=1 := by decide

private theorem separates (X L : V →ₗ[𝔽] 𝔽) (hX : X ≠ 0) (hL : L ≠ 0) (hne : X≠L) :
    ∃ u, X u=1 ∧ L u=0 := by
  obtain ⟨e,he⟩ := dual_surj L hL 1
  by_contra! h
  have hz (v : V) (hv : L v=0) : X v=0 := (binary _).resolve_right (fun h' => h v h' hv)
  have hscale (v : V) : X v=L v*X e := by
    have hh := hz (v - L v • e) (by simp [he])
    simpa [sub_eq_zero] using hh
  rcases binary (X e) with he0 | he1
  · apply hX; ext v; simp [hscale v,he0]
  · apply hne; ext v; simp [hscale v,he1]

theorem independent_pair (X L : V →ₗ[𝔽] 𝔽) (hX : X ≠ 0) (hL : L ≠ 0) (hne : X≠L) :
    Function.Surjective (X.prod L) := by
  obtain ⟨u,hxu,hlu⟩ := separates X L hX hL hne
  obtain ⟨v,hlv,hxv⟩ := separates L X hL hX hne.symm
  rintro ⟨a,b⟩
  refine ⟨a • u + b • v,?_⟩
  simp [hxu,hlu,hlv,hxv]

theorem split_linear_double {Q : V → 𝕋} (hQ : HasDegreeLE 3 Q) (h0 : Q 0=0)
    (hd : HasDegreeLE 1 (fun x => Q x+Q x)) :
    ∃ (L : V →ₗ[𝔽] 𝔽) (C : V → 𝕋), HasDegreeLE 3 C ∧ (∀ x, C x+C x=0) ∧
      ∀ x, Q x = C x + lift L.toAddMonoidHom 2 x := by
  let D := fun x => Q x+Q x
  have hz : D 0=0 := by simp [D,h0]
  have hadd (x y : V) : D (x+y)=D x+D y := by
    have h := hd y x
    change D (x+y)-D x = D (0+y)-D 0 at h
    rw [zero_add,hz,sub_zero] at h
    simpa [add_comm] using sub_eq_iff_eq_add.mp h
  have ht (x : V) : D x+D x=0 := by rw [← hadd,TopForm.binary_add_self,hz]
  let L : V →ₗ[𝔽] 𝔽 :=
    { toFun := fun x => TopForm.bit (D x)
      map_add' := fun x y => (congrArg TopForm.bit (hadd x y)).trans (TopForm.bit_add (ht x) (ht y))
      map_smul' := by intro a x; rcases binary a with rfl|rfl <;> simp [hz] }
  have hL (x : V) : lift L.toAddMonoidHom 1 x = D x := by
    change dyadicPhase 1 (if TopForm.bit (D x)=1 then 1 else 0) = D x
    rcases TopForm.torsion_cases (ht x) with h | h <;> rw [h]
    · simp
    · simp only [TopForm.bit_half,ite_true]
      norm_num [dyadicPhase,half]
  let C := fun x => Q x-lift L.toAddMonoidHom 2 x
  have hU : HasDegreeLE 3 (lift L.toAddMonoidHom 2) := by
    by_cases hn : L=0
    · have hzero : lift L.toAddMonoidHom 2 = fun _ => 0 := by funext x; simp [lift,hn]
      rw [hzero]; exact HasDegreeLE.const _ _
    · obtain ⟨e,he⟩ := dual_surj L hn 1
      exact (lift_degree L.toAddMonoidHom (e:=e) he 2).succ
  refine ⟨L,C,hQ.sub hU,fun x => ?_,fun x => (sub_add_cancel (Q x) _).symm⟩
  change (Q x-_)+(Q x-_)=0
  have hD : Q x+Q x = lift L.toAddMonoidHom 2 x + lift L.toAddMonoidHom 2 x :=
    (hL x).symm.trans (double_lift L.toAddMonoidHom 1 x).symm
  calc
    _ = (Q x+Q x) - (lift L.toAddMonoidHom 2 x + lift L.toAddMonoidHom 2 x) := by abel
    _ = 0 := sub_eq_zero.mpr hD

theorem toggled_binary {C : V → 𝕋} (h₂ : ∀ x, C x+C x=0) (L : V →ₗ[𝔽] 𝔽) :
    hit 2 (fun x => C x+lift L.toAddMonoidHom 2 x) = symDiff (success (binaryPhase C)) (row L) := by
  by_cases hn : L=0
  · subst L
    have hl (x : V) : lift (0 : V →ₗ[𝔽] 𝔽).toAddMonoidHom 2 x=0 := by simp [lift]
    funext v
    have hz : row (0 : V →ₗ[𝔽] 𝔽) v=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact zero_ne_one (congrFun ((row_iff _ v).mp h) (0 : Fin 2))
    simp only [hl,add_zero,hit,symDiff,success,hz,Bool.xor_false]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    exact circle_cube_eq_half_iff h₂ (List.ofFn v) 0
  · obtain ⟨e,he⟩ := dual_surj L hn 1
    funext v
    let f := binaryPhase C
    have h := RankOneRows.toggle_pointwise (d:=1) L he C
      (fun u => (embed_binary_cube h₂ (List.ofFn u) 0).symm) v
    change decide (cubeDiff _ _ _=half) = xor (decide (successes f v)) (row L v)
    rw [Bool.eq_iff_iff,decide_eq_true_eq,h]
    by_cases hr : tag L v=1
    · rw [(row_iff L v).mpr hr,ite_eq_left hr]
      by_cases hf : successes f v <;> simp [← show f=binaryPhase C from rfl,hf]
    · have hz : row L v=false := Bool.eq_false_iff.mpr (fun h => hr ((row_iff L v).mp h))
      simp [hr,hz,f]

private theorem same_row_clips {Ω : Type*} (A X : Ω → Bool) :
    clip (symDiff A X) X = clip A X := by
  funext v; cases ha : A v <;> cases hx : X v <;> simp [clip,symDiff,ha,hx]

/-- Exact row-weighted formula for cubics with linear nonzero double,
giving the sign relation S₃=T₂/3+T₂|H/6 in (29). -/
theorem toggled_mass (L : V →ₗ[𝔽] 𝔽) (hL : L ≠ 0) (f : V → 𝔽) [Fintype V] :
    mass (symDiff (success f) (row L)) =
      1/4 + booleanProbability 2 f/3 + booleanProbability 2 (fun t : L.ker => f t.val)/6 := by
  obtain ⟨e,he⟩ := dual_surj L hL 1
  have h := row_identity L he f
  have hZ : mass (row L) = 1/4 := by unfold row; rw [row_mass _ hL]; norm_num [dyadic]
  rw [symDiff_mass,success_mass,hZ]
  linarith

/-- The alternating cubic base of Proposition 2.1, with the improved
37/64 bound when its double is genuinely linear. -/
theorem alternating_cubic [Fintype V] {Q : V → 𝕋} (hp : HasDegreeLE 3 Q) (hz : Q 0=0)
    (hd : HasDegreeLE 1 (fun x => Q x+Q x)) :
    halfProbability 2 Q ≤ 21/32 ∧
      (¬ HasDegreeLE 0 (fun x => Q x+Q x) → halfProbability 2 Q ≤ 37/64) := by
  obtain ⟨L,C,hC,h₂,hs⟩ := split_linear_double hp hz hd
  let f := binaryPhase C
  have hf : HasDegreeLE 3 f := binaryPhase_degree hC h₂
  have hhit : hit 2 Q = symDiff (success f) (row L) := funext hs ▸ toggled_binary h₂ L
  by_cases hn : L=0
  · have hQ : Q=C := by funext x; simpa [lift,hn] using hs x
    rw [hQ]
    refine ⟨ClassicalCubic.circle_two_le hC h₂,fun h => ?_⟩
    exact (h (fun x => (h₂ x).trans (h₂ 0).symm)).elim
  · have hB := classical_bound f hf
    have hK := classical_bound (fun x : L.ker => f x.val) (hf.compHom L.ker.subtype.toAddMonoidHom)
    have hh : halfProbability 2 Q ≤ 37/64 := by
      rw [halfProbability_eq_mass,hhit,toggled_mass L hn]; linarith
    exact ⟨hh.trans (by norm_num),fun _ => hh⟩

/-- Every cubic with genuinely quadratic double and contraction rank one
satisfies the sharp bound used by the nonalternating induction, including
all configurations of its two possible linear rows. -/
theorem rank_one_cubic [Fintype V] {P : V → 𝕋} (hp : HasDegreeLE 3 P) (hz : P 0=0)
    (hn : Nonalternating 3 P)
    (hr : AlternatingForms.codim (TopForm.multilinear (hp.double TopForm.binary_add_self)).curryLeft.ker=1) :
    halfProbability 2 P ≤ 63/128 := by
  obtain ⟨X,e,Q,hX,_,h0,hQ,hd,hs⟩ := split_rank_one (t:=0) hp hz (hp.double TopForm.binary_add_self)
    hn _ hr rfl
  obtain ⟨L,C,hC,h₂,hq⟩ := split_linear_double hQ h0 hd
  let f := binaryPhase C
  have hf : HasDegreeLE 3 f := binaryPhase_degree hC h₂
  have hhit : hit 2 Q = symDiff (success f) (row L) := funext hq ▸ toggled_binary h₂ L
  rw [show P = _ from funext hs,halfProbability_eq_mass,hit_one_row X hX Q hd,hhit]
  change mass (clip (symDiff (success f) (row L)) (row X)) ≤ _
  by_cases hL : L=0
  · have hrow : row L=fun _ => false := by
      funext v; apply Bool.eq_false_iff.mpr; intro h
      have hh := congrFun ((row_iff L v).mp h) (0 : Fin 2)
      simp [hL,tag] at hh
    have hx : symDiff (success f) (row L) = success f := by
      funext v; simp [symDiff,hrow]
    rw [hx]
    exact classical_clipped X hX f hf
  by_cases heq : X=L
  · rw [← heq,same_row_clips]
    exact classical_clipped X hX f hf
  · have hXn : X ≠ 0 := by intro h; simp [h] at hX
    exact (independent_clipped X L (independent_pair X L hXn hL heq) f hf).trans (by norm_num)

/-- The low-density cubic input of Theorem 5.1, now unconditional. -/
theorem cubic_low [Fintype V] {P : V → 𝕋} (hp : HasDegreeLE 3 P) (hz : P 0=0)
    (hn : Nonalternating 3 P) (hsmall : uniformFraction
      (fun a => Nonalternating 2 (Complementarity.normalizedDerivative P a)) < 3/4) :
    halfProbability 2 P ≤ 63/128 := by
  have h₁ := cubic_contraction_rank_le_one hp hsmall
  have h₂ := positive_contraction_rank (m:=0) hp hn
  exact rank_one_cubic hp hz hn (by omega)

end AffineEvenCounts.ValuationOne.Cubic
