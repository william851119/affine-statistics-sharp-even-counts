module

public import DividedSquare
public import BasicCubicFactor

/-! Orthogonal complements of a symplectic pair and their uniform measures. -/

@[expose] public section
namespace AffineEvenCounts.SymplecticPair
open AlternatingForms AlternatingForms.BinaryExterior ValuationOne
open scoped BigOperators Classical
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

theorem pair_eq (B : Form V 2) (a b : V) : BasicCubic.pair B a b = pair B a b :=
  pair_apply B (Fin.cons a (fun _ => b))

theorem mem_rad (B : Form V 2) {a : V} : a ∈ radical B ↔ ∀ x, pair B a x=0 := by
  constructor
  · intro ha x
    change ((B.curryLeft a).curryLeft x) 0=0
    rw [mem_radical.mp ha]; simp
  · intro h
    apply AlternatingMap.ext; intro v; change B (Fin.cons a v)=0
    rw [pair_apply]; exact h (v 0)

theorem covector_ne {B : Form V 2} {a : V} (h : a∉radical B) : pairCovector B a≠0 :=
  fun he => h ((mem_rad B).mpr fun x => LinearMap.congr_fun he x)

def orth (B : Form V 2) (a : V) := (pairCovector B a).ker

def joint (B : Form V 2) (u v : V) : V →ₗ[𝔽] 𝔽×𝔽 := (pairCovector B u).prod (pairCovector B v)

def perp (B : Form V 2) (u v : V) := (joint B u v).ker

theorem mem_perp (B : Form V 2) (u v x : V) : x∈perp B u v ↔ pair B u x=0 ∧ pair B v x=0 :=
  ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun h => Prod.ext h.1 h.2⟩

theorem joint_surj (B : Form V 2) {u v : V} (h : pair B u v=1) : Function.Surjective (joint B u v) := by
  rintro ⟨x,y⟩; refine ⟨x • v+y • u,?_⟩
  change (pair B u (x • v+y • u),pair B v (x • v+y • u))=(x,y)
  simp [h,pair_comm B v u]

theorem codim_perp (B : Form V 2) {u v : V} (h : pair B u v=1) : codim (perp B u v)=2 := by
  rw [codim,perp,((joint B u v).quotKerEquivOfSurjective (joint_surj B h)).finrank_eq]
  simp

noncomputable def removePair (B : Form V 2) {u v : V} (h : pair B u v=1) : V →ₗ[𝔽] perp B u v :=
  ((LinearMap.id : V →ₗ[𝔽] V) - (pairCovector B u).smulRight v - (pairCovector B v).smulRight u).codRestrict _ (by
    intro x
    apply (mem_perp B u v _).mpr
    change pair B u (x-pair B u x • v-pair B v x • u)=0 ∧ pair B v (x-pair B u x • v-pair B v x • u)=0
    have hb (a x y : V) : pair B a (x-y)=pair B a x-pair B a y := map_sub (pairCovector B a) x y
    simp [hb,h,pair_comm B v u])

theorem removePair_val (B : Form V 2) {u v : V} (h : pair B u v=1) (x : V) :
    (removePair B h x).val=x-pair B u x • v-pair B v x • u := rfl

theorem removePair_inclusion (B : Form V 2) {u v : V} (h : pair B u v=1) (x : perp B u v) :
    removePair B h x.val=x := by
  apply Subtype.ext; rw [removePair_val]
  obtain ⟨hx,hy⟩ := (mem_perp B u v x.val).mp x.property; simp [hx,hy]

theorem restrict_pair (B : Form V 2) (K : Submodule 𝔽 V) (x y : K) : pair (restrict B K) x y=pair B x.val y.val := by
  let v : Fin 2 → K := Fin.cons x (fun _ => y)
  exact (pair_apply (restrict B K) v).symm.trans (pair_apply B (fun i => (v i).val))

theorem remove_right (B : Form V 2) {u v : V} (h : pair B u v=1) (x : perp B u v) (y : V) :
    pair B x.val (removePair B h y).val=pair B x.val y := by
  rw [removePair_val]
  have hb (a x y : V) : pair B a (x-y)=pair B a x-pair B a y := map_sub (pairCovector B a) x y
  obtain ⟨hx,hy⟩ := (mem_perp B u v x.val).mp x.property
  simp [hb,pair_comm B x.val v,pair_comm B x.val u,hx,hy]

theorem radical_perp (B : Form V 2) {u v : V} (h : pair B u v=1) :
    radical (restrict B (perp B u v))=(radical B).comap (perp B u v).subtype := by
  ext x; change x ∈ radical _ ↔ x.val∈radical B
  rw [mem_rad,mem_rad]
  constructor
  · intro hh y; rw [←remove_right B h x y,←restrict_pair]; exact hh (removePair B h y)
  · intro hh y; rw [restrict_pair]; exact hh y.val

theorem rank_perp [FiniteDimensional 𝔽 V] (B : Form V 2) {u v : V} (h : pair B u v=1) :
    codim (radical (restrict B (perp B u v)))+2=codim (radical B) := by
  have hle : radical B ≤ perp B u v := by
    intro x hx; apply (mem_perp _ _ _ _).mpr
    rw [pair_comm B u x,pair_comm B v x]; exact ⟨(mem_rad B).mp hx u,(mem_rad B).mp hx v⟩
  have he := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have h₁ := codim_add_finrank (radical (restrict B (perp B u v)))
  have hdim : Module.finrank 𝔽 (radical (restrict B (perp B u v)))=Module.finrank 𝔽 (radical B) := by rw [radical_perp B h,he]
  rw [hdim] at h₁
  have h₂ := codim_add_finrank (radical B)
  have h₃ := codim_add_finrank (perp B u v); rw [codim_perp B h] at h₃; omega

theorem rank_orth [FiniteDimensional 𝔽 V] (B : Form V 2) {u v : V} (h : pair B u v=1) :
    codim (radical (restrict B (orth B u)))+2=codim (radical B) := by
  let K := orth B u
  let W := perp B u v
  let π := (removePair B h).comp K.subtype
  have hp : Function.Surjective π := fun x => ⟨⟨x.val,((mem_perp _ _ _ x.val).mp x.property).1⟩,removePair_inclusion B h x⟩
  have hpair (x y : K) : pair B x.val (removePair B h y.val).val=pair B x.val y.val := by
    rw [removePair_val]
    have hb (a x y : V) : pair B a (x-y)=pair B a x-pair B a y := map_sub (pairCovector B a) x y
    simp [hb,show pair B u y.val=0 from y.property,pair_comm B x.val u,show pair B u x.val=0 from x.property]
  have he : (restrict B W).compLinearMap π=restrict B K := by
    ext p
    change restrict B W (fun i => π (p i))=restrict B K p
    rw [pair_apply,pair_apply,restrict_pair,restrict_pair]
    change pair B (removePair B h (p 0).val).val (removePair B h (p 1).val).val=_
    rw [remove_right B h,pair_comm, hpair, pair_comm]
  rw [←he,codim_radical_pullback _ _ hp]; exact rank_perp B h

variable [Fintype V]

theorem expect_on (K : Submodule 𝔽 V) (g : V → ℚ) :
    (𝔼 x, TwoPoint.bit (x∈K)*g x)=dyadic (codim K)*(𝔼 x : K, g x.val) := by
  rw [←BasicCubic.radical_fraction,uniformFraction_subtype,Nat.card_eq_fintype_card]
  have hsum : (∑ x : V, TwoPoint.bit (x∈K)*g x)=∑ x : K, g x.val := by
    calc
      _ = ∑ x ∈ Finset.univ.filter (fun x => x∈K), g x := by
        rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro x _
        by_cases h : x∈K <;> simp [TwoPoint.bit,h]
      _ = _ := Finset.sum_subtype _ (by simp) _
  simp only [Finset.expect,Finset.card_univ,NNRat.smul_def,hsum]
  push_cast
  have hk : (Fintype.card K : ℚ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

theorem pair_density (B : Form V 2) : (𝔼 u, 𝔼 v, TwoPoint.bit (pair B u v=1))=(1-dyadic (codim (radical B)))/2 := by
  have h₁ : (𝔼 u, 𝔼 v, Walsh.sign (pair B u v))=dyadic (codim (radical B)) := by
    simp only [←pair_eq,BasicCubic.mean_pair,←TwoPoint.fraction_eq_expect,BasicCubic.radical_fraction]
  simp only [BasicCubic.sign_bit,Finset.expect_sub_distrib,Fintype.expect_const,← Finset.mul_expect] at h₁
  linarith

theorem orthogonal_pairs (B : Form V 2) (hr : codim (radical B)=6) {a : V} (ha : a∉radical B) :
    (𝔼 u, 𝔼 v, TwoPoint.bit (u∈orth B a)*TwoPoint.bit (v∈orth B a)*TwoPoint.bit (pair B u v=1))=15/128 := by
  let K := orth B a
  have hL := covector_ne ha
  obtain ⟨b,hb⟩ := exists_eval_one hL
  have hR := rank_orth B hb
  change codim (radical (restrict B K))+2=codim (radical B) at hR
  have hdim : codim (radical (restrict B K))=4 := by omega
  have hmass : dyadic (codim K)=1/2 := by rw [show codim K=1 from codim_ker_of_ne_zero hL]; norm_num [dyadic]
  simp_rw [mul_assoc,← Finset.mul_expect,expect_on]
  simp_rw [← restrict_pair B K]
  change dyadic (codim K)*(𝔼 u : K, dyadic (codim K)*(𝔼 v : K, TwoPoint.bit (pair (restrict B K) u v=1)))=_
  rw [← Finset.mul_expect,pair_density,hdim,hmass]; norm_num [dyadic]

end AffineEvenCounts.SymplecticPair
