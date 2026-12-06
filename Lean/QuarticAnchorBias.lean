module

public import QuarticAnchor
public import ClassicalInduction
public import ValuationOneContractionRank

/-! Averaging the cubic derivative estimates for the simple-anchor cases
in Propositions A.8 and B.19. -/

@[expose] public section
open scoped BigOperators Classical
namespace AffineEvenCounts.ClassicalQuartic
open AlternatingForms QuarticIncidence TwoPoint
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

theorem subspace_probability (K : Submodule 𝔽 V) :
    uniformFraction (fun a => a∈K)=ValuationOne.dyadic (codim K) := by
  have hh : uniformFraction (fun a => a∈K) + uniformFraction (fun a => a∉K) = 1 := by
    simp only [fraction_eq_expect,←Finset.expect_add_distrib]
    calc
      _ = 𝔼 _ : V, (1:ℚ) := by
        apply Finset.expect_congr rfl
        intro x _
        by_cases h : x∈K <;> simp [bit,h]
      _ = _ := Fintype.expect_const _
  rw [ValuationOne.outside_subspace_fraction K] at hh
  linarith

private theorem outside_essential {F : Form V 4} {a b : V} (h : b∉radical (F.curryLeft a))
    (hb : codim (radical (F.curryLeft b))≠5) (hs : ¬IsSimple (F.curryLeft b)) :
    6≤codim (radical (F.curryLeft b)) := by
  have hn : F.curryLeft b≠0 := fun hz => h (radical_le_contract F a hz)
  have h₁ := order_le_codim_radical _ hn
  have h₂ := BinaryExterior.no_one_extra_dimension (F:=F.curryLeft b)
  have h₃ : codim (radical (F.curryLeft b))≠3 := fun he => hs ⟨hn,he⟩
  omega

/-- When every derivative avoids the exceptional OR family, a simple anchor
gives the quartic bound by counting incidences and keeping the radical term. -/
theorem anchor_without_OR (F : Form V 4) {a : V} (ha : IsSimple (F.curryLeft a))
    (hN : ∀ Y : Submodule 𝔽 V, codim Y=1 → restrict F Y≠0) (g : V → ℚ)
    (hglobal : ∀ b, -11/64 ≤ g b) (hrad : ∀ b∈radical F, 0≤g b)
    (hnonbasic : ∀ b, 6≤codim (radical (F.curryLeft b)) → -35/256 ≤ g b) :
    -4795/32768 ≤ 𝔼 b, g b := by
  classical
  let K := radical (F.curryLeft a)
  let B := fun b : V => b∉K ∧ codim (radical (F.curryLeft b))=5
  let S := fun b : V => b∉K ∧ IsSimple (F.curryLeft b)
  have hI := simple_anchor_incidence F ha hN
  change uniformFraction B + 3*uniformFraction S ≤ _ at hI
  have hpt (b : V) : (-35/256:ℚ) - (9/256)*(bit (b∈K)+bit (B b)+bit (S b)) +
      (11/64)*bit (b∈radical F) ≤ g b := by
    by_cases hr : b∈radical F
    · have hk : b∈K := radical_le_contract F a hr
      simp [bit,hr,hk,B,S]; linarith [hrad b hr]
    by_cases hk : b∈K
    · simp [bit,hr,hk,B,S]; linarith [hglobal b]
    by_cases h5 : codim (radical (F.curryLeft b))=5
    · have hs : ¬IsSimple (F.curryLeft b) := fun hs => by have hh := hs.2; omega
      simp [bit,hr,hk,B,S,h5,hs]; linarith [hglobal b]
    by_cases hs : IsSimple (F.curryLeft b)
    · simp [bit,hr,hk,B,S,h5,hs]; linarith [hglobal b]
    · simpa [bit,hr,hk,B,S,h5,hs] using hnonbasic b (outside_essential hk h5 hs)
  have h := Finset.expect_le_expect (s:=Finset.univ) (fun b _ => hpt b)
  simp only [Finset.expect_add_distrib,Finset.expect_sub_distrib,←Finset.mul_expect,
    Fintype.expect_const,←fraction_eq_expect,subspace_probability] at h
  have hK : ValuationOne.dyadic (codim K) = 1/8 := by
    rw [show codim K=3 from ha.2]; norm_num [ValuationOne.dyadic]
  rw [hK] at h
  have hS : 0≤uniformFraction S := by unfold uniformFraction; positivity
  by_cases hd : codim (radical F)≤8
  · rw [ite_eq_left hd] at hI
    have hr := ValuationOne.dyadic_antitone hd
    have h8 : ValuationOne.dyadic 8 = 1/256 := by norm_num [ValuationOne.dyadic]
    rw [h8] at hr
    linarith
  · rw [ite_eq_right hd] at hI
    linarith [ValuationOne.dyadic_pos (codim (radical F))]

/-- If an OR derivative gives the anchor, the paired mean on the anchor
radical replaces the ordinary basic cubic bound there. -/
theorem anchor_with_OR (F : Form V 4) {a : V} (ha : IsSimple (F.curryLeft a))
    (hN : ∀ Y : Submodule 𝔽 V, codim Y=1 → restrict F Y≠0) (g : V → ℚ)
    (hpair : 0 ≤ 𝔼 b, (if b∈radical (F.curryLeft a) then g b+35/256 else 0))
    (hsimple : ∀ b, -5/16 ≤ g b)
    (hbasic : ∀ b, codim (radical (F.curryLeft b))=5 → -11/64 ≤ g b)
    (hnonbasic : ∀ b, 6≤codim (radical (F.curryLeft b)) → -35/256 ≤ g b) :
    -4795/32768 ≤ 𝔼 b, g b := by
  classical
  let K := radical (F.curryLeft a)
  let B := fun b : V => b∉K ∧ codim (radical (F.curryLeft b))=5
  let S := fun b : V => b∉K ∧ IsSimple (F.curryLeft b)
  have hI := simple_anchor_incidence F ha hN
  change uniformFraction B + 3*uniformFraction S ≤ _ at hI
  have hcap : uniformFraction B+3*uniformFraction S ≤ 21/128 := hI.trans (by split <;> norm_num)
  have hpt (b : V) : (-35/256:ℚ) - (15/256)*(bit (B b)+3*bit (S b)) +
      (if b∈K then g b+35/256 else 0) ≤ g b := by
    by_cases hk : b∈K
    · simp [B,S,bit,hk]; linarith
    by_cases h5 : codim (radical (F.curryLeft b))=5
    · have hs : ¬IsSimple (F.curryLeft b) := fun hs => by have hh := hs.2; omega
      simp only [B,S,bit,hk,h5,hs,not_false_eq_true,true_and,ite_true,ite_false,
        mul_zero,add_zero]
      linarith [hbasic b h5]
    by_cases hs : IsSimple (F.curryLeft b)
    · simp [B,S,bit,hk,h5,hs]; linarith [hsimple b]
    · simpa [B,S,bit,hk,h5,hs] using hnonbasic b (outside_essential hk h5 hs)
  have h := Finset.expect_le_expect (s:=Finset.univ) (fun b _ => hpt b)
  simp only [Finset.expect_add_distrib,Finset.expect_sub_distrib,←Finset.mul_expect,
    Fintype.expect_const,←fraction_eq_expect] at h
  change 0≤𝔼 b, (if b∈K then g b+35/256 else 0) at hpair
  linarith

end AffineEvenCounts.ClassicalQuartic
