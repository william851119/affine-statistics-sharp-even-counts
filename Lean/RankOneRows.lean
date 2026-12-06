module

public import HyperplaneLift
public import HyperplaneRows
public import ClassicalCircle
import Mathlib.Tactic.Ring

/-! Deleting and toggling the all-one direction row of a lifted hyperplane. -/

@[expose] public section
namespace AffineEvenCounts.RankOneRows
open HyperplaneLift
local notation "𝔽" => ZMod 2
local notation "𝕋" => AddCircle (1 : ℝ)
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

omit [Module 𝔽 V] in
theorem allOne_tuple {n : ℕ} (L : V →+ 𝔽) (u : Fin n → V) :
    allOne L (List.ofFn u) = true ↔ (∀ i, L (u i) = 1) := by
  simp [allOne, List.all_eq_true, List.mem_ofFn]

theorem allOne_eq_tag {n : ℕ} (L : V →ₗ[𝔽] 𝔽) (u : Fin n → V) :
    allOne L.toAddMonoidHom (List.ofFn u) = true ↔ HyperplaneRows.tag L u = 1 := by
  rw [allOne_tuple]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

private theorem dyadic_nsmul (d l : ℕ) :
    (2^(l+1) : ℕ) • dyadicPhase (d+1+(l+1)) ((-2:ℤ)^d) = half := by
  rw [← map_nsmul]
  have he : (2^(l+1) : ℕ) • ((-2:ℤ)^d) = (-2:ℤ)^d * ((1:ℤ)*2^(l+1)) := by
    simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, one_mul, mul_comm]
  rw [he]
  exact dyadicPhase_odd d (l+1) 1 (by decide)

private theorem pow_succ_half (l : ℕ) : (2^(l+1) : ℕ) • half = 0 := by
  rw [pow_succ, mul_smul, two_nsmul, half_add_half, smul_zero]

/-- Above the threshold, a hit is impossible on the all-one row. After
multiplication by the residual torsion exponent the lift still equals one half. -/
theorem high_row_pointwise {d t : ℕ} (hdt : d+1 ≤ t) (L : V →+ 𝔽) {e : V} (he : L e=1)
    (Q : V → 𝕋) (hd : HasDegreeLE (t-1) (fun x => Q x+Q x)) (u : Fin (d+1) → V) :
    cubeDiff (List.ofFn u) (fun x => Q x + lift L (t+1) x) 0 = half ↔
      ¬ (∀ i, L (u i)=1) ∧ cubeDiff (List.ofFn u) Q 0 = half := by
  classical
  obtain ⟨l, rfl⟩ : ∃ l, t=d+1+l := ⟨t-(d+1),by omega⟩
  let ds := List.ofFn (fun i : Fin d => u i.succ)
  have hu : List.ofFn u = u 0 :: ds := List.ofFn_succ
  have hlen : ds.length=d := List.length_ofFn
  rw [cubeDiff_add]
  dsimp only
  by_cases all : ∀ i, L (u i)=1
  · have hrow : allOne L (u 0 :: ds) = true := hu ▸ (allOne_tuple L u).mpr all
    constructor
    swap
    · rintro ⟨hn,_⟩; exact (hn all).elim
    intro hh
    exfalso
    rw [hu, cube_lift L he, hrow, map_zero, hlen] at hh
    simp only [ite_true, mul_one] at hh
    have hdeg : HasDegreeLE (d+l) (fun x => Q x+Q x) := by
      convert hd using 1
      omega
    have htor := cubeDiff_torsion TopForm.binary_add_self hdeg (u 0) ds (by omega) 0
    rw [show (d+l)-ds.length=l by omega, cubeDiff_add] at htor
    have hQ : (2^(l+1):ℕ) • cubeDiff (u 0::ds) Q 0 = 0 := by
      rw [pow_succ, mul_smul, two_nsmul]; exact htor
    have hscaled := congrArg (fun v : 𝕋 => (2^(l+1):ℕ) • v) hh
    change (2^(l+1):ℕ) • (_ + _) = _ at hscaled
    rw [smul_add, hQ, zero_add, pow_succ_half,
      show d+1+l+1=d+1+(l+1) by omega, dyadic_nsmul] at hscaled
    exact half_ne_zero hscaled
  · have hrow : allOne L (u 0 :: ds) = false :=
      Bool.eq_false_iff.mpr (fun h => all ((allOne_tuple L u).mp (hu ▸ h)))
    rw [hu, cube_lift L he, hrow]
    simp [all]

theorem high_row_probability [Fintype V] {d t : ℕ} (hdt : d+1 ≤ t)
    (L : V →ₗ[𝔽] 𝔽) {e : V} (he : L e=1) (Q : V → 𝕋)
    (hd : HasDegreeLE (t-1) (fun x => Q x+Q x)) :
    halfProbability (d+1) (fun x => Q x+lift L.toAddMonoidHom (t+1) x) =
      uniformFraction (fun u : Fin (d+1) → V =>
        HyperplaneRows.tag L u ≠ 1 ∧ cubeDiff (List.ofFn u) Q 0=half) := by
  unfold halfProbability
  congr 1
  funext u
  apply propext
  rw [high_row_pointwise hdt _ he Q hd]
  exact and_congr_left (fun _ => not_congr ((allOne_tuple _ u).symm.trans (allOne_eq_tag L u)))

/-- At the threshold the lift contributes precisely one half on the all-one
row, reversing the binary success there and leaving all other successes intact. -/
theorem toggle_pointwise {d : ℕ} (L : V →ₗ[𝔽] 𝔽) {e : V} (he : L e=1)
    (Q : V → 𝕋) {f : V → 𝔽}
    (hQ : ∀ u : Fin (d+1) → V, cubeDiff (List.ofFn u) Q 0 =
      ClassicalPhases.embed (cubeDiff (List.ofFn u) f 0)) (u : Fin (d+1) → V) :
    cubeDiff (List.ofFn u) (fun x => Q x+lift L.toAddMonoidHom (d+1) x) 0 = half ↔
      (if HyperplaneRows.tag L u = 1 then ¬ HyperplaneRows.successes f u else HyperplaneRows.successes f u) := by
  classical
  have hrow := allOne_eq_tag L u
  let ds := List.ofFn (fun i : Fin d => u i.succ)
  have hu : List.ofFn u = u 0 :: ds := List.ofFn_succ
  have hlen : ds.length=d := List.length_ofFn
  have hl := cube_lift_top L.toAddMonoidHom he (u 0) ds
  rw [← hu, hlen] at hl
  rw [cubeDiff_add]
  dsimp only
  rw [hQ,hl]
  unfold HyperplaneRows.successes
  simp only [hrow]
  rcases (show ∀ z : 𝔽, z=0 ∨ z=1 by decide) (cubeDiff (List.ofFn u) f 0) with h|h <;>
    rw [h] <;> by_cases htag : HyperplaneRows.tag L u=1 <;>
    simp [htag,ClassicalPhases.embed_one,half_add_half,half_ne_zero.symm]

theorem toggle_probability [Fintype V] {d : ℕ} (L : V →ₗ[𝔽] 𝔽) {e : V} (he : L e=1)
    (Q : V → 𝕋) {f : V → 𝔽}
    (hQ : ∀ u : Fin (d+1) → V, cubeDiff (List.ofFn u) Q 0 =
      ClassicalPhases.embed (cubeDiff (List.ofFn u) f 0)) :
    halfProbability (d+1) (fun x => Q x+lift L.toAddMonoidHom (d+1) x) =
      uniformFraction (fun u : Fin (d+1) → V =>
        if HyperplaneRows.tag L u=1 then ¬HyperplaneRows.successes f u else HyperplaneRows.successes f u) := by
  unfold halfProbability
  congr 1
  funext u
  exact propext (toggle_pointwise L he Q hQ u)

/-- The low-degree residual can be represented by actual binary cubes, on
the entire space of direction tuples and hence also on the designated row. -/
theorem low_binary_cubes [FiniteDimensional 𝔽 V] {r c : ℕ} (Q : V → 𝕋)
    (hq : HasDegreeLE r Q) (h0 : Q 0=0) (hd : HasDegreeLE c (fun x => Q x+Q x))
    (hcr : c+1 ≤ r) :
    ∃ f : V → 𝔽, HasDegreeLE r f ∧ f 0=0 ∧
      ∀ u : Fin (c+2) → V, cubeDiff (List.ofFn u) Q 0 =
        ClassicalPhases.embed (cubeDiff (List.ofFn u) f 0) := by
  obtain ⟨C,hc,hc0,h₂,h⟩ := low_double_reduction Q hq h0 hd hcr
  refine ⟨ClassicalPhases.binaryPhase C,ClassicalPhases.binaryPhase_degree hc h₂,?_,?_⟩
  · simp [ClassicalPhases.binaryPhase,hc0]
  · intro u
    exact (h u).trans (ClassicalPhases.embed_binary_cube h₂ _ _).symm

theorem high_probability_le_residual [Fintype V] {d t : ℕ} (hdt : d+1 ≤ t)
    (L : V →ₗ[𝔽] 𝔽) {e : V} (he : L e=1) (Q : V → 𝕋)
    (hd : HasDegreeLE (t-1) (fun x => Q x+Q x)) :
    halfProbability (d+1) (fun x => Q x+lift L.toAddMonoidHom (t+1) x) ≤
      halfProbability (d+1) Q := by
  classical
  rw [high_row_probability hdt L he Q hd]
  unfold halfProbability uniformFraction
  gcongr
  exact And.right

theorem high_probability_clipped [Fintype V] {d t r : ℕ} (hdt : d+2 ≤ t)
    (L : V →ₗ[𝔽] 𝔽) {e : V} (he : L e=1) (Q : V → 𝕋)
    (hq : HasDegreeLE r Q) (h0 : Q 0=0) (hd : HasDegreeLE d (fun x => Q x+Q x))
    (hdr : d+1 ≤ r) :
    ∃ f : V → 𝔽, HasDegreeLE r f ∧ f 0=0 ∧
      halfProbability (d+2) (fun x => Q x+lift L.toAddMonoidHom (t+1) x) =
        uniformFraction (fun u : Fin (d+2) → V => HyperplaneRows.tag L u ≠ 1 ∧
          HyperplaneRows.successes f u) := by
  obtain ⟨f,hf,hf0,h⟩ := low_binary_cubes Q hq h0 hd hdr
  refine ⟨f,hf,hf0,?_⟩
  rw [high_row_probability hdt L he Q (hd.mono (by omega))]
  congr 1
  funext u
  apply propext
  rw [h, ← ClassicalPhases.embed_one, ClassicalPhases.embed_injective.eq_iff]
  rfl

theorem low_probability_toggled [Fintype V] {d r : ℕ}
    (L : V →ₗ[𝔽] 𝔽) {e : V} (he : L e=1) (Q : V → 𝕋)
    (hq : HasDegreeLE r Q) (h0 : Q 0=0) (hd : HasDegreeLE d (fun x => Q x+Q x))
    (hdr : d+1 ≤ r) :
    ∃ f : V → 𝔽, HasDegreeLE r f ∧ f 0=0 ∧
      halfProbability (d+2) (fun x => Q x+lift L.toAddMonoidHom (d+2) x) =
        uniformFraction (fun u : Fin (d+2) → V => if HyperplaneRows.tag L u=1
          then ¬HyperplaneRows.successes f u else HyperplaneRows.successes f u) := by
  obtain ⟨f,hf,hf0,h⟩ := low_binary_cubes Q hq h0 hd hdr
  exact ⟨f,hf,hf0,toggle_probability L he Q h⟩

end AffineEvenCounts.RankOneRows
