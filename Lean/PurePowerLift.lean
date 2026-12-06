module

public import HyperplaneLift
public import RankOneTop

/-! Subtracting the pure hyperplane lift cancels a rank-one top difference
of the doubled polynomial. -/

@[expose] public section
namespace AffineEvenCounts.HyperplaneLift

local notation "𝔽" => ZMod 2
local notation "𝕋" => AddCircle (1 : ℝ)
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] {m : ℕ}

theorem degree_sub_of_top_eq {P Q : V → 𝕋} (hp : HasDegreeLE (m+1) P)
    (hq : HasDegreeLE (m+1) Q) (h : TopForm.multilinear hp = TopForm.multilinear hq) :
    HasDegreeLE m (fun x => P x-Q x) := by
  apply (TopForm.multilinear_eq_zero_iff (hp.sub hq)).mp
  ext v
  have e := MultilinearMap.congr_fun h v
  have ee : TopForm.rooted P v = TopForm.rooted Q v := by
    let a : TopForm.twoTorsion := ⟨_, TopForm.rooted_add_self hp v⟩
    let b : TopForm.twoTorsion := ⟨_, TopForm.rooted_add_self hq v⟩
    have hh : a=b := TopForm.torsionEquiv.injective e
    exact congrArg Subtype.val hh
  change TopForm.bit (cubeDiff _ _ 0) = 0
  rw [cubeDiff_sub]
  dsimp only
  change TopForm.bit (TopForm.rooted P v - TopForm.rooted Q v) = 0
  rw [ee,sub_self,TopForm.bit_zero]

theorem top_lift (L : V →ₗ[𝔽] 𝔽) {e : V} (he : L e=1) (v : Fin (m+1) → V) :
    TopForm.multilinear (lift_degree L.toAddMonoidHom he (m+1)) v = ∏ i, L (v i) := by
  change TopForm.bit (cubeDiff (List.ofFn v) (lift L.toAddMonoidHom (m+1)) 0) = _
  have hh := cube_lift_top L.toAddMonoidHom he (v 0) (List.ofFn (Fin.tail v))
  have hlist : v 0 :: List.ofFn (Fin.tail v) = List.ofFn v := List.ofFn_succ.symm
  rw [List.length_ofFn, hlist] at hh
  rw [hh]
  have tuple {s : ℕ} (l : V →+ 𝔽) (v' : Fin s → V) :
      allOne l (List.ofFn v') = true ↔ ∀ i, l (v' i) = 1 := by
    simp [allOne, List.all_eq_true, List.mem_ofFn]
  have hall : allOne L.toAddMonoidHom (List.ofFn v) = true ↔ ∀ i, L (v i)=1 := by
    exact tuple _ _
  by_cases h : ∀ i, L (v i)=1
  · rw [ite_eq_left (hall.mpr h), TopForm.bit_half]
    simp [h]
  · obtain ⟨i, hi⟩ := Classical.not_forall.mp h
    have hz := ((show ∀ b : 𝔽, b=0 ∨ b=1 by decide) (L (v i))).resolve_right hi
    rw [show (∏ i, L (v i))=0 from Finset.prod_eq_zero (Finset.mem_univ i) hz]
    rw [ite_eq_right (fun hh => h (hall.mp hh)), TopForm.bit_zero]

/-- A genuine hyperplane radical in the top of the double yields a
strictly lower-degree doubled residual. -/
theorem split_rank_one [FiniteDimensional 𝔽 V] {r t : ℕ} {P : V → 𝕋}
    (hp : HasDegreeLE r P) (h0 : P 0=0) (hd : HasDegreeLE (t+2) (fun x => P x+P x))
    (hn : ¬HasDegreeLE (t+1) (fun x => P x+P x)) (K : Submodule 𝔽 V)
    (hcod : Module.finrank 𝔽 (V ⧸ K)=1) (hk : K=(TopForm.multilinear hd).curryLeft.ker) :
    ∃ (L : V →ₗ[𝔽] 𝔽) (e : V) (Q : V → 𝕋), L e=1 ∧ L.ker=K ∧ Q 0=0 ∧ HasDegreeLE r Q ∧
      HasDegreeLE (t+1) (fun x => Q x+Q x) ∧ ∀ x, P x = Q x + lift L.toAddMonoidHom (t+3) x := by
  obtain ⟨L,e,hLK,he⟩ := RankOneTop.exists_functional K hcod
  have hF : TopForm.multilinear hd ≠ 0 := fun h => hn ((TopForm.multilinear_eq_zero_iff hd).mp h)
  have hprod := RankOneTop.pure_power hF (TopForm.multilinear_perm hd) L e he (hLK.trans hk)
  have hf : TopForm.multilinear hd =
      TopForm.multilinear (lift_degree L.toAddMonoidHom he (t+2)) := by
    ext v
    exact (hprod v).trans (top_lift L he v).symm
  have hlo := degree_sub_of_top_eq hd (lift_degree L.toAddMonoidHom he (t+2)) hf
  have hr : t+3 ≤ r := by
    by_contra! h
    cases r with
    | zero => exact hn ((hp.succ.double TopForm.binary_add_self).mono (by omega))
    | succ R => exact hn ((hp.double TopForm.binary_add_self).mono (by omega))
  let Q := fun x => P x - lift L.toAddMonoidHom (t+3) x
  refine ⟨L,e,Q,he,hLK,by simp [Q,h0,lift_zero],hp.sub ((lift_degree _ he _).mono hr),?_,
    fun x => (sub_add_cancel (P x) _).symm⟩
  convert hlo using 1
  funext x
  change (P x - _) + (P x - _) = (P x + P x) - lift L.toAddMonoidHom (t+2) x
  rw [← double_lift L.toAddMonoidHom (t+2) x]
  abel

end AffineEvenCounts.HyperplaneLift
