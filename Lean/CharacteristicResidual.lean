module

public import CharacteristicTensor

/-! Removing the one or two pure powers of the doubled top form
preserves the distinguished complementary direction. -/

@[expose] public section
namespace AffineEvenCounts.CharacteristicTensor
open HyperplaneLift

local notation "𝔽" => ZMod 2
local notation "𝕋" => AddCircle (1 : ℝ)
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]

omit [FiniteDimensional 𝔽 V] in
theorem lift_complement (L : V →ₗ[𝔽] 𝔽) {e : V} (he : L e=1) (r : ℕ) (x : V) :
    lift L.toAddMonoidHom r (x+e) = lift L.toAddMonoidHom r e - lift L.toAddMonoidHom r x := by
  have hx := (show ∀ z : 𝔽, z=0 ∨ z=1 by decide) (L x)
  rcases hx with hz | hz <;> simp [lift,he,hz,show (1:𝔽)+1=0 by decide]

theorem rank_one_residual {m : ℕ} {P : V → 𝕋} (h0 : P 0=0) (e : V)
    (he : ∀ x, P (x+e)=P e-P x) (hp : HasDegreeLE (m+4) P)
    (hd : HasDegreeLE (m+3) (fun x => P x+P x)) (hn : ¬HasDegreeLE (m+2) (fun x => P x+P x))
    (hr : AlternatingForms.codim (TopForm.multilinear hd).curryLeft.ker=1) :
    ∃ (L : V →ₗ[𝔽] 𝔽) (Q : V → 𝕋), L e=1 ∧ Q 0=0 ∧ (∀ x, Q (x+e)=Q e-Q x) ∧
      HasDegreeLE (m+4) Q ∧ HasDegreeLE (m+2) (fun x => Q x+Q x) ∧
      P = fun x => Q x + lift L.toAddMonoidHom (m+4) x := by
  obtain ⟨L,u,Q,hu,hker,hQ0,hQ,hdQ,hs⟩ :=
    split_rank_one hp h0 hd hn _ hr rfl
  have hF : TopForm.multilinear hd ≠ 0 := fun h => hn ((TopForm.multilinear_eq_zero_iff hd).mp h)
  have hpow := RankOneTop.pure_power hF (TopForm.multilinear_perm hd) L u hu hker
  have hchar := top_characteristic e he hd u (fun _ => u)
  rw [hpow,hpow] at hchar
  have hL : L e=1 := by simpa [Fin.prod_univ_succ,hu] using hchar.symm
  refine ⟨L,Q,hL,hQ0,?_,hQ,hdQ,funext hs⟩
  intro x
  have h := he x
  rw [hs (x+e),hs e,hs x,lift_complement L hL] at h
  calc
    Q (x+e) = Q (x+e) + (lift L.toAddMonoidHom (m+4) e - lift L.toAddMonoidHom (m+4) x) -
        (lift L.toAddMonoidHom (m+4) e - lift L.toAddMonoidHom (m+4) x) := by abel
    _ = _ := by rw [h]; abel

theorem rank_two_residual {m : ℕ} {P : V → 𝕋} (h0 : P 0=0) (e : V)
    (he : ∀ x, P (x+e)=P e-P x) (hp : HasDegreeLE (m+4) P)
    (hd : HasDegreeLE (m+3) (fun x => P x+P x)) (hn : ¬HasDegreeLE (m+2) (fun x => P x+P x))
    (hr : AlternatingForms.codim (TopForm.multilinear hd).curryLeft.ker=2) :
    ∃ (L M : V →ₗ[𝔽] 𝔽) (Q : V → 𝕋), L e=1 ∧ M e=1 ∧ Function.Surjective (L.prod M) ∧
      Q 0=0 ∧ (∀ x, Q (x+e)=Q e-Q x) ∧ HasDegreeLE (m+4) Q ∧
      HasDegreeLE (m+2) (fun x => Q x+Q x) ∧
      P = fun x => Q x + lift L.toAddMonoidHom (m+4) x + lift M.toAddMonoidHom (m+4) x := by
  have hF : TopForm.multilinear hd ≠ 0 := fun h => hn ((TopForm.multilinear_eq_zero_iff hd).mp h)
  obtain ⟨L,M,hL,hM,hs,hprod⟩ :=
    two_powers hF (TopForm.multilinear_perm hd) e (top_characteristic e he hd) hr
  let X := lift L.toAddMonoidHom (m+4)
  let Y := lift M.toAddMonoidHom (m+4)
  let X' := lift L.toAddMonoidHom (m+3)
  let Y' := lift M.toAddMonoidHom (m+3)
  have hx : HasDegreeLE (m+3) X' := lift_degree _ hL _
  have hy : HasDegreeLE (m+3) Y' := lift_degree _ hM _
  have hf : TopForm.multilinear hd = TopForm.multilinear (hx.add hy) := by
    ext v
    rw [hprod v]
    change _ = TopForm.bit (cubeDiff (List.ofFn v) (fun x => X' x + Y' x) 0)
    rw [cubeDiff_add]
    dsimp only
    change _ = TopForm.bit (TopForm.rooted X' v + TopForm.rooted Y' v)
    rw [TopForm.bit_add (TopForm.rooted_add_self hx v) (TopForm.rooted_add_self hy v)]
    exact congrArg₂ (·+·) (top_lift L hL v).symm (top_lift M hM v).symm
  have hLow := degree_sub_of_top_eq hd (hx.add hy) hf
  let Q := fun x => P x - X x - Y x
  refine ⟨L,M,Q,hL,hM,hs,by simp [Q,X,Y,h0,lift_zero],?_,
    (hp.sub (lift_degree _ hL _)).sub (lift_degree _ hM _),?_,funext (fun x => ?_)⟩
  · intro x
    simp only [Q,X,Y,he,lift_complement L hL,lift_complement M hM]
    abel
  · convert hLow using 1
    funext x
    change (P x-X x-Y x)+(P x-X x-Y x)=(P x+P x) - (X' x+Y' x)
    rw [show X' x=X x+X x from (double_lift _ _ _).symm,
      show Y' x=Y x+Y x from (double_lift _ _ _).symm]
    abel
  · change P x = (P x-X x-Y x)+X x+Y x
    abel

end AffineEvenCounts.CharacteristicTensor
