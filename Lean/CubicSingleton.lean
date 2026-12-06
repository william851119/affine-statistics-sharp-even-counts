module

public import CubicSimple

/-! Singleton representatives of odd truth tables on a three-space. -/

@[expose] public section
namespace AffineEvenCounts.CubicSingleton
open scoped BigOperators Classical
open CubicEight
local notation "𝔽" => ZMod 2

def spike (p x : E) : 𝔽 := if x=p then 1 else 0

theorem representative {f : E → 𝔽} (hf : oddTable f) :
    ∃ (p : E) (l : Walsh.Dual E) (b : 𝔽), ∀ x,f x=spike p x+l x+b := by
  obtain ⟨l,b,hb⟩ := exists_singleton_twist hf
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hb
  refine ⟨p,l,b,?_⟩
  intro x
  have he : f x+l x+b≠0 ↔ x=p := by rw [← mem_supportPoints (P := fun x => f x+l x+b),hp,Finset.mem_singleton]
  have eqv : f x+l x+b=spike p x := by
    by_cases hx : x=p
    · exact (by simpa [spike,hx] using ((show ∀ z : 𝔽,z=0 ∨ z=1 by decide) _).resolve_left (he.mpr hx))
    · simpa [spike,hx] using (not_ne_iff.mp (fun h => hx (he.mp h)))
  rw [← eqv]
  calc
    _ = f x+((l x+l x)+(b+b)) := by simp only [TopForm.binary_add_self,add_zero]
    _ = _ := by abel

end AffineEvenCounts.CubicSingleton
