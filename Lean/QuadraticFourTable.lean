module

public import QuadraticFour

/-! Kernel-checked truth tables and changes of basis for quadratics on four
binary coordinates. A table has one bit per point, in coordinate order. -/

@[expose] public section
namespace AffineEvenCounts.QuadraticFour
open ClassicalPhases
local notation "𝔽" => ZMod 2

def bit (b : Bool) : 𝔽 := if b then 1 else 0

theorem bit_xor (a b : Bool) : bit (a ^^ b)=bit a+bit b := by
  revert a b; decide

def table (c : ℕ) : ℕ :=
  (if c.testBit 0 then 43690 else 0) ^^^
  (if c.testBit 1 then 52428 else 0) ^^^
  (if c.testBit 2 then 61680 else 0) ^^^
  (if c.testBit 3 then 65280 else 0) ^^^
  (if c.testBit 4 then 34952 else 0) ^^^
  (if c.testBit 5 then 41120 else 0) ^^^
  (if c.testBit 6 then 43520 else 0) ^^^
  (if c.testBit 7 then 49344 else 0) ^^^
  (if c.testBit 8 then 52224 else 0) ^^^
  (if c.testBit 9 then 61440 else 0)

private theorem term (c i m n : ℕ) :
    bit ((if c.testBit i then m else 0).testBit n)=bit (c.testBit i)*bit (m.testBit n) := by
  cases h : c.testBit i <;> simp [bit]

theorem table_eval (c : Fin 1024) (n : Fin 16) :
    bit ((table c.val).testBit n.val)=eval c (point n) := by
  unfold table
  simp only [Nat.testBit_xor,bit_xor,term]
  have h0 : ∀ n : Fin 16, bit ((43690 : ℕ).testBit n.val)=point n 0 := by decide +kernel
  have h1 : ∀ n : Fin 16, bit ((52428 : ℕ).testBit n.val)=point n 1 := by decide +kernel
  have h2 : ∀ n : Fin 16, bit ((61680 : ℕ).testBit n.val)=point n 2 := by decide +kernel
  have h3 : ∀ n : Fin 16, bit ((65280 : ℕ).testBit n.val)=point n 3 := by decide +kernel
  have h4 : ∀ n : Fin 16, bit ((34952 : ℕ).testBit n.val)=point n 0*point n 1 := by decide +kernel
  have h5 : ∀ n : Fin 16, bit ((41120 : ℕ).testBit n.val)=point n 0*point n 2 := by decide +kernel
  have h6 : ∀ n : Fin 16, bit ((43520 : ℕ).testBit n.val)=point n 0*point n 3 := by decide +kernel
  have h7 : ∀ n : Fin 16, bit ((49344 : ℕ).testBit n.val)=point n 1*point n 2 := by decide +kernel
  have h8 : ∀ n : Fin 16, bit ((52224 : ℕ).testBit n.val)=point n 1*point n 3 := by decide +kernel
  have h9 : ∀ n : Fin 16, bit ((61440 : ℕ).testBit n.val)=point n 2*point n 3 := by decide +kernel
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  unfold eval polynomial coefficient bit
  simp only [mul_assoc]
  rfl

def weight (m : ℕ) := (Finset.univ.filter (fun i : Fin 16 => m.testBit i.val)).card

theorem bias_table {f : Space → 𝔽} {m : ℕ} (he : ∀ i : Fin 16, bit (m.testBit i.val)=f (point i)) :
    CubicEight.bias f=1-(weight m : ℚ)/8 := by
  classical
  have eqcard : (supportPoints f).card=weight m := by
    unfold weight
    apply Finset.card_bij' (fun x _ => index x) (fun i _ => point i)
    · intro x hx
      have hn := he (index x)
      rw [point_index] at hn
      have hne : f x≠0 := mem_supportPoints.mp hx
      have hbit : m.testBit (index x).val=true := by
        cases h : m.testBit (index x).val <;> simp_all [bit]
      simp [hbit]
    · intro i hi
      have hb := (Finset.mem_filter.mp hi).2
      simp [mem_supportPoints,←he i,hb,bit]
    · intro x _; exact point_index x
    · intro i _; exact index_point i
  rw [CubicEight.bias_density,ClassicalCubic.density_support,eqcard]
  norm_num [Space,Point,Fintype.card_pi,ZMod.card]; ring

theorem standard_table (i : Fin 16) : bit ((7918 : ℕ).testBit i.val)=standard (point i) := by
  revert i; decide +kernel

/-- Each nonzero entry encodes the four columns of a change of basis. -/
def witnesses : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 33090, 30113, 0, 17025, 0, 25729, 0, 25217, 37186, 0, 0, 0, 0, 0, 0, 0, 55362, 62753, 0, 60257, 0, 64033, 51523, 0, 0, 42273,
  0, 0, 0, 0, 0, 0, 47170, 62273, 0, 60769, 43346, 0, 0, 64577, 0, 49985, 0, 0, 0, 0, 0, 0, 63554, 55073, 59731, 0, 0, 55841, 0, 52033, 0, 42785,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 33345, 0, 43073, 0, 0, 16770, 47457, 0, 41537, 20866, 0, 0, 0, 0, 0, 0, 59457, 0, 63009, 0, 0, 56146, 63777, 51779, 0, 0, 38433,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 57921, 26002, 0, 0, 0, 29826, 64865, 0, 49729, 0, 60481, 0, 0, 0, 0, 59459, 0, 0, 54817, 0, 0, 63826, 56097, 0, 51777, 0, 46625,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 47169, 0, 33601, 0, 43361, 60754, 0, 0, 0, 64578, 45889, 0, 0, 0, 0, 0, 63553, 0, 59169, 55891, 0, 0, 59681, 0, 0, 52034, 38689,
  0, 0, 0, 0, 0, 26017, 53570, 0, 0, 29825, 0, 17281, 0, 0, 49474, 29569, 0, 0, 0, 0, 55363, 0, 0, 58657, 0, 64097, 0, 60193, 0, 0, 51522, 46369,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33825, 0, 0, 0, 51233, 0, 0, 0, 50209, 64339, 55649, 59986, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 59425, 0, 0, 0, 34337, 0, 0, 51794, 0, 56131, 63809, 0, 58913,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 58401, 0, 0, 51282, 0, 0, 0, 0, 42017, 55635, 64353, 0, 59937,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 59474, 0, 0, 0, 0, 50721, 0, 0, 0, 51745, 63811, 56129, 0, 42529,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55329, 0, 0, 0, 34081, 0, 51553, 0, 0, 60227, 0, 64066, 54561,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 63521, 0, 0, 0, 34593, 52051, 0, 0, 0, 0, 59713, 55874, 63265,
  0, 0, 0, 25761, 0, 0, 45378, 0, 0, 29313, 0, 0, 0, 21121, 41282, 30081, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47186, 0, 0, 0, 0, 58177, 0, 64609, 0, 0, 0, 60737, 43330, 54081, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 54305, 0, 51297, 0, 0, 0, 0, 0, 37921, 59987, 0, 64338, 55585,
  0, 0, 0, 43105, 0, 45633, 0, 0, 0, 0, 29058, 0, 0, 37441, 24962, 47425, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 62497, 51283, 0, 0, 0, 0, 0, 0, 46113, 0, 60001, 55634, 64289,
  0, 0, 29842, 0, 0, 62017, 0, 0, 0, 0, 0, 60513, 0, 53825, 25986, 64833, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55393, 0, 0, 0, 0, 0, 50465, 0, 0, 0, 51489, 64067, 0, 60226, 38177,
  0, 47201, 0, 0, 0, 0, 0, 41793, 0, 0, 64594, 0, 0, 43329, 60738, 37697, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 29857, 0, 0, 0, 0, 61762, 0, 0, 0, 0, 25473, 0, 25985, 57666, 21377, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 63571, 0, 0, 0, 0, 0, 0, 50977, 0, 0, 0, 52001, 0, 55873, 59714, 46881]

def witness (c : Fin 1024) : ℕ := witnesses[c.val]!

def columns (m : ℕ) (j : Fin 4) : Fin 16 := Fin.ofNat 16 (m / 16^j.val)

def act (m n : ℕ) : ℕ :=
  (if n.testBit 0 then (columns m 0).val else 0) ^^^
  (if n.testBit 1 then (columns m 1).val else 0) ^^^
  (if n.testBit 2 then (columns m 2).val else 0) ^^^
  (if n.testBit 3 then (columns m 3).val else 0)

def matrix (m : ℕ) : Space →ₗ[𝔽] Space :=
  ((LinearMap.proj (R:=𝔽) (φ:=fun _ : Fin 4 => 𝔽) 0).smulRight (point (columns m 0))) +
  ((LinearMap.proj (R:=𝔽) (φ:=fun _ : Fin 4 => 𝔽) 1).smulRight (point (columns m 1))) +
  ((LinearMap.proj (R:=𝔽) (φ:=fun _ : Fin 4 => 𝔽) 2).smulRight (point (columns m 2))) +
  ((LinearMap.proj (R:=𝔽) (φ:=fun _ : Fin 4 => 𝔽) 3).smulRight (point (columns m 3)))

theorem index_add (u v : Space) : (index (u+v)).val=(index u).val ^^^ (index v).val := by
  revert u v; decide +kernel

private theorem index_term (j : Fin 4) (v i : Fin 16) :
    (index (point i j • point v)).val=(if i.val.testBit j.val then v.val else 0) := by
  change (index ((if i.val.testBit j.val then (1 : 𝔽) else 0) • point v)).val=_
  split
  · simp [index_point]
  · simp [index]

theorem index_matrix (m : ℕ) (i : Fin 16) : (index (matrix m (point i))).val=act m i.val := by
  simp only [matrix,LinearMap.add_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,index_add,index_term,act]
  rfl

theorem normal_certificate (c : Fin 1024) (hc : weight (table c.val)=10) (i : Fin 16) :
    (table c.val).testBit (act (witness c) i.val)=(7918 : ℕ).testBit i.val := by
  revert i
  revert c
  set_option maxRecDepth 16000 in
  set_option maxHeartbeats 0 in
    decide +kernel

theorem standard_period (a : Space) (h : ∀ x, standard (x+a)=standard x) : a=0 := by
  revert a; decide +kernel

theorem normal_form {q : Space → 𝔽} (hq : HasDegreeLE 2 q) (h0 : q 0=0)
    (hb : CubicEight.bias q= -1/4) : ∃ e : Space ≃ₗ[𝔽] Space, ∀ v, q (e v)=standard v := by
  obtain ⟨c,rfl⟩ := exists_code hq h0
  have hc := bias_table (table_eval c)
  have hw : weight (table c.val)=10 := by exact_mod_cast (show (weight (table c.val) : ℚ)=10 by linarith)
  let M := matrix (witness c)
  have he (x : Space) : eval c (M x)=standard x := by
    obtain ⟨i,rfl⟩ := pointEquiv.surjective x
    change eval c (matrix (witness c) (point i))=standard (point i)
    rw [←point_index (matrix _ _),←table_eval,index_matrix,normal_certificate c hw,standard_table]
  have hi : Function.Injective M := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    apply standard_period
    intro x
    rw [←he,←he,map_add,ha,add_zero]
  exact ⟨LinearEquiv.ofInjectiveOfFinrankEq M hi rfl,he⟩

end AffineEvenCounts.QuadraticFour
