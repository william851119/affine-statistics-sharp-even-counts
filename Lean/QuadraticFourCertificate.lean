module

public import QuadraticFourTable

/-! Kernel evaluations for the ten anisotropic planes of the standard
elliptic quadratic on four binary coordinates. -/

@[expose] public section
namespace AffineEvenCounts.QuadraticFour.Certificate
abbrev Row := Fin 16 × Fin 16

def same (m : ℕ) (p : Row) : Prop :=
  m.testBit p.1.val=m.testBit p.2.val ∧ m.testBit p.2.val=m.testBit (p.1.val ^^^ p.2.val)

instance (m : ℕ) (p : Row) : Decidable (same m p) := inferInstanceAs (Decidable (_ ∧ _))

def rows : Finset Row := Finset.univ.filter (fun p : Row=>
    p.1≠0 ∧ p.2≠0 ∧ p.1≠p.2 ∧ same 7918 p)

theorem rows_card : rows.card=60 := by decide +kernel

def hyperplaneTable (m : Fin 16) : ℕ :=
  (if m.val.testBit 0 then 43690 else 0) ^^^ (if m.val.testBit 1 then 52428 else 0) ^^^
  (if m.val.testBit 2 then 61680 else 0) ^^^ (if m.val.testBit 3 then 65280 else 0)

theorem hyperplane_count (m : Fin 16) (hm : m≠0) : (rows.filter (fun p=>
    (hyperplaneTable m).testBit p.1.val=false ∧ (hyperplaneTable m).testBit p.2.val=false)).card≤24 := by
  revert m
  set_option maxHeartbeats 0 in decide +kernel

def colors (m : ℕ) : ℕ := (rows.filter (same m)).card

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem coloring_count (c : Fin 1024) (h0 : table c.val≠0) (hq : table c.val≠7918)
    (hw : weight (table c.val)≠12) (hw' : weight ((table c.val) ^^^ 7918)≠12) :
    colors (table c.val)≤30 := by
  revert c
  decide +kernel

end AffineEvenCounts.QuadraticFour.Certificate
