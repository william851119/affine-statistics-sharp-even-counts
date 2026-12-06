module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! The two finite rank-product expressions in the manuscripts have the same
value. The proof uses only finite products over the rationals. -/

@[expose] public section

namespace AffineSixteen.RankProducts

/-- The ordered-basis probability, definitionally the same product as
the `beta` in the challenge statements. -/
def basisProbability (r c : ℕ) : ℚ :=
  ∏ i ∈ Finset.range c, (1 - (2 : ℚ) ^ i / (2 : ℚ) ^ r)

/-- Consecutive factors with exponents `k+1, …, k+len`. In particular
`factorBlock k (d-k)` is the manuscript's `C(d,k)`. -/
def factorBlock (k len : ℕ) : ℚ :=
  ∏ i ∈ Finset.range len, (1 - 1 / (2 : ℚ) ^ (k + i + 1))

theorem basisProbability_pos {r c : ℕ} (hc : c ≤ r) : 0 < basisProbability r c := by
  refine Finset.prod_pos fun i hi => sub_pos.mpr ?_
  exact (div_lt_one₀ (by positivity)).mpr
    (pow_lt_pow_right₀ (by norm_num) ((Finset.mem_range.mp hi).trans_le hc))

theorem basisProbability_eq_block (k len : ℕ) :
    basisProbability (k + len) len = factorBlock k len := by
  induction len with
  | zero => simp [basisProbability, factorBlock]
  | succ len ih =>
    unfold basisProbability factorBlock
    rw [Finset.prod_range_succ', Finset.prod_range_succ]
    simp only [pow_zero]
    apply congrArg₂ (· * ·)
    · change _ = factorBlock k len
      rw [← ih]
      unfold basisProbability
      apply Finset.prod_congr rfl
      intro i _
      rw [show k + (len + 1) = (k + len) + 1 by omega,
        pow_succ (2 : ℚ) i, pow_succ (2 : ℚ) (k + len)]
      congr 1
      field_simp
    · rfl

theorem factorBlock_append (k a b : ℕ) :
    factorBlock k (a + b) = factorBlock k a * factorBlock (k + a) b := by
  unfold factorBlock
  simpa only [Nat.add_assoc] using
    Finset.prod_range_add (fun i => 1 - 1 / (2 : ℚ) ^ (k + i + 1)) a b

/-- In codimension coordinates, `t = d-k`, `c = n-d`. Cross-multiplying
the two rank probabilities collects the same `t+c` consecutive factors. -/
theorem quotient_swap (k c t : ℕ) :
    basisProbability (k + c) c / basisProbability (k + t + c) c =
      basisProbability (k + t) t / basisProbability (k + c + t) t := by
  apply (div_eq_div_iff (basisProbability_pos (by omega)).ne'
    (basisProbability_pos (by omega)).ne').mpr
  simp only [basisProbability_eq_block, ← factorBlock_append, Nat.add_comm c t]

/-- For every `0 ≤ k ≤ d ≤ n`, the codimension quotient used in the
challenge equals `C(d,k) / η(n,d-k)` in equation (2) of the every-even-count
manuscript. -/
theorem codimension_quotient_eq {n d k : ℕ} (hkd : k ≤ d) (hdn : d ≤ n) :
    basisProbability (n - d + k) (n - d) / basisProbability n (n - d) =
      factorBlock k (d - k) / basisProbability n (d - k) := by
  have h := quotient_swap k (n - d) (d - k)
  rw [basisProbability_eq_block k (d - k)] at h
  convert h using 2 <;> congr 1 <;> omega

end AffineSixteen.RankProducts
