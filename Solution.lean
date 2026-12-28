module

public import Keith.Coding
public import Keith.Legacy
public import Keith.Series

@[expose] public section

namespace KeithNumber

/-- Each k-digit block is finite. Half the alphabet, rounded up, suffices
for each digit, with a factor for parity count and one for the time residue. -/
theorem keith_count_base (b k M : ℕ) (hb : 2 ≤ b) (hk : 2 ≤ k) (hM : 0 < M)
    (hf : 2 * b ≤ Nat.fib (M + 1)) :
    {N : ℕ | IsKeithNumberBase b N ∧ (Nat.digits b N).length = k}.Finite ∧
    {N : ℕ | IsKeithNumberBase b N ∧ (Nat.digits b N).length = k}.ncard ≤
      M * (k + 1) * ((b + 1) / 2) ^ k := by
  exact code_bound b k M hb hk hM hf

/-- Decimal bound for every k at least two, using F₈ = 21. -/
theorem keith_count_decimal (k : ℕ) (hk : 2 ≤ k) :
    {N : ℕ | IsKeithNumber N ∧ (Nat.digits 10 N).length = k}.ncard ≤
      7 * (k + 1) * 5 ^ k := by
  exact (keith_count_base 10 k 7 (by decide) hk (by decide) (by decide)).2

/-- Ternary bound with F₆ = 8. -/
theorem keith_count_ternary (k : ℕ) (hk : 2 ≤ k) :
    {N : ℕ | IsKeithNumberBase 3 N ∧ (Nat.digits 3 N).length = k}.ncard ≤
      5 * (k + 1) * 2 ^ k := by
  exact (keith_count_base 3 k 5 (by decide) hk (by decide) (by decide)).2

/-- In binary the quotient vector has just one possible value. -/
theorem keith_count_binary (k : ℕ) (hk : 2 ≤ k) :
    {N : ℕ | IsKeithNumberBase 2 N ∧ (Nat.digits 2 N).length = k}.ncard ≤
      4 * (k + 1) := by
  have h := (keith_count_base 2 k 4 (by decide) hk (by decide) (by decide)).2
  simpa only [show (2 + 1) / 2 = (1 : ℕ) by decide, one_pow, mul_one] using h

/-- Compare the two numerical bounds and their exponents. -/
theorem keith_bound_improvement :
    (∀ k : ℕ, 2 ≤ k → 7 * (k + 1) * 5 ^ k < 1440 * k ^ 2 * 8 ^ k) ∧
    Real.log 5 / Real.log 10 < Real.log 8 / Real.log 10 := by
  constructor
  · intro k hk
    have hc : 7 * (k + 1) < 1440 * k ^ 2 := by
      rw [sq]
      have := Nat.le_mul_self k
      omega
    exact (Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos (by decide : 0 < 5))).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) k))
  · exact div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num))
      (Real.log_pos (by norm_num))

/-- Cumulative count with the new exponent, uniformly from x = 2. -/
theorem keith_counting_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x →
      ({N : ℕ | N ≤ x ∧ IsKeithNumber N}.ncard : ℝ) ≤
        C * (x : ℝ) ^ (Real.log 5 / Real.log 10) * Real.log x := by
  exact cumulative_of_count keith_count_decimal

/-- The original counting statement from Formal Conjectures follows as a corollary. -/
theorem klazar_luca_keith_counting_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x →
      ({N : ℕ | N ≤ x ∧ IsKeithNumber N}.ncard : ℝ) ≤
        C * ((x : ℝ) / Real.sqrt (Real.log (x : ℝ))) := by
  exact klazar_luca_of_cumulative keith_counting_bound

/-- For decimal Keith numbers every real power strictly above log₁₀ 5 suffices. -/
theorem keith_negative_powers_summable (s : ℝ) (hs : Real.log 5 / Real.log 10 < s) :
    Summable (fun n : {N : ℕ // IsKeithNumber N} => (n.val : ℝ) ^ (-s)) := by
  have hl : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hs0 : 0 < s := (div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 5)) hl).trans hs
  have h5 : (5 : ℝ) < 10 ^ s := by
    rw [← Real.log_lt_log_iff (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _),
      Real.log_rpow (by norm_num)]
    exact (div_lt_iff₀ hl).mp hs
  have h := summable_of_count 10 7 (by decide) keith_count_decimal s hs0 (by norm_num; exact h5)
  exact h

/-- The reciprocal series converges in every fixed base at least two. -/
theorem keith_reciprocals_summable (b : ℕ) (hb : 2 ≤ b) :
    Summable (fun n : {N : ℕ // IsKeithNumberBase b N} => (n.val : ℝ)⁻¹) := by
  have hf : 2 * b ≤ Nat.fib (2 * b + 1) := by
    have := Nat.le_fib_add_one (2 * b + 1)
    omega
  have h := summable_of_count b (2 * b) hb
    (fun k hk => (keith_count_base b k (2 * b) hb hk (by omega) hf).2)
    1 zero_lt_one (by rw [Real.rpow_one]; exact Nat.cast_lt.mpr (by omega))
  simpa only [Real.rpow_neg_one] using h

end KeithNumber
