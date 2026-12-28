module

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Counting Keith numbers

These are independent Comparator statements. Only Mathlib is imported.
The definitions below are copied from the pinned Formal Conjectures file.
The exponent is a proven upper bound. Decimal infinitude remains open.
-/

@[expose] public section

namespace KeithNumber

/-- Advances the sliding $k$-term recurrence window by dropping its oldest entry and appending the
window sum. -/
def keithWindowStep (w : List ℕ) : List ℕ :=
  w.tail ++ [w.sum]

/-- Predicate asserting that $N \ge b$ in base $b \ge 2$ appears in the $k$-step recurrence seeded
by its base-$b$ digits (most-significant digit first). -/
def IsKeithNumberBase (b N : ℕ) : Prop :=
  2 ≤ b ∧ b ≤ N ∧
    ∃ m : ℕ, 1 ≤ m ∧ ((keithWindowStep^[m]) (Nat.digits b N).reverse).getLast? = some N

/-- Base-$10$ Keith integers (`OEIS A007629`), requiring $N \ge 10$ to exclude single-digit
integers. -/
abbrev IsKeithNumber : ℕ → Prop := IsKeithNumberBase 10

-- Only the deliberate statement holes in this independent module use this option.
set_option warn.sorry false

/-- Each k-digit block is finite. Half the alphabet, rounded up, suffices
for each digit, with a factor for parity count and one for the time residue. -/
theorem keith_count_base (b k M : ℕ) (hb : 2 ≤ b) (hk : 2 ≤ k) (hM : 0 < M)
    (hf : 2 * b ≤ Nat.fib (M + 1)) :
    {N : ℕ | IsKeithNumberBase b N ∧ (Nat.digits b N).length = k}.Finite ∧
    {N : ℕ | IsKeithNumberBase b N ∧ (Nat.digits b N).length = k}.ncard ≤
      M * (k + 1) * ((b + 1) / 2) ^ k := by
  sorry

/-- Decimal bound for every k at least two, using F₈ = 21. -/
theorem keith_count_decimal (k : ℕ) (hk : 2 ≤ k) :
    {N : ℕ | IsKeithNumber N ∧ (Nat.digits 10 N).length = k}.ncard ≤
      7 * (k + 1) * 5 ^ k := by
  sorry

/-- Ternary bound with F₆ = 8. -/
theorem keith_count_ternary (k : ℕ) (hk : 2 ≤ k) :
    {N : ℕ | IsKeithNumberBase 3 N ∧ (Nat.digits 3 N).length = k}.ncard ≤
      5 * (k + 1) * 2 ^ k := by
  sorry

/-- In binary the quotient vector has just one possible value. -/
theorem keith_count_binary (k : ℕ) (hk : 2 ≤ k) :
    {N : ℕ | IsKeithNumberBase 2 N ∧ (Nat.digits 2 N).length = k}.ncard ≤
      4 * (k + 1) := by
  sorry

/-- Compare the two numerical bounds and their exponents. -/
theorem keith_bound_improvement :
    (∀ k : ℕ, 2 ≤ k → 7 * (k + 1) * 5 ^ k < 1440 * k ^ 2 * 8 ^ k) ∧
    Real.log 5 / Real.log 10 < Real.log 8 / Real.log 10 := by
  sorry

/-- Cumulative count with the new exponent, uniformly from x = 2. -/
theorem keith_counting_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x →
      ({N : ℕ | N ≤ x ∧ IsKeithNumber N}.ncard : ℝ) ≤
        C * (x : ℝ) ^ (Real.log 5 / Real.log 10) * Real.log x := by
  sorry

/-- The original counting statement from Formal Conjectures follows as a corollary. -/
theorem klazar_luca_keith_counting_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x →
      ({N : ℕ | N ≤ x ∧ IsKeithNumber N}.ncard : ℝ) ≤
        C * ((x : ℝ) / Real.sqrt (Real.log (x : ℝ))) := by
  sorry

/-- For decimal Keith numbers every real power strictly above log₁₀ 5 suffices. -/
theorem keith_negative_powers_summable (s : ℝ) (hs : Real.log 5 / Real.log 10 < s) :
    Summable (fun n : {N : ℕ // IsKeithNumber N} => (n.val : ℝ) ^ (-s)) := by
  sorry

/-- The reciprocal series converges in every fixed base at least two. -/
theorem keith_reciprocals_summable (b : ℕ) (hb : 2 ≤ b) :
    Summable (fun n : {N : ℕ // IsKeithNumberBase b N} => (n.val : ℝ)⁻¹) := by
  sorry

end KeithNumber
