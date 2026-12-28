module

public import Keith.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace KeithNumber

private theorem two_le_decimal_length {N : ℕ} (hN : IsKeithNumber N) :
    2 ≤ (Nat.digits 10 N).length := by
  apply (Nat.lt_digits_length_iff (b := 10) (k := 1) (by decide) N).mpr
  simpa using hN.2.1

/-- Sum the decimal bounds through length K, keeping the factor 35/4 exact. -/
private theorem count_through_length
    (hcount : ∀ k : ℕ, 2 ≤ k →
      {N : ℕ | IsKeithNumber N ∧ (Nat.digits 10 N).length = k}.ncard ≤ 7 * (k + 1) * 5 ^ k)
    (K : ℕ) :
    4 * {N : ℕ | IsKeithNumber N ∧ (Nat.digits 10 N).length ≤ K}.ncard ≤
      35 * (K + 1) * 5 ^ K := by
  let block (k : ℕ) := {N : ℕ | IsKeithNumber N ∧ (Nat.digits 10 N).length ≤ k}
  change 4 * (block K).ncard ≤ _
  induction K with
  | zero =>
    have h : block 0 = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro N hN
      exact (two_le_decimal_length hN.1).not_gt (Nat.lt_of_le_of_lt hN.2 (by decide))
    rw [h, Set.ncard_empty, mul_zero]
    exact Nat.zero_le _
  | succ k ih =>
    let last := {N : ℕ | IsKeithNumber N ∧ (Nat.digits 10 N).length = k + 1}
    have split : block (k + 1) = block k ∪ last := by
      ext N
      simp only [block, last, Set.mem_ofPred_eq, Set.mem_union]
      rw [← and_or_left]
      exact and_congr_right fun _ => by omega
    have bound : last.ncard ≤ 7 * (k + 1 + 1) * 5 ^ (k + 1) := by
      by_cases h : 2 ≤ k + 1
      · exact hcount _ h
      have hlast : last = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro N hN
        exact h (hN.2 ▸ two_le_decimal_length hN.1)
      rw [hlast, Set.ncard_empty]
      exact Nat.zero_le _
    rw [split]
    calc
      _ ≤ 4 * ((block k).ncard + last.ncard) :=
        Nat.mul_le_mul_left _ (Set.ncard_union_le _ _)
      _ ≤ 35 * (k + 1) * 5 ^ k + 4 * (7 * (k + 1 + 1) * 5 ^ (k + 1)) := by
        rw [mul_add]
        exact Nat.add_le_add ih (Nat.mul_le_mul_left _ bound)
      _ ≤ 35 * (k + 1 + 1) * 5 ^ (k + 1) := by
        rw [pow_succ]
        linarith [Nat.zero_le (5 ^ k)]

/-- The exponent log(5)/log(10) with a single logarithmic factor, for all x ≥ 2. -/
theorem cumulative_of_count
    (hcount : ∀ k : ℕ, 2 ≤ k →
      {N : ℕ | IsKeithNumber N ∧ (Nat.digits 10 N).length = k}.ncard ≤ 7 * (k + 1) * 5 ^ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x →
      ({N : ℕ | N ≤ x ∧ IsKeithNumber N}.ncard : ℝ) ≤
        C * (x : ℝ) ^ (Real.log 5 / Real.log 10) * Real.log x := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₅ : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have h₁₀ : 0 < Real.log 10 := Real.log_pos (by norm_num)
  refine ⟨525 / (4 * Real.log 2), by positivity, ?_⟩
  intro x hx
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : 0 < (x : ℝ) := by linarith
  have hxne : x ≠ 0 := by omega
  let t := Nat.log 10 x
  have hd : (Nat.digits 10 x).length = t + 1 := Nat.length_digits 10 x (by decide) hxne
  have hsub : {N : ℕ | N ≤ x ∧ IsKeithNumber N} ⊆
      {N : ℕ | IsKeithNumber N ∧ (Nat.digits 10 N).length ≤ t + 1} := by
    intro N hN
    exact ⟨hN.2, (Nat.le_length_digits_le 10 N x hN.1).trans_eq hd⟩
  have hfin : {N : ℕ | IsKeithNumber N ∧ (Nat.digits 10 N).length ≤ t + 1}.Finite :=
    (Set.finite_Iio (10 ^ (t + 1) : ℕ)).subset fun N hN =>
      (Nat.digits_length_le_iff (by decide : 1 < 10) N).mp hN.2
  have hn := (Nat.mul_le_mul_left 4 (Set.ncard_le_ncard hsub hfin)).trans
    (count_through_length hcount (t + 1))
  have hreal : 4 * ({N : ℕ | N ≤ x ∧ IsKeithNumber N}.ncard : ℝ) ≤
      35 * ((t : ℝ) + 1 + 1) * 5 ^ (t + 1) := by exact_mod_cast hn
  have hp : (10 : ℝ) ^ t ≤ x := by exact_mod_cast Nat.pow_log_le_self 10 hxne
  have ht := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at ht
  have hpow : (5 : ℝ) ^ t ≤ (x : ℝ) ^ (Real.log 5 / Real.log 10) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_rpow hx0,
      div_mul_eq_mul_div, le_div_iff₀ h₁₀]
    nlinarith [mul_le_mul_of_nonneg_left ht h₅.le]
  have ht' : (t : ℝ) + 1 + 1 ≤ 3 * Real.log x / Real.log 2 := by
    rw [le_div_iff₀ h₂]
    have hsmall : Real.log 2 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
    have htx := (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg t)).trans ht
    linarith [Real.log_le_log (by norm_num) hx']
  rw [pow_succ] at hreal
  calc
    _ ≤ 35 / 4 * ((t : ℝ) + 1 + 1) * ((5 : ℝ) ^ t * 5) := by linarith
    _ ≤ 35 / 4 * (3 * Real.log x / Real.log 2) *
        ((x : ℝ) ^ (Real.log 5 / Real.log 10) * 5) := by gcongr
    _ = _ := by ring

end KeithNumber
