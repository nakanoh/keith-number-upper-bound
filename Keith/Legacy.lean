module

public import Keith.Asymptotic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace KeithNumber

/-- Recover the Klazar–Luca bound by splitting the gap to exponent 1 equally
between the logarithm in the new estimate and the square root in the old one. -/
theorem klazar_luca_of_cumulative
    (hc : ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x →
      ({N : ℕ | N ≤ x ∧ IsKeithNumber N}.ncard : ℝ) ≤
        C * (x : ℝ) ^ (Real.log 5 / Real.log 10) * Real.log x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x →
      ({N : ℕ | N ≤ x ∧ IsKeithNumber N}.ncard : ℝ) ≤
        C * ((x : ℝ) / Real.sqrt (Real.log (x : ℝ))) := by
  obtain ⟨C, hC, hbound⟩ := hc
  let r := Real.log 5 / Real.log 10
  let a := (1 - r) / 2
  have h₅ : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have h₁₀ : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hr : 0 < r := div_pos h₅ h₁₀
  have hr' : r < 1 :=
    (div_lt_one h₁₀).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have ha : 0 < a := by unfold a; linarith
  have ha' : a ≤ 1 := by unfold a; linarith
  refine ⟨C / a ^ 2, by positivity, ?_⟩
  intro x hx
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hx0 : 0 < (x : ℝ) := lt_trans zero_lt_one hx1
  have hlog := Real.log_pos hx1
  have hlarge : Real.log x + 1 ≤ (x : ℝ) ^ a / a := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 a)
    rw [Real.log_rpow hx0] at h
    rw [le_div_iff₀ ha]
    linarith
  have h₁ : Real.log x ≤ (x : ℝ) ^ a / a := by linarith
  have h₂ : Real.sqrt (Real.log x) ≤ (x : ℝ) ^ a / a := by
    refine le_trans ?_ hlarge
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_nonneg (Real.log x)]⟩
  have hpow : (x : ℝ) ^ r * (x : ℝ) ^ a * (x : ℝ) ^ a = x := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, show r + a + a = 1 by unfold a; ring1,
      Real.rpow_one]
  apply le_trans (hbound x hx)
  rw [← mul_div_assoc, le_div_iff₀ (Real.sqrt_pos.mpr hlog)]
  calc
    _ ≤ C * (x : ℝ) ^ r * ((x : ℝ) ^ a / a) * ((x : ℝ) ^ a / a) := by gcongr
    _ = C / a ^ 2 * ((x : ℝ) ^ r * (x : ℝ) ^ a * (x : ℝ) ^ a) := by
      rw [div_eq_mul_inv C, ← inv_pow]
      ring1
    _ = _ := by rw [hpow]

end KeithNumber
