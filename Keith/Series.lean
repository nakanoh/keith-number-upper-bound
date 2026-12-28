module

public import Keith.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace KeithNumber

/-- Each positive integer in the digit block has negative power at most
the negative power of the smallest number in that block. -/
private theorem negative_power_bound {b n k : ℕ} (hb : 2 ≤ b) (hn : b ≤ n)
    (hk : (Nat.digits b n).length = k) {s : ℝ} (hs : 0 < s) :
    (n : ℝ) ^ (-s) ≤ (b : ℝ) ^ s / ((b : ℝ) ^ s) ^ k := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpow := Nat.base_pow_length_digits_le b n hb (by omega)
  rw [hk] at hpow
  have hpow' : (b : ℝ) ^ k ≤ b * (n : ℝ) := by exact_mod_cast hpow
  have h := Real.rpow_le_rpow (pow_nonneg hb'.le k) hpow' hs.le
  rw [← Real.rpow_natCast_mul hb'.le, mul_comm (k : ℝ), Real.rpow_mul_natCast hb'.le,
    Real.mul_rpow hb'.le hn'.le] at h
  rw [Real.rpow_neg hn'.le, ← one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hn' s)
    (pow_pos (Real.rpow_pos_of_pos hb' s) k), one_mul]
  exact h

/-- Convergence follows by summing the bounds for the digit blocks, with geometric ratio
the number of digit quotient choices divided by the base raised to the given power. -/
theorem summable_of_count (b M : ℕ) (hb : 2 ≤ b)
    (hcount : ∀ k : ℕ, 2 ≤ k →
      {N : ℕ | IsKeithNumberBase b N ∧ (Nat.digits b N).length = k}.ncard ≤
        M * (k + 1) * ((b + 1) / 2) ^ k)
    (s : ℝ) (hs : 0 < s) (hr : (((b + 1) / 2 : ℕ) : ℝ) < (b : ℝ) ^ s) :
    Summable (fun n : {N : ℕ // IsKeithNumberBase b N} => (n.val : ℝ) ^ (-s)) := by
  let S (k : ℕ) : Set ℕ := {n | IsKeithNumberBase b n ∧ (Nat.digits b n).length = k}
  have hlt (k n : ℕ) (hn : n ∈ S k) : n < b ^ k := by
    rw [← hn.2]
    exact Nat.lt_base_pow_length_digits hb
  have hfin (k : ℕ) : (S k).Finite := (Set.finite_Iio (b ^ k)).subset (hlt k)
  let q := (b + 1) / 2
  have hc (k : ℕ) : (S k).ncard ≤ M * (k + 1) * q ^ k := by
    by_cases hk : 2 ≤ k
    · exact hcount k hk
    have he : S k = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun n hn => ?_
      have hle := Nat.pow_le_pow_right (show 0 < b by omega) (show k ≤ 1 by omega)
      rw [pow_one] at hle
      exact (not_lt_of_ge hn.1.2.1) ((hlt k n hn).trans_le hle)
    rw [he, Set.ncard_empty]
    exact Nat.zero_le _
  let B := (b : ℝ) ^ s
  let r := (q : ℝ) / B
  have hB : 0 < B := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) s
  have hr0 : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) hB.le
  have hr1 : r < 1 := (div_lt_one hB).mpr hr
  have hg : Summable fun k : ℕ => ((M : ℝ) * B) * (((k : ℝ) + 1) * r ^ k) := by
    have hlin := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖ < 1 by rw [Real.norm_of_nonneg hr0]; exact hr1)
    simpa only [pow_one, add_mul, one_mul] using
      (hlin.add (summable_geometric_of_lt_one hr0 hr1)).mul_left ((M : ℝ) * B)
  have htotal : Summable (fun z : Σ k : ℕ, ↥(S k) => (z.2.val : ℝ) ^ (-s)) := by
    apply (summable_sigma_of_nonneg (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr
    constructor
    · intro k
      let := (hfin k).fintype
      exact (hasSum_fintype _).summable
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ =>
      Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_ hg
    intro k
    let := (hfin k).fintype
    rw [tsum_fintype]
    calc
      _ ≤ Finset.univ.card (α := ↥(S k)) • (B / B ^ k) :=
        Finset.sum_le_card_nsmul _ _ _ (fun n _ =>
          negative_power_bound hb n.property.1.2.1 n.property.2 hs)
      _ = ((S k).ncard : ℝ) * (B / B ^ k) := by
        rw [Finset.card_univ, Set.fintypeCard_eq_ncard, nsmul_eq_mul]
      _ ≤ ((M * (k + 1) * q ^ k : ℕ) : ℝ) * (B / B ^ k) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc k))
          (div_nonneg hB.le (pow_nonneg hB.le _))
      _ = ((M : ℝ) * B) * (((k : ℝ) + 1) * r ^ k) := by
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, r, div_pow]
        simp only [div_eq_mul_inv]
        ac_rfl
  let f : {n : ℕ // IsKeithNumberBase b n} → Σ k : ℕ, ↥(S k) :=
    fun n => ⟨(Nat.digits b n.val).length, n.val, n.property, rfl⟩
  have hf : Function.Injective f := by
    intro n m h
    exact Subtype.ext (congrArg (fun z : Σ k : ℕ, ↥(S k) => z.2.val) h)
  have h := htotal.comp_injective hf
  exact h

end KeithNumber
