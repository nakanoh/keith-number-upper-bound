module

public import Keith.Basic
public import Mathlib.Data.List.Forall2

@[expose] public section

namespace KeithNumber

private theorem term_next (w : List ℕ) (t : ℕ) :
    term w (t + 1) = term (keithWindowStep w) t := by
  rw [term, Function.iterate_succ_apply, term]

private theorem sum_compare {v w : List ℕ}
    (h : List.Forall₂ (fun a b => a ≤ 2 * b) v w) : v.sum ≤ 2 * w.sum := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    simp only [List.sum_cons]
    omega

/-- With no seed digits left, summing a window preserves the entrywise comparison. -/
private theorem generated_compare {v w : List ℕ}
    (h : List.Forall₂ (fun a b => a ≤ 2 * b) v w) (t : ℕ) :
    term v t ≤ 2 * term w t := by
  induction t generalizing v w with
  | zero => exact sum_compare h
  | succ t ih =>
    rw [term_next, term_next]
    apply ih
    have ht : List.Forall₂ (fun a b => a ≤ 2 * b) v.tail w.tail := by
      cases h with
      | nil => exact .nil
      | cons _ h => exact h
    exact List.rel_append ht (.cons (sum_compare h) .nil)

/-- Split each window into unconsumed digits and the generated suffix.
At the second term the scale is the digit sum. Each step doubles the scale
while the suffix sum stays above it and the whole sum stays below twice it. -/
private theorem initial_compare {x y v w : List ℕ} (p : ℕ)
    (hlen : x.length = y.length)
    (hu : (x ++ v).sum ≤ 2 * p) (hl : p ≤ w.sum)
    (h : List.Forall₂ (fun a b => a ≤ 2 * b) v w) (t : ℕ) :
    term (x ++ v) t ≤ 2 * term (y ++ w) t := by
  induction t generalizing x y v w p with
  | zero =>
    change (x ++ v).sum ≤ 2 * (y ++ w).sum
    simp only [List.sum_append] at hu ⊢
    omega
  | succ t ih =>
    cases x with
    | nil =>
      have hy : y = [] := List.length_eq_zero_iff.mp hlen.symm
      subst y
      exact generated_compare h (t + 1)
    | cons a x =>
      cases y with
      | nil => simp at hlen
      | cons b y =>
        have hc : ((a :: x) ++ v).sum ≤ 2 * ((b :: y) ++ w).sum := by
          simp only [List.sum_append] at hu ⊢
          omega
        rw [term_next, term_next]
        simp only [keithWindowStep, List.cons_append, List.tail_cons, List.append_assoc]
        refine ih (2 * p) (by simpa using hlen) ?_ ?_ (List.rel_append h (.cons hc .nil))
        · simp only [List.sum_append, List.sum_cons, List.sum_nil] at hu ⊢
          omega
        · simp only [List.sum_append, List.sum_cons, List.sum_nil]
          omega

/-- Windows with a common digit sum have generated terms within a factor of two. -/
theorem term_compare {v w : List ℕ} (hlen : v.length = w.length) (hk : 2 ≤ v.length)
    (hs : v.sum = w.sum) (t : ℕ) : term v t ≤ 2 * term w t := by
  cases t with
  | zero =>
    change v.sum ≤ 2 * w.sum
    omega
  | succ t =>
    rw [term_next, term_next]
    apply initial_compare v.sum
    · simp [hlen]
    · cases v with
      | nil => simp at hk
      | cons a x =>
        simp only [List.tail_cons, List.sum_append, List.sum_cons, List.sum_nil]
        omega
    · simp [hs]
    · exact .cons (by omega) .nil

private theorem term_mono (w : List ℕ) : Monotone (term w) := by
  apply monotone_nat_of_le_succ
  intro t
  simp only [term, Function.iterate_succ_apply', keithWindowStep, List.sum_append,
    List.sum_cons, List.sum_nil]
  omega

private theorem long_window {w : List ℕ} (hk : 2 ≤ w.length) (s : ℕ) :
    2 ≤ (keithWindowStep^[s] w).length := by
  induction s with
  | zero => exact hk
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    simp only [keithWindowStep, List.length_append, List.length_tail, List.length_cons,
      List.length_nil]
    omega

private theorem two_terms {w : List ℕ} (hk : 2 ≤ w.length) (s : ℕ) :
    term w s + term w (s + 1) ≤ term w (s + 2) := by
  have h := long_window hk s
  simp only [term, Function.iterate_succ_apply']
  generalize keithWindowStep^[s] w = u at h ⊢
  rcases u with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp at h
  · simp at h
  · simp only [keithWindowStep, List.tail_cons, List.cons_append, List.sum_append,
      List.sum_cons, List.sum_nil]
    omega

/-- The last two generated values still belong to the next window, so their
sum gives the Fibonacci lower bound, including the initial offsets zero and one. -/
theorem term_growth {w : List ℕ} (hk : 2 ≤ w.length) (t m u : ℕ) (h : t + m ≤ u) :
    Nat.fib (m + 1) * term w t ≤ term w u := by
  apply le_trans _ (term_mono w h)
  clear h u
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [Nat.fib_two, one_mul]
    exact term_mono w (by omega)
  | more m a b =>
    rw [show m + 2 + 1 = m + 1 + 2 by omega, Nat.fib_add_two, add_mul,
      ← add_assoc t m 2]
    rw [← add_assoc t m 1] at b
    exact le_trans (Nat.add_le_add a b) (two_terms hk (t + m))

end KeithNumber
