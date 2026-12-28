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

/-- Zero-based index into the generated terms. The first window sum has index zero. -/
def term (w : List ℕ) (t : ℕ) : ℕ := (keithWindowStep^[t] w).sum

end KeithNumber
