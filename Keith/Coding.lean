module

public import Keith.Growth
public import Keith.Sign
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace KeithNumber

/-- An occurrence at step t+1 is precisely the sum of the window at index t. -/
private theorem exists_hit {b x : ℕ} (h : IsKeithNumberBase b x) :
    ∃ t : ℕ, term (Nat.digits b x).reverse t = x := by
  obtain ⟨m, hm, hx⟩ := h.2.2
  cases m with
  | zero => omega
  | succ t =>
    refine ⟨t, ?_⟩
    rw [Function.iterate_succ_apply', keithWindowStep, List.getLast?_concat] at hx
    exact Option.some.inj hx

/-- A strictly later time with the same residue is at least M steps later. -/
private theorem residue_gap {t u M : ℕ} (hlt : t < u)
    (hr : (t + 1) % M = (u + 1) % M) : t + M ≤ u := by
  have ht := Nat.mod_add_div (t + 1) M
  have hu := Nat.mod_add_div (u + 1) M
  have hd : (t + 1) / M < (u + 1) / M := by
    by_contra! he
    have := Nat.mul_le_mul_left M he
    omega
  have ha := Nat.mul_le_mul_left M hd
  rw [Nat.mul_succ] at ha
  omega

/-- A gap of M would force the later number to be at least b times
the earlier one, contradicting the common digit length. -/
private theorem not_later {b M x y t u : ℕ} (hb : 2 ≤ b)
    (hf : 2 * b ≤ Nat.fib (M + 1)) (hx : b ≤ x)
    (hk : 2 ≤ (Nat.digits b x).length)
    (hlen : (Nat.digits b x).length = (Nat.digits b y).length)
    (hs : (Nat.digits b x).reverse.sum = (Nat.digits b y).reverse.sum)
    (ht : term (Nat.digits b x).reverse t = x)
    (hu : term (Nat.digits b y).reverse u = y)
    (hr : (t + 1) % M = (u + 1) % M) : u ≤ t := by
  by_contra! hlt
  have hv : 2 ≤ (Nat.digits b x).reverse.length := by simpa using hk
  have hw : 2 ≤ (Nat.digits b y).reverse.length := by simpa [← hlen] using hk
  have hcompare := term_compare (by simpa only [List.length_reverse] using hlen) hv hs t
  have hgrowth := term_growth hw t M u (residue_gap hlt hr)
  have bound : b * x ≤ y := by
    calc
      b * x = b * term (Nat.digits b x).reverse t := by rw [ht]
      _ ≤ b * (2 * term (Nat.digits b y).reverse t) := Nat.mul_le_mul_left _ hcompare
      _ = 2 * b * term (Nat.digits b y).reverse t := by rw [← mul_assoc, mul_comm b 2]
      _ ≤ Nat.fib (M + 1) * term (Nat.digits b y).reverse t := Nat.mul_le_mul_right _ hf
      _ ≤ y := hgrowth.trans_eq hu
  have hsmall : y < b ^ (Nat.digits b x).length := by
    rw [hlen]
    exact Nat.lt_base_pow_length_digits hb
  exact hsmall.not_ge ((Nat.base_pow_length_digits_le b x hb (by omega)).trans bound)

/-- Sum of parities counts the digits that have odd value. -/
private def oddCount (w : List ℕ) : ℕ := (w.map (· % 2)).sum

private theorem oddCount_le (w : List ℕ) : oddCount w ≤ w.length := by
  induction w with
  | nil => simp [oddCount]
  | cons d w ih =>
    simp only [oddCount, List.map_cons, List.length_cons, List.sum_cons] at *
    omega

private theorem sum_recover (w : List ℕ) :
    w.sum = 2 * (w.map (· / 2)).sum + oddCount w := by
  induction w with
  | nil => simp [oddCount]
  | cons d w ih =>
    simp only [oddCount, List.map_cons, List.sum_cons] at *
    omega

private abbrev Block (b k : ℕ) :=
  {N : ℕ // IsKeithNumberBase b N ∧ (Nat.digits b N).length = k}

private abbrev Code (b k M : ℕ) :=
  Fin M × Fin (k + 1) × (Fin k → Fin ((b + 1) / 2))

private def seed {b k : ℕ} (x : Block b k) : List ℕ := (Nat.digits b x.val).reverse

private theorem seed_length {b k : ℕ} (x : Block b k) : (seed x).length = k := by
  rw [seed, List.length_reverse, x.property.2]

private noncomputable def hit {b k : ℕ} (x : Block b k) : ℕ :=
  (exists_hit x.property.1).choose

private theorem hit_eq {b k : ℕ} (x : Block b k) :
    term (seed x) (hit x) = x.val := (exists_hit x.property.1).choose_spec

private def quotients {b k : ℕ} (x : Block b k) (i : Fin k) : Fin ((b + 1) / 2) :=
  let j : Fin (seed x).length := ⟨i.val, by rw [seed_length]; exact i.isLt⟩
  ⟨(seed x)[j.val] / 2, by
    have hd : (seed x)[j.val] < b :=
      Nat.digits_lt_base x.property.1.1 (List.mem_reverse.mp (List.getElem_mem _))
    omega⟩

private theorem quotients_eq {b k : ℕ} {x y : Block b k}
    (h : quotients x = quotients y) :
    (seed x).map (· / 2) = (seed y).map (· / 2) := by
  apply List.ext_getElem (by simp only [List.length_map, seed_length])
  intro i hi _
  have hi' : i < k := by simpa only [List.length_map, seed_length] using hi
  rw [List.getElem_map, List.getElem_map]
  exact congrArg Fin.val (congrFun h ⟨i, hi'⟩)

/-- The residue is taken at the original one-based occurrence time. -/
private noncomputable def encode {b k M : ℕ} (hM : 0 < M) (x : Block b k) : Code b k M :=
  (⟨(hit x + 1) % M, Nat.mod_lt _ hM⟩,
   ⟨oddCount (seed x), Nat.lt_succ_of_le ((oddCount_le _).trans_eq (seed_length x))⟩,
   quotients x)

private theorem encode_injective {b k M : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) (hM : 0 < M)
    (hf : 2 * b ≤ Nat.fib (M + 1)) :
    Function.Injective (encode (b := b) (k := k) hM) := by
  intro x y he
  have hr : (hit x + 1) % M = (hit y + 1) % M := congrArg (fun z => z.1.val) he
  have ho : oddCount (seed x) = oddCount (seed y) := congrArg (fun z => z.2.1.val) he
  have hq := quotients_eq (x := x) (y := y) (congrArg (fun z => z.2.2) he)
  have hs : (seed x).sum = (seed y).sum := by rw [sum_recover, sum_recover (seed y), hq, ho]
  have hl := x.property.2.trans y.property.2.symm
  have htime : hit x = hit y := by
    apply le_antisymm
    · exact not_later hb hf y.property.1.2.1 (hk.trans_eq y.property.2.symm)
        hl.symm hs.symm (hit_eq y) (hit_eq x) hr.symm
    · exact not_later hb hf x.property.1.2.1 (hk.trans_eq x.property.2.symm)
        hl hs (hit_eq x) (hit_eq y) hr
  apply Subtype.ext
  rcases lt_trichotomy x.val y.val with h | h | h
  · have hle : term (seed y) (hit y) ≤ term (seed x) (hit y) :=
      term_le_of_digits hb h hl.symm hs.symm hq.symm _
    rw [hit_eq, ← htime, hit_eq] at hle
    exact (h.not_ge hle).elim
  · exact h
  · have hle : term (seed x) (hit x) ≤ term (seed y) (hit x) :=
      term_le_of_digits hb h hl hs hq _
    rw [hit_eq, htime, hit_eq] at hle
    exact (h.not_ge hle).elim

/-- Finiteness and the cardinality bound follow from the same explicit injection. -/
theorem code_bound (b k M : ℕ) (hb : 2 ≤ b) (hk : 2 ≤ k) (hM : 0 < M)
    (hf : 2 * b ≤ Nat.fib (M + 1)) :
    {N : ℕ | IsKeithNumberBase b N ∧ (Nat.digits b N).length = k}.Finite ∧
    {N : ℕ | IsKeithNumberBase b N ∧ (Nat.digits b N).length = k}.ncard ≤
      M * (k + 1) * ((b + 1) / 2) ^ k := by
  have hinj := encode_injective hb hk hM hf
  refine ⟨Finite.of_injective _ hinj, ?_⟩
  rw [← Nat.card_coe_set_eq]
  apply (Nat.card_le_card_of_injective _ hinj).trans
  rw [Nat.card_eq_fintype_card]
  simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_assoc, le_refl]

end KeithNumber
