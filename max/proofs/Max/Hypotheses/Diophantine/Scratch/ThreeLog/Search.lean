import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Descent

/-! # Exhaustive finite search for the five-prime equation

For each of the 616 triples at 5, 7 and 11, form the sum and both truncated
differences. A solution must yield its positive first block among these three
numbers. Bounded division by 2 and then by 3 recovers both exponents exactly
on the proven range. Completeness does not assume correctness of the output
for inputs outside that range.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Search

open Equation

set_option autoImplicit false

abbrev Tuple := ℕ × ℕ × ℕ × ℕ × ℕ

/-- Remove up to a specified number of factors, retaining the count and quotient. -/
def strip (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, x => (0, x)
  | n + 1, x =>
    if x % p = 0 then
      let r := strip p n (x / p)
      (r.1 + 1, r.2)
    else (0, x)

variable {p n k t a b c d e : ℕ}

theorem remove (hp : 0 < p) (ht : ¬p ∣ t) (hk : k ≤ n) :
    strip p n (p ^ k * t) = (k, t) := by
  induction n generalizing k with
  | zero =>
    rw [show k = 0 by omega, pow_zero, one_mul]
    rfl
  | succ n ih =>
    cases k with
    | zero =>
      rw [pow_zero, one_mul, strip, if_neg (mt Nat.dvd_iff_mod_eq_zero.mpr ht)]
    | succ k =>
      rw [Nat.pow_succ', mul_assoc, strip, if_pos (Nat.mul_mod_right _ _),
        Nat.mul_div_cancel_left _ hp, ih (by omega)]

def candidate (c d e x : ℕ) : List Tuple :=
  let u := strip 2 19 x
  let v := strip 3 11 u.2
  if v.2 = 1 then [(u.1, v.1, c, d, e)] else []

theorem recover (ha : a ≤ 19) (hb : b ≤ 11) (c d e : ℕ) :
    (a, b, c, d, e) ∈ candidate c d e (2 ^ a * 3 ^ b) := by
  have ht : ¬2 ∣ 3 ^ b := fun h => (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h)
  have v : strip 3 11 (3 ^ b) = (b, 1) := by
    simpa only [mul_one] using remove (by decide : 0 < 3) (by decide : ¬3 ∣ 1) hb
  simp [candidate, remove (by decide : 0 < 2) ht ha, v]

def casesAt (c d e : ℕ) : List Tuple :=
  let y := 5 ^ c * 7 ^ d
  let z := 11 ^ e
  candidate c d e (y + z) ++ candidate c d e (y - z) ++ candidate c d e (z - y)

def scan : List Tuple :=
  (List.range 8).flatMap fun c =>
    (List.range 7).flatMap fun d =>
      (List.range 11).flatMap fun e => casesAt c d e

theorem complete (h : Solution a b c d e) : (a, b, c, d, e) ∈ scan := by
  obtain ⟨ha, hb, hc, hd, he⟩ := Descent.small h
  refine List.mem_flatMap.mpr ⟨c, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨d, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨e, List.mem_range.mpr (by omega), ?_⟩
  have found := recover ha hb c d e
  simp only [casesAt, List.mem_append]
  rcases h with h | h | h
  · right
    rwa [← h, Nat.add_sub_cancel]
  · left
    right
    rwa [← h, Nat.add_sub_cancel]
  left
  left
  rwa [h]

end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Search
