import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixReduce
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Search

/-! # Exhaustive scan of the six-prime solution box

The 5040 quadruples at 5,7,11,13 determine the only three possible
values of the remaining monomial. Bounded division by two and three
recovers both remaining exponents whenever the candidate is a solution.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSearch

open SixEquation
open Search (strip remove)

set_option autoImplicit false

abbrev Tuple := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

variable {a b c d e f : ℕ}

def candidate (c d e f x : ℕ) : List Tuple :=
  let u := strip 2 20 x
  let v := strip 3 11 u.2
  if v.2 = 1 then [(u.1, v.1, c, d, e, f)] else []

theorem recover (ha : a ≤ 20) (hb : b ≤ 11) (c d e f : ℕ) :
    (a, b, c, d, e, f) ∈ candidate c d e f (2 ^ a * 3 ^ b) := by
  have ht : ¬2 ∣ 3 ^ b := fun h => (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h)
  have v : strip 3 11 (3 ^ b) = (b, 1) := by
    simpa only [mul_one] using remove (by decide : 0 < 3) (by decide : ¬3 ∣ 1) hb
  simp [candidate, remove (by decide : 0 < 2) ht ha, v]

def casesAt (c d e f : ℕ) : List Tuple :=
  let y := 5 ^ c * 7 ^ d
  let z := 11 ^ e * 13 ^ f
  candidate c d e f (y + z) ++ candidate c d e f (y - z) ++ candidate c d e f (z - y)

def scan : List Tuple :=
  (List.range 10).flatMap fun c =>
    (List.range 9).flatMap fun d =>
      (List.range 8).flatMap fun e =>
        (List.range 7).flatMap fun f => casesAt c d e f

theorem complete (h : Solution a b c d e f) : (a, b, c, d, e, f) ∈ scan := by
  obtain ⟨ha, hb, hc, hd, he, hf⟩ := SixReduce.small h
  refine List.mem_flatMap.mpr ⟨c, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨d, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨e, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨f, List.mem_range.mpr (by omega), ?_⟩
  have found := recover ha hb c d e f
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

end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSearch
