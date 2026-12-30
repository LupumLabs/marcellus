import Navier.ExactRoundCapture.Pair

/-! Totality of the captured high-zero and low-sticky scans,
with the value of the entire magnitude as the loop invariant. -/

namespace Navier.ExactRoundCapture

open Aeneas Aeneas.Std Result WP NavierExactRoundCapture
open Navier.Semantics.BinaryEncoding

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.UnitSignCapture (radix value prefix_mono value_succ)

abbrev Words := Slice U64

def magnitude (words : Words) : ℕ := value words.val words.val.length

theorem read (xs : Words) (i : Usize) (inside : i.val < xs.val.length) :
    Slice.index_usize xs i = ok xs.val[i.val]! := by
  obtain ⟨_, call, rfl⟩ := spec_imp_exists (Slice.index_usize_spec xs i inside)
  rwa [getElem!_pos xs.val i.val inside]

structure Used (xs : Words) (n : Usize) : Prop where
  bounded : n.val ≤ xs.val.length
  same : value xs.val n.val = magnitude xs
  nonzero : 0 < n.val → xs.val[n.val - 1]! ≠ 0#u64

theorem used_spec (xs : Words) : rounding.used xs ⦃ n => Used xs n ⦄ := by
  unfold rounding.used rounding.used_loop
  apply loop.spec_decr_nat (measure := fun n : Usize => n.val)
    (inv := fun n => n.val ≤ xs.val.length ∧ value xs.val n.val = magnitude xs)
  · rintro n ⟨len, val⟩
    rw [rounding.used_loop.body]
    by_cases positive : n ≠ 0#usize
    · obtain ⟨i, sub, _⟩ := spec_imp_exists
        (Usize.sub_spec (x := n) (y := 1#usize) (by scalar_tac))
      have hi : i.val + 1 = n.val := by scalar_tac
      simp only [bne_iff_ne, if_pos positive, sub, read xs i (by omega), bind_tc_ok]
      by_cases zero : xs.val[i.val]! = 0#u64
      · simp only [if_pos zero, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [← val, ← hi, value_succ, zero]
        simp
      · simp only [if_neg zero, spec_ok]
        exact ⟨len, val, fun _ => by rwa [show n.val - 1 = i.val by omega]⟩
    · simp only [bne_iff_ne, if_neg positive, spec_ok]
      exact ⟨len, val, fun h => by scalar_tac⟩
  · exact ⟨le_rfl, rfl⟩

/-- A successful early return witnesses a positive digit at its exact
weight. Reaching the endpoint proves the entire prefix zero. -/
theorem any_spec (xs : Words) (stop : Usize) (len : stop.val ≤ xs.val.length) :
    rounding.any_below xs stop ⦃ b => b = true ↔ 0 < value xs.val stop.val ⦄ := by
  unfold rounding.any_below rounding.any_below_loop
  apply loop.spec_decr_nat (measure := fun i : Usize => stop.val - i.val)
    (inv := fun i => i.val ≤ stop.val ∧ value xs.val i.val = 0)
  · rintro i ⟨bound, zero⟩
    rw [rounding.any_below_loop.body]
    by_cases inside : i < stop
    · have lt : i.val < stop.val := inside
      simp only [if_pos inside, read xs i (lt.trans_le len), bind_tc_ok, bne_iff_ne]
      by_cases nonzero : xs.val[i.val]! ≠ 0#u64
      · have pos : 0 < xs.val[i.val]!.val :=
          Nat.pos_of_ne_zero (fun h => nonzero (UScalar.eq_of_val_eq h))
        have lower := prefix_mono xs.val (show i.val + 1 ≤ stop.val from lt)
        rw [value_succ, zero, zero_add] at lower
        have live : 0 < value xs.val stop.val :=
          lt_of_lt_of_le (Nat.mul_pos pos (pow_pos (by unfold radix; positivity) _)) lower
        simp only [if_pos nonzero, spec_ok, live]
      · obtain ⟨j, add, eq⟩ := spec_imp_exists
          (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        change j.val = i.val + 1 at eq
        simp only [if_neg nonzero, add, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [eq, value_succ, zero, not_ne_iff.mp nonzero]
        simp
    · have last : i.val = stop.val := by scalar_tac
      rw [last] at zero
      simp [inside, zero]
  · exact ⟨Nat.zero_le _, rfl⟩

/-- info: 'Navier.ExactRoundCapture.used_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms used_spec

/-- info: 'Navier.ExactRoundCapture.any_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms any_spec

end
end Navier.ExactRoundCapture
