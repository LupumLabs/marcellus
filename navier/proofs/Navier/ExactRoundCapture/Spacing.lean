import Navier.ExactRoundCapture.Grid
import Navier.ExactRoundCapture.Pair

/-! Relate the high pair to the exact real input. A nonzero part below
the pair has weight strictly less than one unit of its last place. -/

namespace Navier.ExactRoundCapture

open Aeneas Aeneas.Std Result WP NavierExactRoundCapture
open Navier.Semantics.BinaryEncoding

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

def spacing (s : ℕ) : ℝ := 2 ^ ((s : ℤ) - 1074)

theorem spacing_pos (s : ℕ) : 0 < spacing s := zpow_pos (by norm_num) _

/-- A significand may carry up to the first point in the next binade.
The last such point encodes infinity. The sign is meaningful even at zero. -/
inductive Rounded (x : ℝ) (neg : Bool) (word : U64) : Prop where
  | lattice (s n : ℕ) (valid : Valid .binary64 s n)
      (positive : 0 ≤ x) (low : s = 0 ∨ 2^52 * spacing s ≤ x)
      (high : x < 2^53 * spacing s) (near : Nearest (x / spacing s) n)
      (encoding : word.val = bits .binary64 neg s n)
  | beyond (huge : 2^1024 ≤ x)
      (encoding : word.val = bits .binary64 neg 2045 (2^53))

theorem at_zero (x : ℝ) (neg : Bool) (lo : 0 ≤ x) (hi : 2 * x < spacing 0) :
    rounding.sign neg ⦃ word => Rounded x neg word ⦄ := by
  obtain ⟨w, call, out⟩ := sign_spec neg
  rw [call, spec_ok]
  have pos := spacing_pos 0
  have under : 2 * (x / spacing 0) < 1 := by
    rw [← mul_div_assoc, div_lt_iff₀ pos, one_mul]
    exact hi
  have lower : 0 ≤ x / spacing 0 := div_nonneg lo pos.le
  refine Rounded.lattice 0 0 ⟨by decide, by decide, Or.inl rfl⟩ lo (Or.inl rfl) ?_ ?_ ?_
  · linarith
  · have dist : |2 * (x / spacing 0) - 2 * (↑(0 : ℕ) : ℝ)| < 1 := by
      rw [Nat.cast_zero]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    exact ⟨dist.le, fun _ => rfl⟩
  · simpa [bits, magnitudeBits, Format.signBit] using out

private theorem infinity (neg : Bool) :
    ∃ word : U64, (do let sign ← rounding.sign neg
                      sign + 9218868437227405312#u64) = ok word ∧
      word.val = bits .binary64 neg 2045 (2^53) := by
  cases neg
  · exact ⟨9218868437227405312#u64, rfl, rfl⟩
  · exact ⟨18442240474082181120#u64, rfl, rfl⟩

structure Head (top next : U64) (weight : ℤ) (x r : ℝ) : Prop where
  live : 0 < top.val
  tail : 0 ≤ r ∧ r < 1
  expansion : x = ((pair top next : ℝ) + r) * 2^(weight - 64)

namespace Head

variable {top next : U64} {w : ℤ} {x r : ℝ} (h : Head top next w x r)
include h

theorem binade :
    (2 : ℝ)^(leading top w) ≤ x ∧ x < (2 : ℝ)^(leading top w + 1) := by
  obtain ⟨low, high⟩ := pair_bounds top next h.live
  have left : (2 : ℝ)^(Nat.log 2 top.val + 64) ≤ pair top next := by exact_mod_cast low
  have right : (pair top next : ℝ) + 1 ≤ 2^(Nat.log 2 top.val + 65) := by exact_mod_cast high
  have pos : (0 : ℝ) < 2^(w - 64) := zpow_pos (by norm_num) _
  rw [h.expansion]
  constructor
  · have le := mul_le_mul_of_nonneg_right (left.trans (le_add_of_nonneg_right h.tail.1)) pos.le
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show (↑(Nat.log 2 top.val + 64) : ℤ) + (w - 64) = leading top w by unfold leading; omega] at le
    exact le
  · have lt := mul_lt_mul_of_pos_right ((add_lt_add_right h.tail.2 _).trans_le right) pos
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show (↑(Nat.log 2 top.val + 65) : ℤ) + (w - 64) = leading top w + 1 by unfold leading; omega] at lt
    exact lt

theorem tiny (neg : Bool) (small : leading top w < -1075) :
    rounding.sign neg ⦃ word => Rounded x neg word ⦄ := by
  obtain ⟨lo, hi⟩ := h.binade
  refine at_zero x neg (le_trans (zpow_pos (by norm_num) _).le lo) ?_
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left hi (by norm_num : (0 : ℝ) < 2))
  conv_lhs => lhs; rw [← zpow_one (2 : ℝ)]
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), spacing]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

theorem huge (neg : Bool) (large : 1023 < leading top w) :
    (do let sign ← rounding.sign neg
        sign + 9218868437227405312#u64) ⦃ word => Rounded x neg word ⦄ := by
  have big : (2 : ℝ)^1024 ≤ x := by
    rw [← zpow_natCast]
    exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans h.binade.1
  obtain ⟨word, call, value⟩ := infinity neg
  rw [call, spec_ok]
  exact .beyond big value

variable {s : U64} {g : U32} (grid : Selection (leading top w) w s g)
include grid

theorem window : (s.val = 0 ∨ 2^52 * spacing s.val ≤ x) ∧ x < 2^53 * spacing s.val := by
  obtain ⟨lo, hi⟩ := h.binade
  have scale := grid.scale
  constructor
  · by_cases zero : s.val = 0
    · exact Or.inl zero
    right
    rw [spacing, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans lo
  · rw [spacing, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact hi.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega))

theorem rescale :
    2 * (x / spacing s.val) * 2^g.val = (pair top next : ℝ) + r := by
  have offset := grid.offset
  have shift : w - 64 + 1 + g.val - ((s.val : ℤ) - 1074) = 0 := by omega
  have nz : (2 : ℝ) ≠ 0 := by norm_num
  calc
    _ = ((pair top next : ℝ) + r) * 2^(w - 64 + 1 + g.val - ((s.val : ℤ) - 1074)) := by
      conv_rhs => rw [zpow_sub₀ nz, zpow_add₀ nz, zpow_add₀ nz, zpow_one, zpow_natCast]
      rw [h.expansion, spacing]
      ring
    _ = _ := by rw [shift, zpow_zero, mul_one]

theorem convert (neg : Bool) :
    ∃ p low, rounding.leading_pair top next g = ok (p, low) ∧
      ∀ sticky, (sticky = true ↔ low = true ∨ 0 < r) →
        rounding.pack neg s p sticky ⦃ word => Rounded x neg word ⦄ := by
  have fit : Nat.log 2 top.val + 11 ≤ g.val := by
    have offset := grid.offset
    have scale := grid.scale
    unfold leading at scale
    omega
  obtain ⟨⟨p, low⟩, call, split⟩ := spec_imp_exists
    (pair_spec top next g h.live fit (by have := grid.guardPos; omega))
  change Split _ _ p.val low at split
  refine ⟨p, low, call, ?_⟩
  intro sticky mark
  have hp : Prefix (x / spacing s.val) p.val sticky := by
    let tail := decide (0 < r)
    have flag : sticky = (low || tail) := by
      apply Bool.eq_iff_iff.mpr
      simp [mark, tail]
    rw [flag]
    exact split.prefix _ _ h.tail (by simp [tail]) (h.rescale grid)
  obtain ⟨w', pack, out⟩ := spec_imp_exists (pack_spec neg s p sticky grid.bounded split.width)
  rw [pack, spec_ok]
  obtain ⟨lower, upper⟩ := h.window grid
  refine Rounded.lattice s.val _ ?_ (le_trans (zpow_pos (by norm_num) _).le h.binade.1) lower upper
    (nearest hp) out
  have size := split.width
  have bound := choice_bounds p.val sticky
  refine ⟨grid.bounded, ?_, ?_⟩
  · change choose p.val sticky ≤ 2 * 2^52
    omega
  · rcases lower with zero | large
    · exact Or.inl zero
    right
    have ratio := (le_div_iff₀ (spacing_pos s.val)).mpr large
    have big : (2 : ℝ)^53 < (p.val : ℝ) + 1 := by linarith [hp.upper]
    have hp' : 2^53 < p.val + 1 := by exact_mod_cast big
    change 2^52 ≤ choose p.val sticky
    omega

end Head

/-- info: 'Navier.ExactRoundCapture.Head.binade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Head.binade

/-- info: 'Navier.ExactRoundCapture.Head.convert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Head.convert

end
end Navier.ExactRoundCapture
