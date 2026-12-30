import Navier.RK3Capture.Kernel
import Navier.ExactRoundCapture.Binary

/-! The binary64 stage coefficients, including the direction and size of the last rounding. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture (realValue)
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (Op resultSign nearestEven grid_value spacing overflow_eq)

/-- The coefficient on the rate in the exact Shu-Osher update.
The first stage does not evaluate a division. -/
def share : Stage → ℝ
  | .First => 1
  | .Second => 1 / 4
  | .Third => 2 / 3

theorem share_pos (s : Stage) : 0 < share s := by cases s <;> norm_num [share]

namespace Binary64

def fromByte (i : U8) : U64 := nearestEven i.val false

theorem byte_exact (i : U8) :
    exponent (fromByte i) < 2047 ∧ realValue (fromByte i) = i.val := by
  have h : i.val < 2^8 := i.hBounds
  exact ExactRoundCapture.integer i.val (by omega)

def ratio (i j : U8) := Op.div.word (fromByte i) (fromByte j)

private theorem ratio_eq (i j : U8) (nz : j.val ≠ 0) :
    ratio i j = nearestEven ((i.val : ℝ) / j.val) (Op.div.zeroSign (fromByte i) (fromByte j)) := by
  have denom : realValue (fromByte j) ≠ 0 := by rw [(byte_exact _).2]; exact_mod_cast nz
  rw [ratio, Op.word, if_pos ⟨(byte_exact i).1, (byte_exact j).1, Or.inr denom⟩,
    Op.exact, Op.eval, (byte_exact i).2, (byte_exact j).2]

theorem quarter :
    (ratio 1#u8 4#u8).val = 4598175219545276416 ∧
      exponent (ratio 1#u8 4#u8) < 2047 ∧ realValue (ratio 1#u8 4#u8) = 1 / 4 := by
  rw [ratio_eq _ _ (by decide)]
  let zero := Op.div.zeroSign (fromByte 1#u8) (fromByte 4#u8)
  have h := grid_value (x := 1 / 4) (zero := zero) (s := 1020) (n := 2^52)
    (by norm_num) (by norm_num [resultSign]) (by norm_num [overflow_eq])
    (by unfold Semantics.BinaryEncoding.Valid; decide) (Or.inr (by norm_num [spacing]))
    (by norm_num [spacing]) (by constructor <;> norm_num [spacing])
  rw [show (1#u8).val = 1 by rfl, show (4#u8).val = 4 by rfl, Nat.cast_one, Nat.cast_ofNat]
  exact ⟨h.1, h.2.1, h.2.2.trans (by norm_num [spacing])⟩

/-- The binary64 share lies below 2/3 by one third of its spacing. -/
theorem two_thirds :
    (ratio 2#u8 3#u8).val = 4604180019048437077 ∧
      exponent (ratio 2#u8 3#u8) < 2047 ∧
      realValue (ratio 2#u8 3#u8) = 2 / 3 - 1 / (3 * 2^53) := by
  rw [ratio_eq _ _ (by decide)]
  let zero := Op.div.zeroSign (fromByte 2#u8) (fromByte 3#u8)
  have h := grid_value (x := 2 / 3) (zero := zero) (s := 1021) (n := 6004799503160661)
    (by norm_num) (by norm_num [resultSign]) (by norm_num [overflow_eq])
    (by unfold Semantics.BinaryEncoding.Valid; decide) (Or.inr (by norm_num [spacing]))
    (by norm_num [spacing]) (by constructor <;> norm_num [spacing])
  rw [show (2#u8).val = 2 by rfl, show (3#u8).val = 3 by rfl, Nat.cast_ofNat, Nat.cast_ofNat]
  exact ⟨h.1, h.2.1, h.2.2.trans (by norm_num [spacing])⟩

def coefficient : Stage → U64
  | .First => fromByte 1#u8
  | .Second => ratio 1#u8 4#u8
  | .Third => ratio 2#u8 3#u8

def shortfall : Stage → ℝ
  | .First | .Second => 0
  | .Third => 1 / (3 * 2^53)

theorem coefficient_exact (s : Stage) :
    exponent (coefficient s) < 2047 ∧ realValue (coefficient s) = share s - shortfall s := by
  cases s with
  | First =>
    obtain ⟨f, eq⟩ := byte_exact 1#u8
    exact ⟨f, eq.trans (by simp [share, shortfall])⟩
  | Second => simpa [coefficient, share, shortfall] using quarter.2
  | Third => exact two_thirds.2

end Binary64

/-- info: 'Navier.RK3Capture.Binary64.byte_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.byte_exact

/-- info: 'Navier.RK3Capture.Binary64.quarter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.quarter

/-- info: 'Navier.RK3Capture.Binary64.two_thirds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.two_thirds

/-- info: 'Navier.RK3Capture.Binary64.coefficient_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.coefficient_exact

end
end Navier.RK3Capture
