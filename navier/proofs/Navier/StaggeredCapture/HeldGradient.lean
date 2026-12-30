import Navier.StaggeredCapture.HeldRow
import Navier.StaggeredCapture.RoundedDivision

/-! From rows of selected cells to the measured mean gradient on one held wall. -/

namespace Navier.StaggeredCapture.HeldRow

open Aeneas Aeneas.Std Result NavierStaggeredCapture
open Navier.ExactRoundCapture (Op)
open Navier.ExactSumCapture (realValue)
open Navier.SourceProofs.Word (exponent)
open Finset

set_option autoImplicit false
noncomputable section

def divide : core.ops.arith.Div U64 U64 U64 := ⟨fun x y => ok (Op.div.word x y)⟩

variable (wall g : U64) (rows : List (Slice U64))

def read (n : ℕ) : Result U64 := do
  let sum ← scan wall 0#u64 rows
  stencil.held_gradient BinaryDivergence.byte BinaryGradient.mul divide g sum (Rounded.count n).bits

def gradient {n : ℕ} (hn : 0 < n) : Rounded :=
  (BinaryGhost.double g).mul ((gaps wall .zero rows).div (.count n)
    (show (n : ℝ) ≠ 0 by positivity))

theorem read_bits {n : ℕ} (hn : 0 < n) :
    read wall g rows n = ok (gradient wall g rows hn).bits := by
  rw [read, show 0#u64 = Rounded.zero.bits from rfl, scan_bits, bind_tc_ok]
  rfl

variable {C : Type} {seam : Finset C} {c : C → U64} {out : U64}

/-- The plane is nonempty. The upper wall uses the cell
immediately preceding each cut in place of the cell at the cut. -/
structure Measured (seam : Finset C) (c : C → U64) (out : U64) : Prop where
  positive : 0 < seam.card
  covered : (rows.flatMap fun line => line.val).Perm (seam.toList.map c)
  call : read wall g rows seam.card = ok out

namespace Measured

variable {wall g rows} (h : Measured wall g rows seam c out)
include h

theorem value : out = (gradient wall g rows h.positive).bits :=
  Result.ok.inj (h.call.symm.trans (read_bits _ _ _ h.positive))

theorem target :
    (seam.card : ℝ) * (gradient wall g rows h.positive).target =
      2 * realValue g * ∑ i ∈ seam, (realValue wall - realValue (c i)) := by
  classical
  change (seam.card : ℝ) * (2 * realValue g * ((gaps wall .zero rows).target / seam.card)) = _
  rw [scan_target, Rounded.zero_target, zero_add, (h.covered.map _).sum_eq, List.map_map,
    ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset, mul_left_comm,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h.positive.ne')]
  rfl

theorem safe (finite : exponent out < 2047) : (gradient wall g rows h.positive).safe :=
  (gradient _ _ _ _).finite_iff.mp (h.value ▸ finite)

theorem error (finite : exponent out < 2047) :
    |(seam.card : ℝ) * realValue out -
        2 * realValue g * ∑ i ∈ seam, (realValue wall - realValue (c i))| ≤
      seam.card * (gradient wall g rows h.positive).radius := by
  rw [← h.target, ← mul_sub, abs_mul, Nat.abs_cast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [congrArg realValue h.value]
  rw [h.value] at finite
  exact (gradient _ _ _ _).error finite

end Measured

/-- info: 'Navier.StaggeredCapture.HeldRow.read_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms read_bits

/-- info: 'Navier.StaggeredCapture.HeldRow.Measured.target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Measured.target

/-- info: 'Navier.StaggeredCapture.HeldRow.Measured.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Measured.error

end
end Navier.StaggeredCapture.HeldRow
