import Navier.RK3Capture.BinaryAdvance
import Navier.RK3Capture.Inflow
import Navier.StaggeredCapture.RoundedDivision

/-! The measured area divides the cell volume by the spacing.
The mass identity uses the stored inverse spacing instead. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result NavierRK3Capture Navier.StaggeredCapture
open Navier.ExactRoundCapture (Op cost)
open Navier.ExactSumCapture (realValue)
open Navier.SourceProofs.Word (exponent)
open Weighted

set_option autoImplicit false
noncomputable section

namespace WallArea

variable (v h : Sample) (n : ℕ)

def read := rk3.wall_area Binary64.div Binary64.mul (Rounded.count n).bits v.bits h.bits

def measured (nz : h.value ≠ 0) :=
  (Rounded.count n).mul ((Rounded.input v.bits).div (.input h.bits) nz)

theorem read_bits (nz : h.value ≠ 0) : read v h n = ok (measured v h n nz).bits := rfl

/-- The same word g must be used by the scalar stencils and
the held gradients. The face count need not be exactly representable. -/
structure Geometry (g : U64) (area : Sample) : Prop where
  positive : 0 < h.value
  inverse : Op.div.word one h.bits = g
  finite : exponent g < 2047
  areaWord : read v h n = ok area.bits

def allowance (nz : h.value ≠ 0) :=
  (measured v h n nz).radius + |v.value * n| * cost (1 / h.value)

namespace Geometry

variable {v h n} {g : U64} {area : Sample} (s : Geometry v h n g area)
include s

theorem reciprocal : |realValue g - 1 / h.value| ≤ cost (1 / h.value) := by
  have finite := s.finite
  rw [← s.inverse] at finite ⊢
  simpa only [Op.exact, Op.eval, one_value, Sample.value] using Op.error finite

theorem error :
    |area.value - v.value * realValue g * n| ≤ allowance v h n s.positive.ne' := by
  have word := Result.ok.inj (s.areaWord.symm.trans (read_bits _ _ _ s.positive.ne'))
  apply (abs_sub_le _ (n * (v.value / h.value)) _).trans
  apply add_le_add
  · rw [Sample.value, word]
    exact (measured v h n s.positive.ne').error (word ▸ area.finite)
  · rw [show n * (v.value / h.value) - v.value * realValue g * n =
      v.value * n * (1 / h.value - realValue g) by ring, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left s.reciprocal (abs_nonneg _)

end Geometry
end WallArea

/-- info: 'Navier.RK3Capture.WallArea.read_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WallArea.read_bits

/-- info: 'Navier.RK3Capture.WallArea.Geometry.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WallArea.Geometry.error

end
end Navier.RK3Capture
