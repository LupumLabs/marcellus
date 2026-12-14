import Navier.Stokes3MidpointWordCapture.Source

namespace Navier.Stokes3MidpointWordCapture

open Aeneas Aeneas.Std Result
open NavierStokes3MidpointWordCapture.cartesian.stokes3.certificate.observation.row (midpoint_word)
open NavierStokes3MidpointWordCapture.cartesian.stokes3.stress.patch (PatchOrientation3)
open NavierStokes3PiPilot.cartesian.stokes3.certificate.observation.row (word)
open Navier.Stokes3PatchWeightCapture (frequencyAt primaryWords)
open Navier.Stokes3PiPilot (word_modular_floor)

set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem floor_word (k : I128) (n d out : U64) (positive : 0 < d.val)
    (value : out.val = (k.val % (d.val : ℤ)).toNat * n.val % d.val * 2 ^ 64 / d.val) :
    word k n d = ok out := by
  obtain ⟨actual, called, exactValue⟩ := word_modular_floor k n d positive
  have same : actual = out := UScalar.eq_of_val_eq (exactValue.trans value.symm)
  exact same ▸ called

private def zAxis : Frequency := Array.make 3#usize [0#i64, 0#i64, 1#i64]

/-- The Z-only prescribed mode lies at one exact Z turn. Flooring its start and
half-span separately yields the largest Q64 word, one step before the seam. -/
theorem primary_z_midpoint_before_seam (orientation : PatchOrientation3) :
    midpoint_word (primaryWords orientation) zAxis = ok 18446744073709551615#u64 := by
  have x : core.convert.num.FromI128I64.from (frequencyAt zAxis 0) = 0#i128 := rfl
  have y : core.convert.num.FromI128I64.from (frequencyAt zAxis 1) = 0#i128 := rfl
  have z : core.convert.num.FromI128I64.from (frequencyAt zAxis 2) = 1#i128 := rfl
  rw [primary_midpoint_source]
  simp only [primaryMidpointWords, x, y, z, bind_tc_ok,
    floor_word 0#i128 7#u64 20#u64 0#u64 (by decide) (by decide),
    floor_word 0#i128 9#u64 10#u64 0#u64 (by decide) (by decide),
    floor_word 0#i128 4#u64 30#u64 0#u64 (by decide) (by decide),
    floor_word 1#i128 22#u64 25#u64 16233134784864405422#u64 (by decide) (by decide),
    floor_word 1#i128 6#u64 50#u64 2213609288845146193#u64 (by decide) (by decide)]
  rfl

end Navier.Stokes3MidpointWordCapture

/-- info: 'Navier.Stokes3MidpointWordCapture.primary_z_midpoint_before_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3MidpointWordCapture.primary_z_midpoint_before_seam
