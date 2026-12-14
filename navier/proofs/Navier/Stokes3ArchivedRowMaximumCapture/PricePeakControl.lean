import Navier.Stokes3ArchivedRowMaximumCapture.MaximumAccepted
import Navier.Stokes3MixedCoreCapture.Accumulation

/-! One actual source-word check at the high-price rank of the original traversal. -/

open Aeneas Aeneas.Std Result
open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation
open NavierStokes3MixedCoreCapture

namespace NavierStokes3ArchivedRowMaximumCapture

open cartesian.stokes3.certificate.observation.row.mixed_core (input_at)
open NavierStokes3MixedCoreCapture.cartesian.stokes3.certificate.observation.row.mixed_core
  (mixed_core_q40)

set_option autoImplicit false

theorem peak_rank_3767_word :
    (do let a ← input_at 3767#i32; mixed_core_q40 a) = ok (.Ok (some 505136203560#i128)) := by
  have retained : slotMode (3767#i32 : I32).val ∈ SharpNormal.candidateInputs :=
    (slotHit_iff 3767).mp (by decide +kernel)
  obtain ⟨a, read, mode, _, _⟩ := price_at_slot 3767#i32 (by decide) (by decide)
  obtain ⟨total, price, meaning⟩ := mixed_core_q40_fixture_word a (mode ▸ retained)
  have coordinates : modeVector (slotMode (3767#i32 : I32).val) = (0, -2, 1) := by
    with_unfolding_all rfl
  have numeric : Navier.MixedCorePriceWords.mixedWord (0, -2, 1) = 505136203560 := by decide +kernel
  have word : total = 505136203560#i128 := by
    apply IScalar.eq_of_val_eq
    rw [meaning, mode, coordinates, numeric]
    rfl
  rw [read, bind_tc_ok, price, word]

end NavierStokes3ArchivedRowMaximumCapture

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.peak_rank_3767_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.peak_rank_3767_word
