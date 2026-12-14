import Max.BackwardEuler.SwitchedQuadraticReadCaptureLists
import Max.BackwardEuler.SwitchedQuadraticReadFlow

/-! # Soundness of the captured Rust switched quadratic-read verifier

The hypothesis names the successful return of the extracted public entry
on its actual model and basis. From that single return we recover the
profile limits, every required shape, and the exact rational equations.
The physical conclusion concerns finite words of exact matrix exponentials.

The `switched-quadratic-read` target of `proofs/extract-rust.sh` regenerates
the public verifier and accessors. Its adapters check the pinned `NonZero`
representation and the typed loop bodies of the three immutable table
scans. The shape and generator steps called by those scans are emitted
directly by Aeneas. `SwitchedQuadraticReadCaptureControls` exercises native
shape refusal and a rationally valid witness refused for overflow.
-/

namespace Max.SwitchedQuadraticReadCapture

open Aeneas Aeneas.Std Result
open MaxSwitchedQuadraticReadSource MaxSwitchedQuadraticReadSource.switched_quadratic_read
open SwitchedQuadraticRead

set_option autoImplicit false

theorem shaped_of_verify {m : Model} {b : Basis} {out : Admitted}
    (run : verify m b = ok (.Ok out)) : Shaped m b :=
  shaped_of_check_shapes m b (verified_stages m b out run).1

/-- The captured accessors return the same inputs whose equations were checked. -/
theorem verify_accessors {m : Model} {b : Basis} {out : Admitted}
    (run : verify m b = ok (.Ok out)) :
    Admitted.impl.model out = ok m ∧ Admitted.impl.basis out = ok b := by
  obtain ⟨_, _, _, _, model, basis⟩ := verified_stages m b out run
  simp [Admitted.impl.model, Admitted.impl.basis, model, basis]

/-- Successful return of the captured public verifier entails acceptance by
the exact rational checker on the particular model and basis it received. -/
theorem check_of_verify {m : Model} {b : Basis} {out : Admitted}
    (run : verify m b = ok (.Ok out)) : check (decodeModel m) (decodeBasis m b) = true := by
  obtain ⟨sh, seed, read, actions, _, _⟩ := verified_stages m b out run
  have shape := shaped_of_check_shapes m b sh
  exact check_of_entries m b shape (seed_of_check_seed m b shape seed)
    (read_of_check_read m b shape read) (action_of_check_actions m b shape actions)

/-- For every nonnegative-duration chronological word, the original-state
quadratic read is zero after the indicated physical matrix exponentials. -/
theorem read_zero_of_verify {m : Model} {b : Basis} {out : Admitted}
    (run : verify m b = ok (.Ok out)) (word : List (Fin (modeCount m) × {t : ℝ // 0 ≤ t})) :
    readout (realMatrix (decodeModel m).read)
      (outer (evolve (fun i => realMatrix ((decodeModel m).generator i))
        (fun k => ((decodeModel m).initial k : ℝ)) word)) = 0 :=
  check_sound (decodeModel m) (decodeBasis m b) (check_of_verify run) word

end Max.SwitchedQuadraticReadCapture

/-- info: 'Max.SwitchedQuadraticReadCapture.check_of_verify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SwitchedQuadraticReadCapture.check_of_verify

/-- info: 'Max.SwitchedQuadraticReadCapture.read_zero_of_verify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SwitchedQuadraticReadCapture.read_zero_of_verify
