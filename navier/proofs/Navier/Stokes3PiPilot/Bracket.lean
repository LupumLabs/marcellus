import Navier.Stokes3PiPilot.Funs
import Navier.Semantics.FreeSurfacePhaseTaylor

open Aeneas Aeneas.Std Result NavierStokes3PiPilot

namespace Navier.Stokes3PiPilot

set_option autoImplicit false

open cartesian.stokes3.certificate.observation.row (pi_fixed)

def piWords : Array Std.I128 2#usize :=
  Array.make 2#usize [884279719003555#i128, 884279719003556#i128]

/-- The two Q48 endpoint words enclosing the real pi. -/
theorem pi_q48_bracket :
    (0 : ℤ) < 884279719003555 ∧
    (884279719003555 : ℝ) / 2^48 ≤ Real.pi ∧
    Real.pi ≤ (884279719003556 : ℝ) / 2^48 := by
  have h := Navier.Semantics.FreeSurfacePhaseTaylor.pi_q48_bounds
  norm_num [Navier.Semantics.FreeSurfacePhaseTaylor.scale] at h ⊢
  exact ⟨h.1.le, h.2.le⟩

/-- The emitted producer always returns the pinned Q48 words. -/
theorem pi_fixed_exact : pi_fixed = ok (.Ok piWords) := rfl

/-- info: 'Navier.Stokes3PiPilot.pi_q48_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pi_q48_bracket

/-- info: 'Navier.Stokes3PiPilot.pi_fixed_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pi_fixed_exact

end Navier.Stokes3PiPilot
