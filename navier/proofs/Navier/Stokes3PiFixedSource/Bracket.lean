import Navier.Stokes3PiFixedSource.Funs
import Navier.Semantics.FreeSurfacePhaseTaylor

/-! The emitted Stokes 3 row producer returns an outward bracket for `π`
in units of `2^-48`. -/

open Aeneas Aeneas.Std Result
open NavierStokes3PiFixedSource.cartesian.stokes3.certificate.observation.row (pi_fixed)

namespace Navier.Stokes3PiFixedSource

set_option autoImplicit false

/-- The emitted producer returns the two pinned Q48 words. -/
theorem pi_fixed_exact :
    pi_fixed = ok (.Ok (Array.make 2#usize [884279719003555#i128, 884279719003556#i128])) := rfl

/-- The returned words form a positive, strict bracket for the real `π`. -/
theorem pi_fixed_bracket :
    ∃ words : Array I128 2#usize, pi_fixed = ok (.Ok words) ∧
      0 < words.val[0]!.val ∧
      (words.val[0]!.val : ℝ) / 2^48 < Real.pi ∧
      Real.pi < (words.val[1]!.val : ℝ) / 2^48 := by
  refine ⟨Array.make 2#usize [884279719003555#i128, 884279719003556#i128], pi_fixed_exact, ?_⟩
  change (0 : ℤ) < 884279719003555 ∧
    (884279719003555 : ℝ) / 2^48 < Real.pi ∧ Real.pi < (884279719003556 : ℝ) / 2^48
  have h := Navier.Semantics.FreeSurfacePhaseTaylor.pi_q48_bounds
  norm_num [Navier.Semantics.FreeSurfacePhaseTaylor.scale] at h ⊢
  exact h

end Navier.Stokes3PiFixedSource

/-- info: 'Navier.Stokes3PiFixedSource.pi_fixed_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3PiFixedSource.pi_fixed_exact

/-- info: 'Navier.Stokes3PiFixedSource.pi_fixed_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3PiFixedSource.pi_fixed_bracket
