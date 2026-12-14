import Navier.FreeSurfaceResponseResidualSource.SignedArithmetic
import Mathlib.Data.Real.Basic

/-! Signed quotients use the actual source-derived fixed integer types.
Taking magnitude follows signed cancellation; no floating readout is used.
-/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseDetailBoundSource.Quotients

open Navier.SourceProofs.Arithmetic (denote)
open Navier.FreeSurfaceResponseResidualSource
open free_surface.response.residual.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def signed {N M : Usize} (value : Integer N) (denominator : reference.Register M) : ℝ :=
  (SignedArithmetic.denote value : ℝ) / (denote denominator : ℝ)

def radius {N M : Usize} (value : Integer N) (denominator : reference.Register M) : ℝ :=
  (denote value.magnitude : ℝ) / (denote denominator : ℝ)

theorem magnitude {N : Usize} (value : Integer N) :
    |(SignedArithmetic.denote value : ℝ)| = (denote value.magnitude : ℝ) := by
  change |((show ℤ from if value.negative then -(denote value.magnitude : ℤ)
    else (denote value.magnitude : ℤ)) : ℝ)| = _
  cases value.negative <;> simp

theorem exact_radius {N M : Usize} (value : Integer N) (denominator : reference.Register M)
    (positive : 0 < denote denominator) :
    |signed value denominator| = radius value denominator := by
  rw [signed, abs_div, magnitude, abs_of_pos (by exact_mod_cast positive)]
  rfl

theorem radius_nonnegative {N M : Usize} (value : Integer N) (denominator : reference.Register M) :
    0 ≤ radius value denominator := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem pressure_radius {N M : Usize} (pressure correction : Integer N)
    (denominator : reference.Register M) (positive : 0 < denote denominator) :
    |-signed pressure denominator - signed correction denominator| ≤
      radius pressure denominator + radius correction denominator := by
  have bounded := abs_sub (-signed pressure denominator) (signed correction denominator)
  simpa only [abs_neg, exact_radius pressure denominator positive,
    exact_radius correction denominator positive] using bounded

theorem stress_radius {N M : Usize} (stress correction : Integer N)
    (denominator : reference.Register M) (positive : 0 < denote denominator) :
    |-signed stress denominator + signed correction denominator| ≤
      radius stress denominator + radius correction denominator := by
  have bounded := abs_add_le (-signed stress denominator) (signed correction denominator)
  simpa only [abs_neg, exact_radius stress denominator positive,
    exact_radius correction denominator positive] using bounded

end
end Navier.FreeSurfaceResponseDetailBoundSource.Quotients
