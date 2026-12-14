import Navier.FreeSurfaceResponseResidualSource.Readouts
import Navier.FreeSurfaceResponseResidualSource.WordAdmission

/-! Rational simplification of the exact common-denominator arithmetic.
The source contact theorem must derive the integer equations from the actual
register calls before applying this lemma. -/

namespace Navier.FreeSurfaceResponseEvolutionSource.AllowanceAlgebra

set_option autoImplicit false
set_option warningAsError true

theorem quotient (p t k d nh dh n outd : Nat) (h : ℚ)
    (d_positive : 0 < d) (dh_positive : 0 < dh)
    (numerator : n = ((p+t)*4)*dh + (k*nh)*8)
    (denominator : outd = d*dh)
    (duration : (nh : ℚ)/(dh : ℚ) = h) :
    (n : ℚ)/(outd : ℚ) =
      4*((p : ℚ)/(d : ℚ)+(t : ℚ)/(d : ℚ)) +
      8*h*((k : ℚ)/(d : ℚ)) := by
  have d_nonzero : (d : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt d_positive
  have dh_nonzero : (dh : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt dh_positive
  rw [numerator, denominator, ← duration]
  push_cast
  field_simp [d_nonzero, dh_nonzero]

end Navier.FreeSurfaceResponseEvolutionSource.AllowanceAlgebra
