import Navier.Stokes3MixedIncludeCapture.Funs
import Navier.Stokes3NormalHeatDecayCapture.Fixed

/-! Exact Q48 products at an admitted Q32 radius upper bound. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3MixedIncludeCapture.cartesian.stokes3.certificate.observation.row
open NavierStokes3NormalHeatDecayCapture (ceilQuotient le_ceilQuotient_mul)

namespace NavierStokes3MixedIncludeCapture

set_option autoImplicit false

def radiusUnit : Int := 2^32

def momentWord (row qHi : Int) : Int := ceilQuotient (row * qHi) radiusUnit

/-- The emitted product uses the ceiling on the Q48 grid for both raw and
already weighted row words. -/
theorem first_moment_returns (row qHi : I128)
    (row0 : 0 ≤ row.val) (rowCap : row.val < 2^62)
    (radius0 : 0 ≤ qHi.val) (radiusCap : qHi.val < 2^56) :
    mixed.first_moment row qHi ⦃ out => out.val = momentWord row.val qHi.val ⦄ := by
  have nonneg := mul_nonneg row0 radius0
  have bound : row.val * qHi.val ≤ 2^62 * 2^56 :=
    mul_le_mul rowCap.le radiusCap.le radius0 (by decide)
  have fits : row.val * qHi.val < I128.max := bound.trans_lt (by rw [I128.max_eq]; decide)
  obtain ⟨x, product, exactProduct⟩ := spec_imp_exists (I128.mul_spec (x := row) (y := qHi)
    (by rw [I128.min_eq]; exact (by decide : I128.rMin ≤ 0).trans nonneg) fits.le)
  let d : I128 := 4294967296#i128
  have denominator : mixed.RADIUS_ONE = ok d := by
    unfold mixed.RADIUS_ONE mixed.RADIUS_BITS
    rfl
  have sameCeil : kernel.ceil_div =
      NavierStokes3NormalHeatDecayCapture.cartesian.stokes3.certificate.observation.row.kernel.ceil_div :=
    rfl
  have ceil := NavierStokes3NormalHeatDecayCapture.ceil_div_spec x d
    (exactProduct ▸ nonneg) (by decide) (exactProduct ▸ fits)
  simpa only [mixed.first_moment, product, denominator, bind_tc_ok, sameCeil, exactProduct,
    momentWord, show d.val = radiusUnit by rfl] using ceil

/-- Conversion back to real values preserves outwardness when the row and
radius words bound nonnegative physical quantities. -/
theorem upper_first_moment {row qHi : Int} {a q : ℝ}
    (a0 : 0 ≤ a) (q0 : 0 ≤ q)
    (rowUpper : a ≤ (row : ℝ) / 2^48)
    (radiusUpper : q ≤ (qHi : ℝ) / 2^32) :
    a * q ≤ (momentWord row qHi : ℝ) / 2^48 := by
  have product := mul_le_mul rowUpper radiusUpper q0 (a0.trans rowUpper)
  have upward := le_ceilQuotient_mul (row * qHi) radiusUnit (by decide)
  have upwardReal : (row : ℝ) * (qHi : ℝ) ≤ (momentWord row qHi : ℝ) * (2^32 : ℝ) := by
    change (row * qHi : Int) ≤ momentWord row qHi * radiusUnit at upward
    exact_mod_cast upward
  have lo := (div_le_iff₀ (show (0 : ℝ) < 2^32 by positivity)).mpr (by simpa only [mul_comm] using upwardReal)
  calc
    a * q ≤ ((row : ℝ) / 2^48) * ((qHi : ℝ) / 2^32) := product
    _ = ((row : ℝ) * (qHi : ℝ) / 2^32) / 2^48 := by ring
    _ ≤ (momentWord row qHi : ℝ) / 2^48 := div_le_div_of_nonneg_right lo (by positivity)

end NavierStokes3MixedIncludeCapture

/-- info: 'NavierStokes3MixedIncludeCapture.first_moment_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedIncludeCapture.first_moment_returns

/-- info: 'NavierStokes3MixedIncludeCapture.upper_first_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedIncludeCapture.upper_first_moment
