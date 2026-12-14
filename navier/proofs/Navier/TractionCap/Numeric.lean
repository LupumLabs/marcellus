import Navier.TractionCapSource.Types
import Navier.Semantics.TractionCapWitness

/-! Exact rational interpretation of the stationary source witness. -/

open Aeneas Aeneas.Std NavierTractionCapSource

namespace Navier.TractionCap.Numeric

noncomputable section

abbrev RawRatio := free_surface.traction_cap.RawRatio
abbrev StationaryWitness := free_surface.traction_cap.StationaryWitness

def ratioValue (r : RawRatio) : ℝ := (r.numerator.val : ℝ) / r.denominator.val

def PositiveRatio (r : RawRatio) : Prop := 0 < r.denominator.val ∧ 0 < r.numerator.val
def ValidRatio (r : RawRatio) : Prop := 0 < r.denominator.val

structure ValidInput (w : StationaryWitness) : Prop where
  depth : PositiveRatio w.«parameters».depth
  density : PositiveRatio w.«parameters».density
  viscosity : PositiveRatio w.«parameters».viscosity
  gravity : PositiveRatio w.«parameters».gravity
  surface_tension : PositiveRatio w.«parameters».surface_tension
  initial_radius : ValidRatio w.initial_radius
  initial_power : ValidRatio w.initial_power
  korn : ValidRatio w.korn
  defect_cap : ValidRatio w.defect_cap
  cap_forcing : ValidRatio w.cap_forcing
  horizon : ValidRatio w.horizon
  radius_upper : ValidRatio w.radius_upper
  observation_norm_squared : ValidRatio w.observation_norm_squared
  height_upper : ValidRatio w.height_upper
  tolerance : ValidRatio w.tolerance

def InitialCross (w : StationaryWitness) : Prop :=
  w.initial_radius.numerator.val ^ 4 * w.initial_power.denominator.val ^ 3 ≤
    w.initial_power.numerator.val ^ 3 * w.initial_radius.denominator.val ^ 4

def CapCross (w : StationaryWitness) : Prop :=
  (w.korn.numerator.val ^ 2 * w.defect_cap.numerator.val ^ 4) *
      (w.cap_forcing.denominator.val ^ 3 * w.«parameters».density.denominator.val *
        w.«parameters».viscosity.denominator.val) ≤
    (w.cap_forcing.numerator.val ^ 3 * w.«parameters».density.numerator.val *
        w.«parameters».viscosity.numerator.val) *
      (w.korn.denominator.val ^ 2 * w.defect_cap.denominator.val ^ 4)

def RadiusCross (w : StationaryWitness) : Prop :=
  (w.initial_power.numerator.val * w.horizon.denominator.val * w.cap_forcing.denominator.val +
      w.horizon.numerator.val * w.cap_forcing.numerator.val * w.initial_power.denominator.val) ^ 3 *
      w.radius_upper.denominator.val ^ 4 ≤
    w.radius_upper.numerator.val ^ 4 *
      (w.initial_power.denominator.val * w.horizon.denominator.val *
        w.cap_forcing.denominator.val) ^ 3

def HeightCross (w : StationaryWitness) : Prop :=
  (w.observation_norm_squared.numerator.val * w.radius_upper.numerator.val ^ 2) *
      (w.height_upper.denominator.val ^ 2 * w.«parameters».density.denominator.val *
        w.«parameters».gravity.denominator.val) ≤
    (w.height_upper.numerator.val ^ 2 * w.«parameters».density.numerator.val *
        w.«parameters».gravity.numerator.val) *
      (w.observation_norm_squared.denominator.val * w.radius_upper.denominator.val ^ 2)

structure CrossWitness (w : StationaryWitness) : Prop where
  initial : InitialCross w
  cap : CapCross w
  radius : RadiusCross w
  height : HeightCross w

def Polynomial (w : StationaryWitness) : Prop :=
  Navier.Semantics.TractionCap.PolynomialWitness
    (ratioValue w.«parameters».density) (ratioValue w.«parameters».viscosity)
    (ratioValue w.«parameters».gravity) (ratioValue w.korn) (ratioValue w.defect_cap)
    (ratioValue w.horizon) (ratioValue w.initial_radius) (ratioValue w.initial_power)
    (ratioValue w.cap_forcing) (ratioValue w.radius_upper)
    (ratioValue w.observation_norm_squared) (ratioValue w.height_upper)

theorem ratio_nonneg (r : RawRatio) : 0 ≤ ratioValue r := by
  unfold ratioValue
  positivity

theorem ratio_pos {r : RawRatio} (valid : PositiveRatio r) : 0 < ratioValue r := by
  apply div_pos <;> exact_mod_cast (by first | exact valid.2 | exact valid.1)

theorem initial_real (w : StationaryWitness) (valid : ValidInput w) (cross : InitialCross w) :
    ratioValue w.initial_radius ^ 4 ≤ ratioValue w.initial_power ^ 3 := by
  have di : (0 : ℝ) < w.initial_radius.denominator.val := by exact_mod_cast valid.initial_radius
  have dq : (0 : ℝ) < w.initial_power.denominator.val := by exact_mod_cast valid.initial_power
  simp only [ratioValue, div_pow]
  apply (div_le_div_iff₀ (pow_pos di 4) (pow_pos dq 3)).2
  exact_mod_cast cross

theorem cap_real (w : StationaryWitness) (valid : ValidInput w) (cross : CapCross w) :
    ratioValue w.korn ^ 2 * ratioValue w.defect_cap ^ 4 ≤
      ratioValue w.cap_forcing ^ 3 * ratioValue w.«parameters».density *
        ratioValue w.«parameters».viscosity := by
  have dk : (0 : ℝ) < w.korn.denominator.val := by exact_mod_cast valid.korn
  have dg : (0 : ℝ) < w.defect_cap.denominator.val := by exact_mod_cast valid.defect_cap
  have dc : (0 : ℝ) < w.cap_forcing.denominator.val := by exact_mod_cast valid.cap_forcing
  have dr : (0 : ℝ) < w.«parameters».density.denominator.val := by exact_mod_cast valid.density.1
  have dm : (0 : ℝ) < w.«parameters».viscosity.denominator.val := by exact_mod_cast valid.viscosity.1
  simp only [ratioValue, div_pow, div_mul_div_comm]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  exact_mod_cast cross

theorem radius_real (w : StationaryWitness) (valid : ValidInput w) (cross : RadiusCross w) :
    (ratioValue w.initial_power + ratioValue w.horizon * ratioValue w.cap_forcing) ^ 3 ≤
      ratioValue w.radius_upper ^ 4 := by
  have dq : (0 : ℝ) < w.initial_power.denominator.val := by exact_mod_cast valid.initial_power
  have dt : (0 : ℝ) < w.horizon.denominator.val := by exact_mod_cast valid.horizon
  have dc : (0 : ℝ) < w.cap_forcing.denominator.val := by exact_mod_cast valid.cap_forcing
  have dy : (0 : ℝ) < w.radius_upper.denominator.val := by exact_mod_cast valid.radius_upper
  have combined : ratioValue w.initial_power + ratioValue w.horizon * ratioValue w.cap_forcing =
      ((w.initial_power.numerator.val : ℝ) * w.horizon.denominator.val * w.cap_forcing.denominator.val +
        w.horizon.numerator.val * w.cap_forcing.numerator.val * w.initial_power.denominator.val) /
      (w.initial_power.denominator.val * w.horizon.denominator.val * w.cap_forcing.denominator.val) := by
    unfold ratioValue
    field_simp
  rw [combined]
  simp only [ratioValue, div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  exact_mod_cast cross

theorem height_real (w : StationaryWitness) (valid : ValidInput w) (cross : HeightCross w) :
    ratioValue w.observation_norm_squared * ratioValue w.radius_upper ^ 2 ≤
      ratioValue w.height_upper ^ 2 * ratioValue w.«parameters».density *
        ratioValue w.«parameters».gravity := by
  have dn : (0 : ℝ) < w.observation_norm_squared.denominator.val := by
    exact_mod_cast valid.observation_norm_squared
  have dy : (0 : ℝ) < w.radius_upper.denominator.val := by exact_mod_cast valid.radius_upper
  have dh : (0 : ℝ) < w.height_upper.denominator.val := by exact_mod_cast valid.height_upper
  have dr : (0 : ℝ) < w.«parameters».density.denominator.val := by exact_mod_cast valid.density.1
  have dg : (0 : ℝ) < w.«parameters».gravity.denominator.val := by exact_mod_cast valid.gravity.1
  simp only [ratioValue, div_pow, div_mul_div_comm]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  exact_mod_cast cross

theorem polynomial_of_cross (w : StationaryWitness) (valid : ValidInput w) (cross : CrossWitness w) :
    Polynomial w := by
  exact {
    density_pos := ratio_pos valid.density
    viscosity_pos := ratio_pos valid.viscosity
    gravity_pos := ratio_pos valid.gravity
    korn_nonneg := ratio_nonneg _
    defect_cap_nonneg := ratio_nonneg _
    horizon_nonneg := ratio_nonneg _
    initial_radius_nonneg := ratio_nonneg _
    initial_power_nonneg := ratio_nonneg _
    cap_forcing_nonneg := ratio_nonneg _
    radius_upper_nonneg := ratio_nonneg _
    observation_norm_squared_nonneg := ratio_nonneg _
    height_upper_nonneg := ratio_nonneg _
    initial_power := initial_real w valid cross.initial
    cap_forcing := cap_real w valid cross.cap
    radius := radius_real w valid cross.radius
    height := height_real w valid cross.height
  }

end
end Navier.TractionCap.Numeric

/-- info: 'Navier.TractionCap.Numeric.polynomial_of_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.polynomial_of_cross
