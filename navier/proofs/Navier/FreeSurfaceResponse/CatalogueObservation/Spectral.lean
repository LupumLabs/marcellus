import Navier.FreeSurfaceResponse.CatalogueObservation.Mean
import Navier.FreeSurfaceResponse.Readout

/-! The current three-wave, two-real-phase catalogue on normalized full-torus
area. A fixed horizontal mask retains both phases and changes no physical state.
The omittedted energy is only this finite catalogue's representation remainder. -/

namespace Navier.FreeSurfaceResponse.CatalogueObservation

open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceHorizontalRealization
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

abbrev Coefficients := Fin 3 → Fin 2 → ℝ
abbrev Mask := Fin 3 → Bool

def phases (a : Coefficients) (mode : Fin 3) : PhaseVector := WithLp.toLp 2 (a mode)
def modeWeight (mode : Fin 3) : ℝ := ![1,4,5] mode
def energy (k0 : ℝ) (a : Coefficients) : ℝ :=
  ∑ mode, k0 ^ 2 * modeWeight mode * ((a mode 0) ^ 2 + (a mode 1) ^ 2)

def retain (mask : Mask) (a : Coefficients) : Coefficients :=
  fun mode phase => if mask mode then a mode phase else 0
def omitted (mask : Mask) (a : Coefficients) : Coefficients :=
  fun mode phase => if mask mode then 0 else a mode phase

def directionSlope (k0 : ℝ) (a : Coefficients) (direction x : Horizontal) : ℝ :=
  k0 * bandSlope responseBand (phases a) direction x

def meanNz (k0 : ℝ) (a : Coefficients) : ℝ :=
  patchMean (fun x => normalZ (directionSlope k0 a ![1,0] x) (directionSlope k0 a ![0,1] x))

theorem weight_nonnegative (mode : Fin 3) : 0 ≤ modeWeight mode := by
  fin_cases mode <;> norm_num [modeWeight]

theorem energy_nonnegative (k0 : ℝ) (a : Coefficients) : 0 ≤ energy k0 a := by
  apply Finset.sum_nonneg
  intro mode _
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (weight_nonnegative mode))
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem phase_square (a : Coefficients) (mode : Fin 3) :
    ‖phases a mode‖ ^ 2 = (a mode 0) ^ 2 + (a mode 1) ^ 2 := by
  simp [phases, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

theorem wave_weight (mode : Fin 3) :
    directionFactor (responseBand.frequency mode).wavevector ![1,0] ^ 2 +
      directionFactor (responseBand.frequency mode).wavevector ![0,1] ^ 2 = modeWeight mode := by
  rw [catalogue_words]
  fin_cases mode <;> norm_num [directionFactor, angle, modeWeight]

theorem direction_continuous (k0 : ℝ) (a : Coefficients) (direction : Horizontal) :
    Continuous (directionSlope k0 a direction) :=
  (bandSlope_continuous responseBand (phases a) direction).const_mul _

theorem direction_mean_square (k0 : ℝ) (a : Coefficients) (direction : Horizontal) :
    patchMean (fun x => directionSlope k0 a direction x ^ 2) =
      k0 ^ 2 * ∑ mode, directionFactor (responseBand.frequency mode).wavevector direction ^ 2 *
        ‖phases a mode‖ ^ 2 := by
  have representation : (fun x => directionSlope k0 a direction x ^ 2) =
      k0 ^ 2 • (fun x => bandSlope responseBand (phases a) direction x ^ 2) := by
    funext x
    simp [directionSlope, mul_pow]
  rw [representation, patchMean_smul, bandSlope_mean_square]

/-- Parseval with the actual catalogue and orthonormal sqrt(2)(cos,sin) phases. -/
theorem mean_slope_square (k0 : ℝ) (a : Coefficients) :
    patchMean (fun x => directionSlope k0 a ![1,0] x ^ 2 + directionSlope k0 a ![0,1] x ^ 2) =
      energy k0 a := by
  change patchMean ((fun x => directionSlope k0 a ![1,0] x ^ 2) +
    (fun x => directionSlope k0 a ![0,1] x ^ 2)) = _
  rw [patchMean_add (f := fun x => directionSlope k0 a ![1,0] x ^ 2)
    (g := fun x => directionSlope k0 a ![0,1] x ^ 2)
    ((direction_continuous _ _ _).pow 2) ((direction_continuous _ _ _).pow 2),
    direction_mean_square, direction_mean_square, ← mul_add, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro mode _
  rw [← add_mul, wave_weight, phase_square]
  ring

theorem energy_partition (k0 : ℝ) (mask : Mask) (a : Coefficients) :
    energy k0 a = energy k0 (retain mask a) + energy k0 (omitted mask a) := by
  unfold energy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro mode _
  cases chosen : mask mode <;> simp [retain, omitted, chosen]

theorem direction_difference (k0 : ℝ) (mask : Mask) (a : Coefficients)
    (direction x : Horizontal) :
    directionSlope k0 a direction x - directionSlope k0 (retain mask a) direction x =
      directionSlope k0 (omitted mask a) direction x := by
  unfold directionSlope bandSlope
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro mode _
  cases chosen : mask mode <;>
    simp [FreeSurfaceHorizontalRealization.slope, phases, retain, omitted, chosen]

theorem omittedted_mean_square (k0 : ℝ) (mask : Mask) (a : Coefficients) :
    patchMean (fun x =>
      (directionSlope k0 a ![1,0] x - directionSlope k0 (retain mask a) ![1,0] x) ^ 2 +
      (directionSlope k0 a ![0,1] x - directionSlope k0 (retain mask a) ![0,1] x) ^ 2) =
      energy k0 (omitted mask a) := by
  simp_rw [direction_difference]
  exact mean_slope_square k0 (omitted mask a)

theorem meanNz_bounds (k0 : ℝ) (a : Coefficients) :
    invRoot (energy k0 a) ≤ meanNz k0 a ∧ meanNz k0 a ≤ 1 := by
  have bounds := mean_normal_bounds (direction_continuous k0 a ![1,0])
    (direction_continuous k0 a ![0,1])
  simpa only [meanNz, mean_slope_square] using bounds

theorem meanNz_retention (k0 : ℝ) (mask : Mask) (a : Coefficients) :
    |meanNz k0 a - meanNz k0 (retain mask a)| ≤ min 1 (Real.sqrt (energy k0 (omitted mask a))) := by
  have bounds := mean_normal_difference (direction_continuous k0 a ![1,0])
    (direction_continuous k0 a ![0,1]) (direction_continuous k0 (retain mask a) ![1,0])
    (direction_continuous k0 (retain mask a) ![0,1])
  simpa only [meanNz, omittedted_mean_square] using bounds

theorem all_retained (k0 : ℝ) (mask : Mask) (a : Coefficients) (all : ∀ mode, mask mode = true) :
    retain mask a = a ∧ energy k0 (omitted mask a) = 0 ∧ |meanNz k0 a - meanNz k0 (retain mask a)| = 0 := by
  have same : retain mask a = a := by funext mode phase; simp [retain, all]
  refine ⟨same, ?_, by rw [same]; simp⟩
  simp [energy, omitted, all]

theorem zero_energy (k0 : ℝ) : energy k0 (fun _ _ => 0) = 0 := by simp [energy]

theorem flat_mean (k0 : ℝ) : meanNz k0 (fun _ _ => 0) = 1 := by
  simp [meanNz, directionSlope, bandSlope, FreeSurfaceHorizontalRealization.slope, phases, normalZ, invRoot, patchMean_const]

/-- The same functional in metre coordinates, normalized by the full torus. -/
theorem physical_mean_contact (p : Parameters) (a : Coefficients) :
    normalizedMean p (fun x => normalZ (physicalSlope p (phases a) ![1,0] x)
      (physicalSlope p (phases a) ![0,1] x)) = meanNz p.fundamental a := by
  simp only [normalizedMean, physicalSlope, smul_smul,
    mul_inv_cancel₀ p.fundamental_pos.ne', one_smul, meanNz, directionSlope]

end
end Navier.FreeSurfaceResponse.CatalogueObservation
