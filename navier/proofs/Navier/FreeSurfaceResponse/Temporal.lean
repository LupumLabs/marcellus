import Navier.Semantics.FreeSurfaceModeStateSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Time algebra for arbitrary candidates in the accepted energy space.
No discrete solve, vanishing residual or continuous kinematic premise is used. -/

namespace Navier.FreeSurfaceResponse.Temporal

open scoped RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def energy (x : E) : ℝ := ‖x‖ ^ 2 / 2
def weighted (q : Fin 2 → ℝ) : ℝ := 3/4 * q 0 + 1/4 * q 1

def numerator (old : E) (stages : Fin 2 → E) (stage : Fin 2) : E :=
  if stage = 0 then (3 : ℝ) • stages 0 + stages 1 - (4 : ℝ) • old
  else (-9 : ℝ) • stages 0 + (5 : ℝ) • stages 1 + (4 : ℝ) • old

def defect (old : E) (stages : Fin 2 → E) : E :=
  (3 : ℝ) • stages 0 - stages 1 - (2 : ℝ) • old

def radauLoss (old : E) (stages : Fin 2 → E) : ℝ := ‖defect old stages‖ ^ 2 / 8

theorem euler_pairing (old next : E) :
    inner ℝ next (next - old) = energy next - energy old + ‖next - old‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real]
  simp only [energy, inner_sub_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm old next]
  ring

theorem radau_pairing (old : E) (stages : Fin 2 → E) :
    weighted (fun stage => inner ℝ (stages stage) (numerator old stages stage)) / 2 =
      energy (stages 1) - energy old + radauLoss old stages := by
  simp only [weighted, numerator, Fin.isValue, reduceIte, one_ne_zero,
    energy, radauLoss, defect, ← real_inner_self_eq_norm_sq,
    inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, inner_smul_right]
  rw [real_inner_comm (stages 1) (stages 0), real_inner_comm old (stages 0),
    real_inner_comm old (stages 1)]
  ring

theorem radauLoss_nonnegative (old : E) (stages : Fin 2 → E) : 0 ≤ radauLoss old stages := by
  unfold radauLoss
  positivity

def quadratic (old first last theta : ℝ) : ℝ :=
  old + (9/2 * theta * (1-theta)) * (first-old) +
    (3/2 * theta * (theta-1/3)) * (last-old)

def quadraticRate (dt old first last theta : ℝ) : ℝ :=
  ((9/2-9*theta) * (first-old) + (3*theta-1/2) * (last-old)) / dt

def stageRate (dt old first last : ℝ) (stage : Fin 2) : ℝ :=
  if stage = 0 then (3*first+last-4*old)/(2*dt)
  else (-9*first+5*last+4*old)/(2*dt)

theorem quadratic_derivative (dt old first last theta : ℝ) (nonzero : dt ≠ 0) :
    HasDerivAt (fun t => quadratic old first last t)
      (dt * quadraticRate dt old first last theta) theta := by
  convert! (((hasDerivAt_id theta).mul_const (9/2 : ℝ)).mul
      ((hasDerivAt_id theta).const_sub 1)).mul_const (first-old) |>.add
      ((((hasDerivAt_id theta).mul_const (3/2 : ℝ)).mul
        ((hasDerivAt_id theta).sub_const (1/3 : ℝ))).mul_const (last-old)) |>.const_add old using 1
  · funext t; simp [quadratic]; ring
  · dsimp [quadraticRate]; field_simp; ring

theorem kinematic_defect (dt oldEta firstEta lastEta oldE firstE lastE theta : ℝ)
    (positive : dt ≠ 0) :
    quadraticRate dt oldEta firstEta lastEta theta - quadratic oldE firstE lastE theta =
      (3/2) * (3*firstE-lastE-2*oldE) * (theta-1/3) * (theta-1) +
        (3/2)*(1-theta)*(stageRate dt oldEta firstEta lastEta 0-firstE) +
        (3*theta-1)/2*(stageRate dt oldEta firstEta lastEta 1-lastE) := by
  simp only [quadraticRate, quadratic, stageRate, Fin.isValue, reduceIte, one_ne_zero]
  field_simp
  ring

theorem kinematic_defect_square_integral (c : ℝ) :
    (∫ theta in (0 : ℝ)..1, ((3/2)*c*(theta-1/3)*(theta-1))^2) = c^2/30 := by
  have expand : (fun theta : ℝ => ((3/2)*c*(theta-1/3)*(theta-1))^2) =
      (fun theta => (9/4*c^2)*theta^4 - (6*c^2)*theta^3 +
        (11/2*c^2)*theta^2 - (2*c^2)*theta + c^2/4) := by funext theta; ring
  rw [expand, intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_add, intervalIntegral.integral_sub]
  all_goals try exact Continuous.intervalIntegrable (by fun_prop) _ _
  norm_num [intervalIntegral.integral_const_mul, integral_pow]
  rw [intervalIntegral.integral_const_mul]
  norm_num [integral_id]
  ring

end
end Navier.FreeSurfaceResponse.Temporal
