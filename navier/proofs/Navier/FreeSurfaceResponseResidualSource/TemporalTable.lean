import Navier.FreeSurfaceResponseResidualSource.OwnerWords
import Navier.FreeSurfaceResponse.ResidualMoments

/-! The actual reconstruction's integer temporal weights are exactly the
declared BE/Radau interpolation coefficients. No stage equation or vanishing
interstage defect is assumed. Physical rates still divide by stored duration. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.TemporalTable

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response free_surface.response.residual
open scoped BigOperators

def pair (method : Method) (power stage : Fin 3) : I64 × U64 :=
  match method with
  | .BackwardEuler =>
    (![![(1#i64, 1#u64), (0#i64, 1#u64), (0#i64, 1#u64)],
       ![((-1)#i64, 1#u64), (1#i64, 1#u64), (0#i64, 1#u64)],
       ![(0#i64, 1#u64), (0#i64, 1#u64), (0#i64, 1#u64)]] :
      Fin 3 → Fin 3 → I64 × U64) power stage
  | .RadauIIA =>
    (![![(1#i64, 1#u64), (0#i64, 1#u64), (0#i64, 1#u64)],
       ![((-4)#i64, 1#u64), (9#i64, 2#u64), ((-1)#i64, 2#u64)],
       ![(3#i64, 1#u64), ((-9)#i64, 2#u64), (3#i64, 2#u64)]] :
      Fin 3 → Fin 3 → I64 × U64) power stage

theorem actual_call (method : Method) (power stage : Fin 3) :
    assembly.time_weight method (OwnerWords.address power (by decide))
        (OwnerWords.address stage (by decide)) = ok (pair method power stage) := by
  cases method <;> fin_cases power <;> fin_cases stage
  all_goals rfl

theorem bounds (method : Method) (power stage : Fin 3) :
    -9 ≤ (pair method power stage).1.val ∧ (pair method power stage).1.val ≤ 9 ∧
      ((pair method power stage).2.val = 1 ∨ (pair method power stage).2.val = 2) := by
  cases method <;> fin_cases power <;> fin_cases stage
  all_goals norm_num [pair]

def weight (method : Method) (power stage : Fin 3) : ℚ :=
  ((pair method power stage).1.val : ℚ) / ((pair method power stage).2.val : ℚ)

theorem euler_action (values : Fin 3 → ℚ) (power : Fin 3) :
    (∑ stage : Fin 3, weight .BackwardEuler power stage * values stage) =
      Navier.FreeSurfaceResponse.ResidualMoments.eulerCoefficients (values 0) (values 1) power := by
  fin_cases power
  all_goals norm_num [weight, pair, Fin.sum_univ_succ,
    Navier.FreeSurfaceResponse.ResidualMoments.eulerCoefficients]
  all_goals ring

def radauCoefficients (old first last : ℚ) : Fin 3 → ℚ :=
  ![old, -4*old+(9/2)*first-(1/2)*last, 3*old-(9/2)*first+(3/2)*last]

theorem radau_action (values : Fin 3 → ℚ) (power : Fin 3) :
    (∑ stage : Fin 3, weight .RadauIIA power stage * values stage) =
      radauCoefficients (values 0) (values 1) (values 2) power := by
  fin_cases power
  all_goals norm_num [weight, pair, Fin.sum_univ_succ, radauCoefficients]
  all_goals ring

/-- The rational table is the exact scalar restriction of the accepted real path. -/
theorem radau_coefficients_cast (old first last : ℚ) (power : Fin 3) :
    (radauCoefficients old first last power : ℝ) =
      Navier.FreeSurfaceResponse.ResidualMoments.radauCoefficients
        (old : ℝ) (first : ℝ) (last : ℝ) power := by
  fin_cases power
  all_goals norm_num [radauCoefficients,
    Navier.FreeSurfaceResponse.ResidualMoments.radauCoefficients, smul_eq_mul]

theorem common_denominator (method : Method) (power stage : Fin 3) :
    (pair method power stage).2.val ∣ 5040 := by
  obtain ⟨_, _, one | two⟩ := bounds method power stage
  · rw [one]
    exact one_dvd _
  · rw [two]
    decide

end Navier.FreeSurfaceResponseResidualSource.TemporalTable
