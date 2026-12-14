import Navier.Semantics.TractionCapWork

/-! Zero and signed-work cases for the conditional stationary comparison.

The numerical equality cases test the algebraic ledger, not realizability by
a physical flow. Zero energy at one time does not establish persistence from
zero under a nonzero cap.
-/

namespace Navier.Semantics.TractionCapWorkRegressions

open MeasureTheory Set TractionCapBoundary TractionCap TractionCapWork

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private theorem work_zero_of_scaled_nonpos {rho mu W : ℝ}
    (hrho : 0 < rho) (hmu : 0 < mu) (bound : W ^ 4 * rho * mu ≤ 0) : W = 0 := by
  have scaled : W ^ 4 * (rho * mu) ≤ 0 * (rho * mu) := by
    simpa only [mul_assoc, zero_mul] using bound
  have nonpositive := (mul_le_mul_iff_of_pos_right (mul_pos hrho hmu)).mp scaled
  exact eq_zero_of_pow_eq_zero (le_antisymm nonpositive (by positivity))

theorem zero_energy_forces_zero_work {rho mu K G D W : ℝ}
    (hrho : 0 < rho) (hmu : 0 < mu)
    (quartic : W ^ 4 * rho * mu ≤ 2 * K ^ 2 * G ^ 4 * 0 * D) : W = 0 := by
  apply work_zero_of_scaled_nonpos hrho hmu
  simpa using quartic

theorem zero_dissipation_forces_zero_work {rho mu K G e W : ℝ}
    (hrho : 0 < rho) (hmu : 0 < mu)
    (quartic : W ^ 4 * rho * mu ≤ 2 * K ^ 2 * G ^ 4 * e * 0) : W = 0 := by
  apply work_zero_of_scaled_nonpos hrho hmu
  simpa using quartic

theorem zero_cap_preserves_nonincrease {edot D W Tn : ℝ}
    (balance : edot / 2 + D ≤ -W) (work : |W| ≤ 0 * Tn) :
    W = 0 ∧ edot + 2 * D ≤ 0 := by
  have zero_work : W = 0 := abs_eq_zero.mp (le_antisymm (by simpa using work) (abs_nonneg W))
  constructor
  · exact zero_work
  · rw [zero_work] at balance
    linarith

theorem favorable_signed_work {edot D W : ℝ}
    (balance : edot / 2 + D ≤ -W) (favorable : 0 ≤ W) : edot + 2 * D ≤ 0 := by
  linarith

/-- This equality case fixes the sign of W and the retained dissipation factor. -/
theorem adverse_work_equality_case :
    (1 : ℝ) + 1 / 2 ≤ (3 / 2 : ℝ) * capRate 1 1 1 1 * 1 ^ (1 / 3 : ℝ) ∧
      (1 : ℝ) + 1 / 2 = (3 / 2 : ℝ) * capRate 1 1 1 1 * 1 ^ (1 / 3 : ℝ) := by
  constructor
  · exact stationary_dissipation_bound_of_work
      (rho := 1) (mu := 1) (K := 1) (G := 1) (e := 1) (edot := 1) (D := 1 / 2) (W := -1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num [capRate]

/-- Every step of the norm ledger is an equality at these scalar values. -/
theorem norm_ledger_equality_case :
    (-1 : ℝ) ^ 4 * 1 * 1 ≤ 2 * 1 ^ 2 * 1 ^ 4 * 1 * (1 / 2) ∧
      (-1 : ℝ) ^ 4 * 1 * 1 = 2 * 1 ^ 2 * 1 ^ 4 * 1 * (1 / 2) := by
  constructor
  · exact work_fourth_of_trace_korn
      (rho := 1) (mu := 1) (K := 1) (G := 1) (e := 1) (D := 1 / 2) (W := -1)
      (V := 1) (Vz := 1 / 2) (Eps := 1 / 2) (Tn := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num

theorem zero_trace_nonzero_cap {W : ℝ} (work : |W| ≤ 2 * 0) : W = 0 := by
  exact abs_eq_zero.mp (le_antisymm (by simpa using work) (abs_nonneg W))

theorem zero_top_velocity_with_nonzero_cap {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (B : X → Cartesian) (hB : MemLp B 2 μ)
    (cap : (∫ x, ‖B x‖ ^ 2 ∂μ) ≤ (2 : ℝ) ^ 2) :
    |∫ x, inner ℝ (B x) (0 : Cartesian) ∂μ| ≤ 0 := by
  have paired := boundary_work_le (by norm_num : (0 : ℝ) ≤ 2)
    B (fun _ => (0 : Cartesian)) hB MemLp.zero cap
  change |∫ x, inner ℝ (B x) (0 : Cartesian) ∂μ| ≤ 2 * ‖(0 : Lp Cartesian 2 μ)‖ at paired
  simpa only [norm_zero, mul_zero] using paired

def constantWorkWitness : PolynomialWitness 1 1 1 1 1 1 1 1 1 2 1 2 := by
  constructor <;> norm_num

/-- A nonzero available cap is compatible with zero actual work and a constant
nonzero energy. The time wrapper derives its own differential forcing premise. -/
theorem nonzero_cap_zero_work_time_composition : (1 : ℝ) ≤ 2 ^ 2 := by
  apply constantWorkWitness.square_radius_bound_of_work
    (e := fun _ : ℝ => (1 : ℝ)) (edot := fun _ : ℝ => (0 : ℝ))
    (D := fun _ : ℝ => (0 : ℝ)) (W := fun _ : ℝ => (0 : ℝ))
  · exact continuousOn_const
  · intro t ht
    norm_num
  · intro t ht
    exact hasDerivAt_const t 1
  · intro t ht
    norm_num
  · intro t ht
    norm_num
  · intro t ht
    norm_num
  · norm_num

end

end Navier.Semantics.TractionCapWorkRegressions

/-- info: 'Navier.Semantics.TractionCapWorkRegressions.zero_energy_forces_zero_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapWorkRegressions.zero_energy_forces_zero_work

/-- info: 'Navier.Semantics.TractionCapWorkRegressions.zero_dissipation_forces_zero_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapWorkRegressions.zero_dissipation_forces_zero_work

/-- info: 'Navier.Semantics.TractionCapWorkRegressions.zero_cap_preserves_nonincrease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapWorkRegressions.zero_cap_preserves_nonincrease

/-- info: 'Navier.Semantics.TractionCapWorkRegressions.favorable_signed_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapWorkRegressions.favorable_signed_work

/-- info: 'Navier.Semantics.TractionCapWorkRegressions.adverse_work_equality_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapWorkRegressions.adverse_work_equality_case

/-- info: 'Navier.Semantics.TractionCapWorkRegressions.norm_ledger_equality_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapWorkRegressions.norm_ledger_equality_case

/-- info: 'Navier.Semantics.TractionCapWorkRegressions.zero_trace_nonzero_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapWorkRegressions.zero_trace_nonzero_cap

/-- info: 'Navier.Semantics.TractionCapWorkRegressions.zero_top_velocity_with_nonzero_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapWorkRegressions.zero_top_velocity_with_nonzero_cap

/-- info: 'Navier.Semantics.TractionCapWorkRegressions.constantWorkWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapWorkRegressions.constantWorkWitness

/-- info: 'Navier.Semantics.TractionCapWorkRegressions.nonzero_cap_zero_work_time_composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapWorkRegressions.nonzero_cap_zero_work_time_composition
