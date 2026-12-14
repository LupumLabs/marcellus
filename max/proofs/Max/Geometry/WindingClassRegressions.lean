import Max.Geometry.WindingClass
import Mathlib.Data.Matrix.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Thin and broad current coordinates with a nonidentity volume metric. -/

namespace Max.WindingClass

open Matrix
open Max.PeriodLift (energy)

set_option autoImplicit false

private def curl : Matrix (Fin 2) (Fin 1) ℚ := !![0; 1]
private def broad : Fin 2 → ℚ := ![1, 0]
private def thin (t : ℚ) : Fin 2 → ℚ := ![1, t]
private def baseline : Matrix (Fin 2) (Fin 1) ℚ := !![0; -1]
private def defect (t : ℚ) : Fin 1 → ℚ := ![t]
private def currentMetric : Matrix (Fin 2) (Fin 2) ℚ := diagonal ![4, 1]
private def voltageMetric : Matrix (Fin 2) (Fin 2) ℚ := diagonal ![1 / 4, 1]

private theorem current_positive : currentMetric.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by decide +kernel) ?_
  intro x nonzero
  norm_num [currentMetric, star_trivial, dotProduct, Fin.sum_univ_two, mulVec_diagonal]
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := by
      intro h1
      apply nonzero
      funext i
      fin_cases i
      · exact h0
      · exact h1
    simpa [h0] using mul_self_pos.mpr h1
  · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (x 1)]

private theorem dual_metrics : currentMetric * voltageMetric = 1 := by decide +kernel

private theorem thin_filling (t : ℚ) : thin t - broad = curl *ᵥ ![t] := by
  funext i
  fin_cases i <;>
    norm_num [thin, broad, curl, Matrix.mulVec, dotProduct, Fin.sum_univ_one]

private theorem actual_defect (t : ℚ) : -(baselineᵀ *ᵥ thin t) = defect t := by
  have transposeBaseline : baselineᵀ = !![0, -1] := by decide +kernel
  rw [transposeBaseline]
  funext i
  fin_cases i
  norm_num [thin, defect, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Every closed correction that removes the thin port's actual baseline
defect costs at least t²/4 in energy on the unit field probe. -/
theorem closed_class_cost (t : ℚ) (correction : Matrix (Fin 2) (Fin 1) ℚ)
    (closed : curlᵀ * correction = 0)
    (realizes : ∀ e, thin t ⬝ᵥ (correction *ᵥ e) = (-(baselineᵀ *ᵥ thin t)) ⬝ᵥ e) :
    t ^ 2 ≤ 4 * energy voltageMetric (correction *ᵥ ![1]) := by
  rw [actual_defect] at realizes
  have h := closed_correction_energy_lower_bound current_positive dual_metrics
    (thin_filling t) closed realizes ![1]
  have broadEnergy : energy currentMetric broad = 4 := by decide +kernel
  rw [broadEnergy] at h
  simpa [defect, dotProduct, Fin.sum_univ_one] using h

private def thinOnlyLift (t : ℚ) : Fin 2 → ℚ := ![4 / (4 + t ^ 2), t / (4 + t ^ 2)]

/-- At t = 1000 the closed correction pays at least 250000 on the unit probe.
Its sharp pointwise optimum is attained. The normalized thin-only correction
costs less than one and preserves the selected period. -/
theorem full_class_and_thin_port :
    let closedCorrection := vecMulVec (classLift currentMetric broad) (defect 1000)
    let portCorrection := vecMulVec (thinOnlyLift 1000) (defect 1000)
    curlᵀ * closedCorrection = 0 ∧
      thin 1000 ⬝ᵥ (closedCorrection *ᵥ ![1]) = 1000 ∧
      energy voltageMetric (closedCorrection *ᵥ ![1]) = 250000 ∧
      thin 1000 ⬝ᵥ (portCorrection *ᵥ ![1]) = 1000 ∧
      energy voltageMetric (portCorrection *ᵥ ![1]) < 1 := by
  decide +kernel

/-- A small raw lift closure residual conceals order-one error when paired
with the exact filling. The actual correction has the same order-one curl
residual on the unit probe. -/
theorem filling_amplifies_closure_residual :
    let lift := thinOnlyLift 1000
    let correction := vecMulVec lift (defect 1000)
    let closure := curlᵀ *ᵥ lift
    0 < closure 0 ∧ closure 0 < 1 / 1000 ∧
      (99999 : ℚ) / 100000 < (![1000] : Fin 1 → ℚ) ⬝ᵥ closure ∧
      (curlᵀ * correction) *ᵥ ![1] = ![1000000 / 1000004] := by
  decide +kernel

end Max.WindingClass

/-- info: 'Max.WindingClass.closed_class_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingClass.closed_class_cost

/-- info: 'Max.WindingClass.full_class_and_thin_port' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingClass.full_class_and_thin_port

/-- info: 'Max.WindingClass.filling_amplifies_closure_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingClass.filling_amplifies_closure_residual
