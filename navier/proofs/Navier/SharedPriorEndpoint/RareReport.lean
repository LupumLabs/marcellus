import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Navier.SharedPriorEndpoint.Endpoint

/-! Three atoms retain the full conditional range under an arbitrarily small
unconditional report budget. -/

namespace Navier.SharedPriorEndpoint.RareReport

open Navier.PersistentConditioning.Continuation.Weights (readout readout_apply)

def regions : Regions (Fin 3) where
  report := {a | a ≠ 2}
  hit := {0}
  hitSubset := by
    intro a ha
    have h : a = 0 := ha
    simp [h]

noncomputable def law (budget : ℚ) : Unit → Constraint (Fin 3) := fun _ =>
  ⟨indicator regions.report, budget, .atMost⟩

def prior (report hit : ℚ) : Fin 3 → ℚ := ![hit, report - hit, 1 - report]

theorem reportMass_prior (report hit : ℚ) : regions.reportMass (prior report hit) = report := by
  classical
  simp [Regions.reportMass, readout_apply, indicator, regions, prior, Fin.sum_univ_three]

theorem hitMass_prior (report hit : ℚ) : regions.hitMass (prior report hit) = hit := by
  classical
  simp [Regions.hitMass, readout_apply, indicator, regions, prior]

theorem prior_feasible {budget report hit : ℚ} (hit_nonneg : 0 ≤ hit) (hit_le : hit ≤ report)
    (report_le_one : report ≤ 1) (report_le_budget : report ≤ budget) :
    Feasible (law budget) (prior report hit) := by
  constructor
  · intro a
    fin_cases a <;> simp [prior, hit_nonneg, hit_le, report_le_one]
  · simp [prior, Fin.sum_univ_three]
  · intro _
    change regions.reportMass (prior report hit) ≤ budget
    simpa [reportMass_prior] using report_le_budget

noncomputable def budgetDual (budget : ℚ) : Dual (law budget) where
  normalization := 0
  price := fun _ => 1
  admitted := by
    intro _
    norm_num [law, Constraint.admitsPrice]

theorem budgetDual_dominates (budget : ℚ) (a : Fin 3) :
    regions.signedRow .upper 0 a ≤ (budgetDual budget).coefficient a := by
  classical
  simp only [Regions.signedRow, zero_mul, sub_zero, Dual.coefficient, budgetDual,
    Fintype.sum_unique, law, one_mul, zero_add]
  by_cases hit : a ∈ regions.hit
  · simp [indicator, hit, regions.hitSubset hit]
  · by_cases report : a ∈ regions.report <;> simp [indicator, hit, report]

/-- Even exact coordinate domination can leave a positive scalar cost. This
cost can tend to zero while certifying zero as the ratio upper remains false. -/
theorem absolute_residual_control {budget : ℚ} (positive : 0 < budget) (bounded : budget ≤ 1) :
    (∀ w, Feasible (law budget) w → readout (regions.signedRow .upper 0) w ≤ budget) ∧
    Feasible (law budget) (prior budget budget) ∧ Feasible (law budget) (prior budget 0) ∧
    regions.reportMass (prior budget budget) = budget ∧
    regions.reportMass (prior budget 0) = budget ∧
    regions.hitMass (prior budget budget) / regions.reportMass (prior budget budget) = 1 ∧
    regions.hitMass (prior budget 0) / regions.reportMass (prior budget 0) = 0 ∧
    ∀ tolerance, ¬ EndpointAssessment (law budget) regions .upper 0 tolerance := by
  have hit := prior_feasible positive.le le_rfl bounded le_rfl
  have miss := prior_feasible (le_refl 0) positive.le bounded le_rfl
  have hitRatio : regions.hitMass (prior budget budget) / regions.reportMass (prior budget budget) = 1 := by
    simp [hitMass_prior, reportMass_prior, positive.ne']
  refine ⟨fun w feasible => ?_, hit, miss, reportMass_prior _ _, reportMass_prior _ _,
    hitRatio, by simp [hitMass_prior, reportMass_prior], fun tolerance assessed => ?_⟩
  · have h := (budgetDual budget).readout_le_cost feasible (budgetDual_dominates budget)
    simpa [Dual.cost, budgetDual, law] using h
  · have h := assessed.universal _ hit (by simpa [reportMass_prior] using positive)
    norm_num [hitRatio, Direction.slack] at h

theorem realize_ratio {budget value : ℚ} (positive : 0 < budget) (bounded : budget ≤ 1)
    (lo : 0 ≤ value) (hi : value ≤ 1) :
    ∃ w, Feasible (law budget) w ∧ 0 < regions.reportMass w ∧
      regions.hitMass w / regions.reportMass w = value := by
  have hit_le : budget * value ≤ budget := by simpa using mul_le_mul_of_nonneg_left hi positive.le
  refine ⟨prior budget (budget * value), prior_feasible (mul_nonneg positive.le lo) hit_le
    bounded le_rfl, ?_, ?_⟩
  · rwa [reportMass_prior]
  · rw [reportMass_prior, hitMass_prior, mul_comm, mul_div_cancel_right₀ _ positive.ne']

theorem no_positive_report_floor {budget floor : ℚ} (positive : 0 < budget) (bounded : budget ≤ 1)
    (floor_positive : 0 < floor) :
    ∃ w, Feasible (law budget) w ∧ 0 < regions.reportMass w ∧ regions.reportMass w < floor := by
  let report := min budget (floor / 2)
  have report_positive : 0 < report := lt_min positive (div_pos floor_positive (by norm_num))
  have report_le_budget : report ≤ budget := min_le_left _ _
  refine ⟨prior report 0, prior_feasible le_rfl report_positive.le
    (report_le_budget.trans bounded) report_le_budget, ?_, ?_⟩
  · simpa [reportMass_prior] using report_positive
  · simp only [reportMass_prior]
    apply (min_le_right budget (floor / 2)).trans_lt
    apply (div_lt_iff₀ (by norm_num : (0 : ℚ) < 2)).mpr
    rw [mul_two]
    exact lt_add_of_pos_right _ floor_positive

end Navier.SharedPriorEndpoint.RareReport
