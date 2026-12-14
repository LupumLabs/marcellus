import Max.Fracture.FrozenPatchLifetimeHeat

/-! # Exact lifetime controls

Two physical patches agree on the calibrated zero-drop heat pair and straddle
the lifetime cut at ten. Exact arithmetic also detects the change in endpoint
attainment when the calibrated squared drive is a rational square.
-/

namespace Max.FrozenPatchLifetimeHeatRegressions

open FrozenPatchLifetimeHeat
open Filter
set_option autoImplicit false

/-- A single drive attains eight. The slow-plus-fast fit has lifetime 26.
Both initial zero-drop readings are one and both second readings are 7/8. -/
theorem equal_heats_split_lifetimes :
    FitsLifetime (1/4) 8 (singleDrive (1/2)) (fun _ => 4) ∧
    FitsLifetime (1/4) 26 (![1/4, 1] : Fin 2 → ℚ) (![64/5, 1/5] : Fin 2 → ℚ) := by
  constructor
  · have attained := realize_endpoint (a := 1/4) (x := 1/2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    norm_num at attained
    exact attained
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [Set.mem_Icc]
    all_goals
      norm_num [heat_eq_sum, remaining, Fin.sum_univ_two, activeWeight,
        FrozenPatchReachableSummary.evolve_apply]

/-- The marked endpoint budget 4 is unattainable for H₁=3/4, while the displayed
nearby rational interior value is accepted. The square-speed endpoint at
H₁=7/8 and the out-of-domain guard give the two other replay outcomes. -/
theorem membership_controls :
    checkBudget (1/2) 4 = some false ∧
    checkBudget (1/2) (4+1/1000000) = some true ∧
    checkBudget (1/4) 8 = some true ∧
    checkBudget 1 2 = none := by
  decide +kernel

/-- At the edge of the calibration domain the checker refuses even though a
unit-drive patch realizes the proposed budget. -/
theorem feasible_guard_boundary :
    checkBudget 1 2 = none ∧ FitsLifetime 1 2 (singleDrive 1) 1 := by
  refine ⟨by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro i
    norm_num [singleDrive, Set.mem_Icc]
  · norm_num [unit_atom_heat]
  · norm_num [unit_atom_heat]
  · norm_num [unit_atom_remaining]

/-- At drive two the algebraic remainder exists and the heat reads alternate. -/
theorem divergent_heat_with_remainder :
    remaining (singleDrive 2) 1 0 = 2 ∧
      ¬ Summable (fun n : ℕ => (heatAt (singleDrive 2) 1 n : ℝ)) := by
  refine ⟨by norm_num [unit_atom_remaining], ?_⟩
  intro series
  have limits := series.tendsto_atTop_zero.abs
  have magnitude : (fun n : ℕ => |(heatAt (singleDrive 2) 1 n : ℝ)|) = fun _ => 4 := by
    funext n
    rw [unit_atom_heat]
    push_cast
    norm_num [abs_mul, abs_pow]
  rw [magnitude, abs_zero] at limits
  exact (by norm_num : (4 : ℝ) ≠ 0) (tendsto_nhds_unique tendsto_const_nhds limits)

end Max.FrozenPatchLifetimeHeatRegressions
