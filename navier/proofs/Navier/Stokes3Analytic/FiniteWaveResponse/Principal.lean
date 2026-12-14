import Navier.FiniteWaveBudgetSource.Checks
import Navier.FiniteWaveBudgetSource.Soundness
import Navier.Stokes3Analytic.FiniteWaveResponse.Comparison
import Navier.Stokes3Analytic.FiniteWaveResponse.Schur
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The successful captured finite-wave scalar check, coupled to the physical comparison
and the domain-preserving block inverse. The infinite complement and the bounds
on the field-dependent blocks are premises. -/

set_option autoImplicit false

namespace Navier.Stokes3Analytic.FiniteWaveResponse

open Aeneas.Std
open Navier.FiniteWaveBudgetSource

noncomputable section

/-- The molecular mean block at viscosity 1/20 and b = (π/64,0,0). -/
def principalMeanDiagonal : TransverseMean →L[ℂ] TransverseMean :=
  (-(Real.pi ^ 2 / 81920 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ TransverseMean

private theorem principal_shift_budget :
    (1 / 100000 : ℝ) < min (11 / 100) (6 / 100000) ∧
      eta (11 / 100) (1 / 100000) (6 / 100000) (301 / 1000000)
        (117 / 10000) (229 / 250) (605672 / 10 ^ 10) (10072 / 1000000000000) < 1 := by
  let o := principal (10000000#u64)
  have hc : decode o.c = 11 / 100 := by
    change (110000000000 : ℝ) / 1000000000000 = _
    norm_num
  have hs : decode o.sigma = 1 / 100000 := by
    change (10000000 : ℝ) / 1000000000000 = _
    norm_num
  have hm : decode o.mu = 6 / 100000 := by
    change (60000000 : ℝ) / 1000000000000 = _
    norm_num
  have ht : decode o.t = 301 / 1000000 := by
    change (301000000 : ℝ) / 1000000000000 = _
    norm_num
  have hC : decode o.return_bound = 117 / 10000 := by
    change (11700000000 : ℝ) / 1000000000000 = _
    norm_num
  have hY : decode o.response_norm = 229 / 250 := by
    change (916000000000 : ℝ) / 1000000000000 = _
    norm_num
  have hr : decode o.full_defect = 605672 / 10 ^ 10 := by
    change (60567200 : ℝ) / 1000000000000 = _
    norm_num
  have ha : decode o.mean_error = 10072 / 1000000000000 := rfl
  have h := check_finite_wave_sound (o := o) principal_shift_accepted
  simpa only [hc, hs, hm, ht, hC, hY, hr, ha] using h

/-- The accepted principal ledger gives a two-sided inverse on Re(z) ≥ -1/100000
for the stated graph-domain realization and the physical exact-base block bounds. -/
theorem principal_shift_block_resolvent
    {D Q : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (j H : D →L[ℂ] Q) (B : TransverseMean →L[ℂ] Q) (C : Q →L[ℂ] TransverseMean)
    (Y : TransverseMean →L[ℂ] D)
    (hQ : ∀ z : ℂ, -(1 / 100000 : ℝ) ≤ z.re →
      ∃ E : D ≃L[ℂ] Q, E.toContinuousLinearMap = shift j H z ∧
        ‖j.comp E.symm.toContinuousLinearMap‖ ≤ 1 / (11 / 100 - 1 / 100000))
    (hC : ‖C‖ ≤ 117 / 10000) (hY : ‖j.comp Y‖ ≤ 229 / 250)
    (hr : ‖B + H.comp Y‖ ≤ 605672 / 10 ^ 10)
    (ha : ‖principalMeanDiagonal + C.comp (j.comp Y) - principalComparison‖ ≤
      1007195 / 100000000000000) :
    ∀ z : ℂ, -(1 / 100000 : ℝ) ≤ z.re →
      ∃ U : (TransverseMean × D) ≃L[ℂ] (TransverseMean × Q),
        U.toContinuousLinearMap = blockPencil j H principalMeanDiagonal B C z := by
  obtain ⟨hgap, hbudget⟩ := principal_shift_budget
  have hmean :
      (1007195 / 100000000000000 : ℝ) ≤ 10072 / 1000000000000 :=
    principal_mean_error_outward (10000000#u64)
  exact halfPlane_block_resolvent j H principalMeanDiagonal principalComparison B C Y
    (hgap.trans_le (min_le_left _ _)) (hgap.trans_le (min_le_right _ _))
    principalComparison_dissipative hQ hC hY principalComparison_norm hr (ha.trans hmean) hbudget

end

/-- info: 'Navier.Stokes3Analytic.FiniteWaveResponse.principal_shift_block_resolvent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms principal_shift_block_resolvent

end Navier.Stokes3Analytic.FiniteWaveResponse
