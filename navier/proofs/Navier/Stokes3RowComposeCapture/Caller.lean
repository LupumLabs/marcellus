import Navier.Stokes3CheckedProjectionCapture.Guard

/-! The exact post-seed normal row result and its derived capacity decision. -/

open Aeneas Aeneas.Std Result
open NavierStokes3RowComposeCapture (Carrier normalViscous fold_encloses_normalized_row projected_row_encloses)
open NavierStokes3PressureFoldCapture (Indices Admitted rowBound rowBox modeOf scaleOf)
open Navier.Stokes3ProjectionBoxCapture (Row Endpoints Frequency word)
open NavierStokes3CheckedProjectionCapture
  (frequency_returns project_checked_row_accepts project_checked_row_refuses)
open Navier.Stokes3Analytic
open Navier.Stokes3Analytic.Observation.HeatRowPhase

namespace NavierStokes3RowComposeCapture

set_option autoImplicit false

local notation "FoldFrame" => NavierStokes3PressureFoldCapture.cartesian.stokes3.certificate.observation.row.kernel.Frame
local notation "CheckedFrame" => NavierStokes3CheckedProjectionCapture.cartesian.stokes3.certificate.observation.row.kernel.Frame
local notation "foldRow" => NavierStokes3PressureFoldCapture.cartesian.stokes3.certificate.observation.row.kernel.pressure_fold
local notation "guardedProjection" => NavierStokes3CheckedProjectionCapture.cartesian.stokes3.certificate.observation.row.kernel.project_checked_row
local notation "accepted" => core.result.Result.Ok
local notation "refused" => core.result.Result.Err NavierStokes3CheckedProjectionCapture.cartesian.stokes3.certificate.CertificateRefusal.Capacity

/-- Both separately emitted roots use the same Rust Frame. The generated
Lean types have different namespaces. This adapter preserves every field. -/
def checkedFrame (x : FoldFrame) : CheckedFrame where
  scale := x.scale
  period := x.period
  half := x.half
  adjugate := x.adjugate
  determinant := x.determinant
  axis := x.axis
  component := x.component
  support := x.support
  values := x.values
  sinc := x.sinc
  extent := x.extent
  viscous := x.viscous
  decay := x.decay

open Classical in

/-- The exact fold return is used by the emitted post-row projection helper.
Its Rust Capacity outcome occurs precisely outside the endpoint cap, and
its successful return encloses the normalized analytic normal row. The
supplied viscous box is the only unexecuted prefix of this composition. -/

theorem normal_fold_then_checked_projection
    (frame : FoldFrame) (products : Slice Endpoints)
    (l : Indices) (b c : Usize) (L : Lengths) (P : Trace.Patch) (v : Coeff)
    (admitted : Admitted frame products l b c L P v)
    (S : Finset Mode) (carrier : Carrier frame S)
    (seed : Row) (nu D : ℝ) (seedCap : rowBound seed ((2 : ℤ)^77))
    (seedExact : rowBox seed (normalViscous nu D frame L P l))
    (frequencyCap : ∀ i : Fin 3, |scaleOf frame i * modeOf l i| ≤ (2 : ℤ)^20)
    (nonzero : ∃ i : Fin 3, scaleOf frame i * modeOf l i ≠ 0) :
    let X := normalizedRow nu D (scaleOf frame) L P v S P.axis (modeOf l)
    ∃ x, foldRow seed frame products l b c = ok x ∧
      (if rowBound x ((2 : ℤ)^59) then
        ∃ raw, guardedProjection x (checkedFrame frame) l = ok (accepted raw) ∧
          0 ≤ raw.val ∧ (2 : ℝ)^48 * ‖X - pressureSymbol (wave (scaleOf frame) (modeOf l)) X‖ ≤ raw.val
      else guardedProjection x (checkedFrame frame) l = ok refused) := by
  classical
  intro X
  obtain ⟨x, foldCall, safe, enclosure⟩ :=
    fold_encloses_normalized_row frame products l b c L P v admitted S carrier seed nu D seedCap seedExact
  refine ⟨x, foldCall, ?_⟩
  by_cases capacity : rowBound x ((2 : ℤ)^59)
  · rw [if_pos capacity]
    obtain ⟨g, gCall, gVal⟩ := frequency_returns (checkedFrame frame) l frequencyCap
    have meaning (i : Fin 3) : (word g i).val = scaleOf frame i * modeOf l i := gVal i
    have gCap (i : Fin 3) : |(word g i).val| ≤ (2 : ℤ)^20 := by rw [meaning]; exact frequencyCap i
    have gNonzero : ∃ i : Fin 3, (word g i).val ≠ 0 := by
      obtain ⟨i, hi⟩ := nonzero
      exact ⟨i, by rwa [meaning]⟩
    obtain ⟨raw, proj, rawNN, bound⟩ := projected_row_encloses x X g (scaleOf frame) (modeOf l)
      capacity gCap gNonzero meaning enclosure
    exact ⟨raw, project_checked_row_accepts x (checkedFrame frame) l capacity g raw gCall proj, rawNN, bound⟩
  · rw [if_neg capacity]
    exact project_checked_row_refuses x (checkedFrame frame) l safe capacity

end NavierStokes3RowComposeCapture

/-- info: 'NavierStokes3RowComposeCapture.normal_fold_then_checked_projection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3RowComposeCapture.normal_fold_then_checked_projection
