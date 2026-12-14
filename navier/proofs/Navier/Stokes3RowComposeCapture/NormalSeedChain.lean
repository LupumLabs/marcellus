import Navier.Stokes3RowComposeCapture.Caller
import Navier.Stokes3ViscousSeedCapture.Seed

/-! Bind the original normal row's leaf calls from the physical input boxes
through the exact capacity decision. -/

open Aeneas Aeneas.Std Result
open NavierStokes3RowComposeCapture (Carrier checkedFrame normal_fold_then_checked_projection)
open NavierStokes3PressureFoldCapture (Admitted Indices lookupIndex modeOf rowBound scaleOf sinc_at_returns)
open Navier.Stokes3ProjectionBoxCapture (Endpoints Frequency Row boxBound encloses word)
open NavierStokes3ViscousSeedCapture (normal_seed_matches viscosityBox)
open Navier.Stokes3Analytic
open Navier.Stokes3Analytic.Observation.HeatRowPhase

namespace NavierStokes3RowComposeCapture

set_option autoImplicit false

local notation "FoldFrame" => NavierStokes3PressureFoldCapture.cartesian.stokes3.certificate.observation.row.kernel.Frame
local notation "foldRow" => NavierStokes3PressureFoldCapture.cartesian.stokes3.certificate.observation.row.kernel.pressure_fold
local notation "foldFrequency" => NavierStokes3PressureFoldCapture.cartesian.stokes3.certificate.observation.row.kernel.frequency
local notation "checkedFrequency" => NavierStokes3CheckedProjectionCapture.cartesian.stokes3.certificate.observation.row.kernel.frequency
local notation "sincAt" => NavierStokes3PressureFoldCapture.cartesian.stokes3.certificate.observation.row.kernel.sinc_at
local notation "makeSeed" => NavierStokes3ViscousSeedCapture.cartesian.stokes3.certificate.observation.row.kernel.viscous_seed
local notation "guardedProjection" => NavierStokes3CheckedProjectionCapture.cartesian.stokes3.certificate.observation.row.kernel.project_checked_row
local notation "accepted" => core.result.Result.Ok
local notation "refused" => core.result.Result.Err NavierStokes3CheckedProjectionCapture.cartesian.stokes3.certificate.CertificateRefusal.Capacity

private theorem frequency_same (frame : FoldFrame) (l : Indices) :
    foldFrequency frame l = checkedFrequency (checkedFrame frame) l := rfl

/-- Convert the normalized successful raw result to the physical patch norm
under the same common-period identity used by the analytic row factor. -/
theorem physical_row_le_of_normalized (frame : FoldFrame) (l : Indices)
    (L : Lengths) (P : Trace.Patch) (v : Coeff) (nu D : ℝ) (S : Finset Mode)
    (period : 0 < D) (periodScale : ∀ i : Fin 3, (scaleOf frame i : ℝ) * L.L i = D)
    (support : ∀ m ∉ S, v m = 0)
    (nonzero : ∃ i : Fin 3, scaleOf frame i * modeOf l i ≠ 0)
    (raw : I128)
    (bound : let X := normalizedRow nu D (scaleOf frame) L P v S P.axis (modeOf l)
      (2 : ℝ)^48 * ‖X - pressureSymbol (wave (scaleOf frame) (modeOf l)) X‖ ≤ raw.val) :
    ‖Navier.Stokes3Analytic.Bilinear.leray L (modeOf l)
      (Navier.Stokes3Analytic.Observation.row nu L P v P.axis (modeOf l))‖ ≤
      P.area * ((raw.val : ℝ) / (2 : ℝ)^48) := by
  have modeNonzero : modeOf l ≠ 0 := by
    obtain ⟨i, hi⟩ := nonzero
    intro zero
    apply hi
    rw [zero]
    simp
  rw [projected_norm_eq period periodScale nu P v S support P.axis modeNonzero]
  apply mul_le_mul_of_nonneg_left _ P.area_nonneg
  apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ)^48)).mpr
  rw [mul_comm]
  exact bound

open Classical in
/-- The emitted frequency and sinc lookup supply the emitted viscous seed.
The exact successful seed supplies the existing normal fold and projection
theorem. The supplied sinc and viscosity enclosures are for the selected
words, and the result retains the Rust `Capacity` branch and its exact
threshold. -/
theorem normal_seed_to_checked_projection
    (frame : FoldFrame) (products : Slice Endpoints)
    (l : Indices) (b c : Usize) (L : Lengths) (P : Trace.Patch) (v : Coeff)
    (nu D : ℝ) (S : Finset Mode) (carrier : Carrier frame S)
    (period : 0 < D) (periodScale : ∀ i : Fin 3, (scaleOf frame i : ℝ) * L.L i = D)
    (support : ∀ m ∉ S, v m = 0)
    (admitted : Admitted frame products l b c L P v)
    (axis : frame.axis.val = P.axis.val)
    (component : frame.component.val = P.axis.val)
    (first : b.val = (Trace.tangent P.axis 0).val)
    (second : c.val = (Trace.tangent P.axis 1).val)
    (frequencyCap : ∀ i : Fin 3, |scaleOf frame i * modeOf l i| ≤ (2 : ℤ)^20)
    (nonzero : ∃ i : Fin 3, scaleOf frame i * modeOf l i ≠ 0)
    (bIn : |modeOf l (Trace.tangent P.axis 0)| ≤ (word frame.extent (0 : Fin 2)).val)
    (cIn : |modeOf l (Trace.tangent P.axis 1)| ≤ (word frame.extent (1 : Fin 2)).val)
    (tableWord : ∀ j : Fin products.val.length,
      (j.val : ℤ) = lookupIndex frame (modeOf l (Trace.tangent P.axis 0)) (modeOf l (Trace.tangent P.axis 1)) →
        boxBound (products.val.get j) ((2 : ℤ)^48) ∧
        encloses (products.val.get j) ((2 : ℝ)^48 * symbol L P (modeOf l)))
    (viscCap : ∀ j : Fin 2, |(word frame.viscous j).val| ≤ (2 : ℤ)^56)
    (viscExact : encloses (viscosityBox frame.viscous) ((2 : ℝ)^48 * (nu * (2 * Real.pi / D)))) :
    let X := normalizedRow nu D (scaleOf frame) L P v S P.axis (modeOf l)
    ∃ g : Frequency, ∃ window : Endpoints, ∃ seed x : Row,
      foldFrequency frame l = ok g ∧
      sincAt frame products (word l (⟨b.val, admitted.tangentB⟩ : Fin 3))
        (word l (⟨c.val, admitted.tangentC⟩ : Fin 3)) = ok window ∧
      makeSeed frame.axis frame.component g frame.viscous window = ok seed ∧
      foldRow seed frame products l b c = ok x ∧
      (if rowBound x ((2 : ℤ)^59) then
        ∃ raw, guardedProjection x (checkedFrame frame) l = ok (accepted raw) ∧
          0 ≤ raw.val ∧ (2 : ℝ)^48 * ‖X - pressureSymbol (wave (scaleOf frame) (modeOf l)) X‖ ≤ raw.val ∧
          ‖Navier.Stokes3Analytic.Bilinear.leray L (modeOf l)
            (Navier.Stokes3Analytic.Observation.row nu L P v P.axis (modeOf l))‖ ≤
            P.area * ((raw.val : ℝ) / (2 : ℝ)^48)
      else guardedProjection x (checkedFrame frame) l = ok refused) := by
  classical
  intro X
  obtain ⟨g, henceFreq, gMeaning⟩ := NavierStokes3CheckedProjectionCapture.frequency_returns
    (checkedFrame frame) l frequencyCap
  have callFreq : foldFrequency frame l = ok g := (frequency_same frame l).trans henceFreq
  have gCap (j : Fin 3) : |(word g j).val| ≤ (2 : ℤ)^20 := by
    rw [gMeaning j]
    exact frequencyCap j
  obtain ⟨j, sincCall, jMeaning⟩ := sinc_at_returns frame products
    (word l (Trace.tangent P.axis 0)) (word l (Trace.tangent P.axis 1))
    admitted.extents bIn cIn admitted.tableShape
  have jRow : (j.val : ℤ) = lookupIndex frame
    (modeOf l (Trace.tangent P.axis 0)) (modeOf l (Trace.tangent P.axis 1)) := jMeaning
  obtain ⟨sincCap, sincExact⟩ := tableWord j jRow
  obtain ⟨seed, seedCall, seedCap, seedExact⟩ := normal_seed_matches frame l g (products.val.get j)
    L P nu D axis component gCap gMeaning viscCap sincCap viscExact sincExact
  obtain ⟨x, foldCall, bound⟩ := normal_fold_then_checked_projection frame products l b c L P v admitted
    S carrier seed nu D seedCap seedExact frequencyCap nonzero
  have hb : (⟨b.val, admitted.tangentB⟩ : Fin 3) = Trace.tangent P.axis 0 := Fin.ext first
  have hc : (⟨c.val, admitted.tangentC⟩ : Fin 3) = Trace.tangent P.axis 1 := Fin.ext second
  refine ⟨g, products.val.get j, seed, x, callFreq, by rwa [hb, hc], seedCall, foldCall, ?_⟩
  by_cases capacity : rowBound x ((2 : ℤ)^59)
  · rw [if_pos capacity] at bound ⊢
    obtain ⟨raw, call, nonnegative, normalized⟩ := bound
    exact ⟨raw, call, nonnegative, normalized,
      physical_row_le_of_normalized frame l L P v nu D S period periodScale support nonzero raw normalized⟩
  · rwa [if_neg capacity] at bound ⊢

end NavierStokes3RowComposeCapture

/-- info: 'NavierStokes3RowComposeCapture.normal_seed_to_checked_projection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3RowComposeCapture.normal_seed_to_checked_projection
