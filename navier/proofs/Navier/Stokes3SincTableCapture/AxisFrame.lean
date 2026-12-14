import Navier.Stokes3PiPilot.AxisProof
import Navier.Stokes3PiPilot.Bracket
import Navier.Stokes3SincTableCapture.Join

/-! Bind the two exact successful initializer calls to the frame consumed
by the native product/seed/pressure/projection chain. -/

open Aeneas Aeneas.Std Result
open NavierStokes3SincTableCapture.cartesian.stokes3.certificate.observation.row
open NavierStokes3PressureFoldCapture (Admitted Indices lookupIndex modeOf rowBound scaleOf)
open NavierStokes3RowComposeCapture (Carrier checkedFrame)
open NavierStokes3ViscousSeedCapture (viscosityBox)
open Navier.Stokes3Analytic
open Navier.Stokes3Analytic.Observation.HeatRowPhase
open NavierStokes3PiPilot.cartesian.stokes3.certificate.observation.row (pi_fixed sinc_table)
open NavierStokes3PiPilot.cartesian.stokes3.stress.patch (TurnSpan3)
open Navier.Stokes3PiPilot (piWords pi_fixed_exact sinc_table_successful_words)
open Navier.Stokes3ProjectionBoxCapture (Endpoints Frequency Row boxBound encloses word)

namespace NavierStokes3SincTableCapture

set_option autoImplicit false

local notation "FoldFrame" => NavierStokes3PressureFoldCapture.cartesian.stokes3.certificate.observation.row.kernel.Frame

/-- The caller uses the literal pi producer and stores each successful axis
output verbatim. This discharges `AxisOrigins` and the table shape for those
same returned vectors in `normal_from_sinc_products`. The frame-cap and
axis-span binding come from the frame admission caller. -/
theorem axis_origins_of_table_returns (frame : FoldFrame) (spans : Fin 2 → TurnSpan3)
    (extentRange : ∀ s : Fin 2, 0 ≤ extent frame s ∧ 2 * extent frame s + 1 ≤ 2^20)
    (calls : ∀ s : Fin 2, (do
      let pi ← pi_fixed
      match pi with
      | .Ok value => sinc_table (spans s) (word frame.extent s) value
      | .Err refusal => ok (.Err refusal)) = ok (.Ok (table frame s))) :
    AxisOrigins frame spans ∧
      ∀ s, ((table frame s).val.length : ℤ) = 2 * extent frame s + 1 := by
  have each := fun s => sinc_table_successful_words (spans s) (word frame.extent s) piWords
    (table frame s) (extentRange s).1 (extentRange s).2 (by simpa only [pi_fixed_exact,bind_tc_ok] using calls s)
  exact ⟨fun s => (each s).2, fun s => (each s).1⟩

/-- info: 'NavierStokes3SincTableCapture.axis_origins_of_table_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms axis_origins_of_table_returns

private theorem axis_range_of_shape (frame : FoldFrame) (nonnegative : ∀ s : Fin 2, 0 ≤ extent frame s)
    (products : (2 * extent frame 0 + 1) * (2 * extent frame 1 + 1) ≤ (2 : ℤ)^20) :
    ∀ s : Fin 2, 0 ≤ extent frame s ∧ 2 * extent frame s + 1 ≤ 2^20 := by
  have width (s : Fin 2) : 1 ≤ 2 * extent frame s + 1 := by
    have h := nonnegative s
    omega
  intro s
  refine ⟨nonnegative s, ?_⟩
  fin_cases s
  · calc
      2 * extent frame 0 + 1 = (2 * extent frame 0 + 1) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (width 1) (zero_le_one.trans (width 0))
      _ ≤ _ := products
  · calc
      2 * extent frame 1 + 1 = 1 * (2 * extent frame 1 + 1) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (width 0) (zero_le_one.trans (width 1))
      _ ≤ _ := products

local notation "foldRow" => NavierStokes3PressureFoldCapture.cartesian.stokes3.certificate.observation.row.kernel.pressure_fold
local notation "foldFrequency" => NavierStokes3PressureFoldCapture.cartesian.stokes3.certificate.observation.row.kernel.frequency
local notation "sincAt" => NavierStokes3PressureFoldCapture.cartesian.stokes3.certificate.observation.row.kernel.sinc_at
local notation "makeSeed" => NavierStokes3ViscousSeedCapture.cartesian.stokes3.certificate.observation.row.kernel.viscous_seed
local notation "guardedProjection" => NavierStokes3CheckedProjectionCapture.cartesian.stokes3.certificate.observation.row.kernel.project_checked_row
local notation "accepted" => core.result.Result.Ok
local notation "refused" => core.result.Result.Err NavierStokes3CheckedProjectionCapture.cartesian.stokes3.certificate.CertificateRefusal.Capacity

open Classical in
/-- Two successful calls to the emitted axis initializer, with the single
actual pi output, supply the two words tables consumed by the original row.
The caller's extent cap suffices for both axis loops and the product table.
The other frame admission and physical premises are those of the row theorem. -/
theorem normal_from_sinc_table_returns
    (frame : FoldFrame) (l : Indices) (b c : Usize) (spans : Fin 2 → TurnSpan3)
    (pi : Array I128 2#usize) (piCall : pi_fixed = ok (.Ok pi))
    (calls : ∀ s : Fin 2, sinc_table (spans s) (word frame.extent s) pi = ok (.Ok (table frame s)))
    (positive : ∀ s, 0 < (spans s).numerator.val ∧ 0 < (spans s).denominator.val)
    (extentsNonnegative : ∀ s : Fin 2, 0 ≤ extent frame s)
    (shapeCapacity : (2 * extent frame 0 + 1) * (2 * extent frame 1 + 1) ≤ (2 : ℤ)^20)
    (fit : ∀ s, AxisCap (table frame s))
    (L : Lengths) (a : Fin 3) (outward : Bool) (plane : ℝ) (start : Fin 2 → ℝ)
    (nonneg : ∀ j, 0 ≤ spanValue (spans j))
    (v : Coeff) (nu D : ℝ) (S : Finset Mode) (carrier : Carrier frame S)
    (period : 0 < D) (periodScale : ∀ i : Fin 3, (scaleOf frame i : ℝ) * L.L i = D)
    (support : ∀ m ∉ S, v m = 0)
    (shiftedIn : ∀ s : Fin frame.support.val.length,
      let p := modeOf l + modeOf (frame.support.val.get s)
      |p (Trace.tangent a 0)| ≤ extent frame 0 ∧ |p (Trace.tangent a 1)| ≤ extent frame 1)
    (admit : let P := Trace.Patch.ofTurns L a outward plane start (fun j => spanValue (spans j)) nonneg
      ∀ products : Slice Endpoints,
        (products.val.length : ℤ) = (2 * extent frame 0 + 1) * (2 * extent frame 1 + 1) →
        products.val.length ≤ 2^20 →
        (∀ (s : Fin frame.support.val.length) (ib ic : Fin 3) (id : Fin products.val.length),
          ib.val = b.val → ic.val = c.val →
          let p := modeOf l + modeOf (frame.support.val.get s)
          (id.val : ℤ) = lookupIndex frame (p ib) (p ic) →
          boxBound (products.val.get id) q48 ∧ encloses (products.val.get id) ((2 : ℝ)^48 * symbol L P p)) →
        Admitted frame products l b c L P v)
    (axis : frame.axis.val = a.val) (component : frame.component.val = a.val)
    (first : b.val = (Trace.tangent a 0).val) (second : c.val = (Trace.tangent a 1).val)
    (frequencyCap : ∀ i : Fin 3, |scaleOf frame i * modeOf l i| ≤ (2 : ℤ)^20)
    (nonzero : ∃ i : Fin 3, scaleOf frame i * modeOf l i ≠ 0)
    (bIn : |modeOf l (Trace.tangent a 0)| ≤ extent frame 0)
    (cIn : |modeOf l (Trace.tangent a 1)| ≤ extent frame 1)
    (viscCap : ∀ j : Fin 2, |(word frame.viscous j).val| ≤ (2 : ℤ)^56)
    (viscExact : encloses (viscosityBox frame.viscous) ((2 : ℝ)^48 * (nu * (2 * Real.pi / D)))) :
    let P := Trace.Patch.ofTurns L a outward plane start (fun j => spanValue (spans j)) nonneg
    let X := normalizedRow nu D (scaleOf frame) L P v S a (modeOf l)
    ∃ matrix : ProductTable, kernel.sinc_products (productFrame frame) = ok matrix ∧
      let products := alloc.vec.Vec.deref matrix
      ∃ g : Frequency, ∃ window : Endpoints, ∃ seed x : Row,
        foldFrequency frame l = ok g ∧
        sincAt frame products (word l (Trace.tangent a 0)) (word l (Trace.tangent a 1)) = ok window ∧
        makeSeed frame.axis frame.component g frame.viscous window = ok seed ∧
        foldRow seed frame products l b c = ok x ∧
        (if rowBound x ((2 : ℤ)^59) then
          ∃ raw, guardedProjection x (checkedFrame frame) l = ok (accepted raw) ∧
            0 ≤ raw.val ∧ (2 : ℝ)^48 * ‖X - pressureSymbol (wave (scaleOf frame) (modeOf l)) X‖ ≤ raw.val ∧
            ‖Navier.Stokes3Analytic.Bilinear.leray L (modeOf l)
              (Navier.Stokes3Analytic.Observation.row nu L P v a (modeOf l))‖ ≤
              P.area * ((raw.val : ℝ) / (2 : ℝ)^48)
        else guardedProjection x (checkedFrame frame) l = ok refused) := by
  obtain ⟨origin, size⟩ := axis_origins_of_table_returns frame spans
    (axis_range_of_shape frame extentsNonnegative shapeCapacity) (fun s => by
      simpa only [piCall,bind_tc_ok] using calls s)
  have budget : (table frame 0).val.length * (table frame 1).val.length ≤ (2 : ℕ)^20 := by
    have words : ((table frame 0).val.length : ℤ) * ((table frame 1).val.length : ℤ) ≤ (2 : ℤ)^20 := by
      rwa [size 0, size 1]
    exact_mod_cast words
  exact normal_from_sinc_products frame l b c spans positive origin size fit budget L a outward plane start nonneg
    v nu D S carrier period periodScale support shiftedIn admit axis component first second frequencyCap nonzero
    bIn cIn viscCap viscExact

/-- info: 'NavierStokes3SincTableCapture.normal_from_sinc_table_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normal_from_sinc_table_returns

end NavierStokes3SincTableCapture
