import Navier.Stokes3SincTableCapture.Link
import Navier.Stokes3RowComposeCapture.NormalSeedChain

/-! The actual product return feeds the emitted lookup, normal seed, pressure
fold, and capacity-guarded projection. -/

open Aeneas Aeneas.Std Result
open NavierStokes3SincTableCapture.cartesian.stokes3.certificate.observation.row
open Navier.Stokes3ProjectionBoxCapture (Endpoints Row Frequency word encloses)
open NavierStokes3PressureFoldCapture (Admitted Indices modeOf rowBound scaleOf)
open NavierStokes3RowComposeCapture (Carrier checkedFrame normal_seed_to_checked_projection)
open NavierStokes3ViscousSeedCapture (viscosityBox)
open Navier.Stokes3Analytic
open Navier.Stokes3Analytic.Observation.HeatRowPhase

namespace NavierStokes3SincTableCapture

set_option autoImplicit false
set_option maxHeartbeats 450000

local notation "FoldFrame" => NavierStokes3PressureFoldCapture.cartesian.stokes3.certificate.observation.row.kernel.Frame
local notation "foldRow" => NavierStokes3PressureFoldCapture.cartesian.stokes3.certificate.observation.row.kernel.pressure_fold
local notation "foldFrequency" => NavierStokes3PressureFoldCapture.cartesian.stokes3.certificate.observation.row.kernel.frequency
local notation "sincAt" => NavierStokes3PressureFoldCapture.cartesian.stokes3.certificate.observation.row.kernel.sinc_at
local notation "makeSeed" => NavierStokes3ViscousSeedCapture.cartesian.stokes3.certificate.observation.row.kernel.viscous_seed
local notation "guardedProjection" => NavierStokes3CheckedProjectionCapture.cartesian.stokes3.certificate.observation.row.kernel.project_checked_row
local notation "accepted" => core.result.Result.Ok
local notation "refused" => core.result.Result.Err NavierStokes3CheckedProjectionCapture.cartesian.stokes3.certificate.CertificateRefusal.Capacity
local notation "Span" => NavierStokes3PiPilot.cartesian.stokes3.stress.patch.TurnSpan3

open Classical in
/-- The same product slice, with the two exact initialized axes as inputs,
feeds both the viscous seed's window and each signed pressure-support window.
The remaining frame premises retain their counterparts in `NormalSeedChain`. -/
theorem normal_from_sinc_products
    (frame : FoldFrame) (l : Indices) (b c : Usize)
    (spans : Fin 2 → Span)
    (positive : ∀ s, 0 < (spans s).numerator.val ∧ 0 < (spans s).denominator.val)
    (origin : AxisOrigins frame spans)
    (size : ∀ s, ((table frame s).val.length : ℤ) = 2 * extent frame s + 1)
    (fit : ∀ s, AxisCap (table frame s))
    (budget : (table frame 0).val.length * (table frame 1).val.length ≤ 2^20)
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
          (id.val : ℤ) = NavierStokes3PressureFoldCapture.lookupIndex frame (p ib) (p ic) →
          Navier.Stokes3ProjectionBoxCapture.boxBound (products.val.get id) q48 ∧
            encloses (products.val.get id) ((2 : ℝ)^48 * symbol L P p)) →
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
  intro P X
  obtain ⟨matrix,call,shape,cap,windows⟩ := sinc_products_supply_normal_windows frame spans positive
    origin size fit budget L a outward plane start nonneg
  let products := alloc.vec.Vec.deref matrix
  refine ⟨matrix,call,?_⟩
  have supplied : ∀ (s : Fin frame.support.val.length) (ib ic : Fin 3) (id : Fin products.val.length),
      ib.val = b.val → ic.val = c.val →
      let p := modeOf l + modeOf (frame.support.val.get s)
      (id.val : ℤ) = NavierStokes3PressureFoldCapture.lookupIndex frame (p ib) (p ic) →
      Navier.Stokes3ProjectionBoxCapture.boxBound (products.val.get id) q48 ∧
        encloses (products.val.get id) ((2 : ℝ)^48 * symbol L P p) := by
    intro s ib ic id ibVal icVal p h
    have hb : ib = Trace.tangent a 0 := Fin.ext (ibVal.trans first)
    have hc : ic = Trace.tangent a 1 := Fin.ext (icVal.trans second)
    rw [hb,hc] at h
    exact windows p id (shiftedIn s).1 (shiftedIn s).2 h
  have admitted := admit products shape cap supplied
  have base := normal_seed_to_checked_projection frame products l b c L P v nu D S carrier period periodScale support
    admitted axis component first second frequencyCap nonzero bIn cIn
    (fun j h => windows (modeOf l) j bIn cIn h) viscCap viscExact
  have hb : (⟨b.val,admitted.tangentB⟩ : Fin 3) = Trace.tangent a 0 := Fin.ext first
  have hc : (⟨c.val,admitted.tangentC⟩ : Fin 3) = Trace.tangent a 1 := Fin.ext second
  simpa only [hb,hc,products,X,P,Trace.Patch.ofTurns] using base

/-- info: 'NavierStokes3SincTableCapture.normal_from_sinc_products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normal_from_sinc_products

end NavierStokes3SincTableCapture
