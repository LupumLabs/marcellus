import Navier.RK3Capture.ScalarDissipation
import Navier.RK3Capture.ScalarMass

/-! Use the ledger's finite scalar samples together with the actual velocity observations. -/

namespace Navier.RK3Capture.Transport

open Aeneas Aeneas.Std NavierRK3Capture rk3 Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open BinaryMomentum (values)
open Weighted Binary64

set_option autoImplicit false
noncomputable section

variable {A C : Type} [Fintype A] [Fintype C] {m : Mesh A C} {w : Walls m} {k : Sample}
  {p : Transport w k} {dt v : Sample} {x : Binary64.Field C} {d : A → Inflow.Plane} {r : Report.Words}
  (time : 0 ≤ dt.value) (vol : 0 ≤ v.value)

namespace Measured

include time vol

/-- Direct divergence rows use the transporter's inverse spacing and carrier words. -/
theorem direct {u : Stage → A → C → U64} (h : p.Measured dt v u x d r)
    (rows : ∀ s, BinaryDivergence.Evaluation m p.g (u s)) (live : ∀ s, (rows s).Finite) :
    let e := fun s => DivergenceEstimate.sampled (rows s) (live s)
    max 0 (p.predicted dt v u x e - p.lowerCost dt v u x e) ≤ p.dissipation dt v x ∧
      p.dissipation dt v x ≤ p.predicted dt v u x e + p.upperCost dt v u x e :=
  h.run.interval _ h.final time h.diffusivity vol

variable {y : Projection A C} (h : p.Measured dt v y.faces x d r)
  (motion : y.Run w dt) (last : y.Finite) (rows : y.Readings w)
include h

/-- Initial velocity, then the first two projections. The discarded
constant in each signed probe can differ between stages. -/
theorem signed (a b : Sample) (initial : rows.initial.Finite)
    (first : ∀ i, exponent (rows.first.report a i) < 2047)
    (second : ∀ i, exponent (rows.second.report b i) < 2047) :
    let e := rows.signed motion last a b initial first second
    max 0 (p.predicted dt v y.faces x e - p.lowerCost dt v y.faces x e) ≤ p.dissipation dt v x ∧
      p.dissipation dt v x ≤ p.predicted dt v y.faces x e + p.upperCost dt v y.faces x e :=
  h.run.interval _ h.final time h.diffusivity vol

/-- With only peaks, the divergence contributes to both allowances
and drops out of the center. The signed time defect remains. -/
theorem peaks {a b : Sample} (peak : rows.Peaks a b) :
    let e := rows.peaks motion last peak
    let forecast := v.value * (integrate dt.value (ScalarEnergy.supply w p.sides k.value
      p.heating x.step) + x.step.residual dt.value -
        (energy x.step.after - energy (x.step.sample .First)))
    max 0 (forecast - p.lowerCost dt v y.faces x e) ≤ p.dissipation dt v x ∧
      p.dissipation dt v x ≤ forecast + p.upperCost dt v y.faces x e := by
  have zero (s : Stage) :
      ScalarEnergy.observed x.step (values ∘ y.faces) (rows.peaks motion last peak) s = 0 := by
    cases s <;> simp [ScalarEnergy.observed, DivergenceEstimate.value, pairing,
      Projection.Readings.peaks, Projection.stages, DivergenceEstimate.maximum,
      Projection.Stencil.maximum]
  simpa only [predicted, ScalarEnergy.center, zero, sub_zero] using
    h.run.interval (u := y.faces) (rows.peaks motion last peak) h.final time h.diffusivity vol

end Measured

/-- info: 'Navier.RK3Capture.Transport.Measured.direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Measured.direct

/-- info: 'Navier.RK3Capture.Transport.Measured.signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Measured.signed

/-- info: 'Navier.RK3Capture.Transport.Measured.peaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Measured.peaks

end
end Navier.RK3Capture.Transport
