import Navier.Spatial.Quadrature
import Navier.Verification.ReferenceObservation

/-! Reconstruction keeps the field indices of the actual lowered caller. -/

namespace Navier.Verification.SpatialObservation

open NavierSource NavierSource.hybrid
open Navier.SourceProofs Navier.Endpoint ReferenceHistory
open MeasureTheory
open scoped NNReal NNRat

variable [PublicTypes]

noncomputable section

/-- The physical circumference is supplied independently of stored rates. -/
def grid (domain : Spatial.Domain) (ring : Ring) : Spatial.Grid domain :=
  ⟨ring.cells, ring.minimum⟩

def inventoryCoefficients (domain : Spatial.Domain) (ring : Ring) :
    CoefficientApproximation (Probe.inventory ring.cells) ((grid domain ring).average (fun _ => 1)) where
  error := 0
  within i := by simp [Probe.inventory, Spatial.Grid.average_const]

/-- Retain rational sampling error separately from the analytic quadrature bound. -/
def sampledCoefficients (domain : Spatial.Domain) (ring : Ring) (probe : Probe ring.cells)
    (observable : Spatial.Position domain → ℝ) (constant : ℝ≥0)
    (lipschitz : LipschitzWith constant observable)
    (samples : CoefficientApproximation probe
      (fun i => observable ((grid domain ring).center i : Spatial.Position domain)))
    (radius : ℚ≥0)
    (covers : (samples.error : ℝ) + (constant : ℝ) * (grid domain ring).spacing / 4 ≤ radius) :
    CoefficientApproximation probe ((grid domain ring).average observable) where
  error := radius
  within i := by
    calc
      _ ≤ |(probe.weight i : ℝ) - observable ((grid domain ring).center i : Spatial.Position domain)| +
          |observable ((grid domain ring).center i : Spatial.Position domain) -
            (grid domain ring).average observable i| := abs_sub_le _ _ _
      _ ≤ (samples.error : ℝ) + (constant : ℝ) * (grid domain ring).spacing / 4 := by
        apply add_le_add (samples.within i)
        rw [abs_sub_comm]
        exact (grid domain ring).average_center_error observable constant lipschitz i
      _ ≤ radius := covers

def enclose {ring : Ring} {initial owner : Caller.Owner} {source : FieldAt ring initial}
    (domain : Spatial.Domain) (post : Post source owner) (probe : Probe ring.cells)
    (reading : Reading probe post.target.val) (observable : Spatial.Position domain → ℝ)
    (integrable : Integrable observable)
    (coefficients : CoefficientApproximation probe ((grid domain ring).average observable))
    (reference : Endpoint.State ring) (nonnegative : ∀ i, 0 ≤ reference i) (initialRadius : ℝ≥0)
    (within : distance source.val.real reference ≤ initialRadius) (radius : ℚ≥0)
    (covers : (reading.error : ℝ) + (probe.bound : ℝ) * (initialRadius + post.trace.radius) +
      (coefficients.error : ℝ) * ∑ i, reference i ≤ radius) :
    ObservationEnclosure (∫ point, observable point *
      (grid domain ring).reconstruct (ring.endpoint post.trace.elapsed reference) point) := by
  rw [(grid domain ring).reconstruct_readout _ observable integrable]
  exact ReferenceObservation.encloseCoefficients post probe reading _ coefficients reference
    nonnegative initialRadius within radius covers

variable [PublicOperations]

def ofRun {ring : Ring} {plan : continuation.DelayPlan} {initial : Caller.Owner}
    {policy : Policy.AdmittedPolicy} {returned : Caller.Returned} (domain : Spatial.Domain)
    (run : Caller.Run plan initial policy.val returned) (evidence : Evidence (ring := ring) run)
    (source : FieldAt ring initial) (probe : Probe ring.cells)
    (reading : Reading probe (Evidence.post run evidence source).target.val)
    (observable : Spatial.Position domain → ℝ) (integrable : Integrable observable)
    (coefficients : CoefficientApproximation probe ((grid domain ring).average observable))
    (reference : Endpoint.State ring) (nonnegative : ∀ i, 0 ≤ reference i) (initialRadius : ℝ≥0)
    (within : distance source.val.real reference ≤ initialRadius) (radius : ℚ≥0)
    (covers : (reading.error : ℝ) + (probe.bound : ℝ) *
      (initialRadius + Evidence.radius run evidence) + (coefficients.error : ℝ) * ∑ i, reference i ≤ radius) :
    ObservationEnclosure (∫ point, observable point *
      (grid domain ring).reconstruct (ring.endpoint (Evidence.duration run evidence) reference) point) := by
  rw [(grid domain ring).reconstruct_readout _ observable integrable]
  exact ReferenceObservation.ofRunCoefficients run evidence source probe reading _ coefficients
    reference nonnegative initialRadius within radius covers

end
end Navier.Verification.SpatialObservation

/-- info: 'Navier.Verification.SpatialObservation.grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.SpatialObservation.grid

/-- info: 'Navier.Verification.SpatialObservation.inventoryCoefficients' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.SpatialObservation.inventoryCoefficients

/-- info: 'Navier.Verification.SpatialObservation.enclose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.SpatialObservation.enclose

/-- info: 'Navier.Verification.SpatialObservation.ofRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.SpatialObservation.ofRun

/-- info: 'Navier.Verification.SpatialObservation.sampledCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.SpatialObservation.sampledCoefficients
