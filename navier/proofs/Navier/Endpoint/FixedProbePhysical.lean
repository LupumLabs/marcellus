import Navier.Endpoint.FixedProbe
import Navier.Spatial.SeamTent
import Navier.Spatial.Release

/-! The retained finite tent is the physical centered-box observation.
This composes successful scalar evaluation with a same-field history premise.
Native owner correspondence and positive-age PDE comparison remain separate. -/

namespace Navier.Endpoint.FixedProbe

open Aeneas Aeneas.Std Result NavierArithmeticSource MeasureTheory
open Navier.SourceProofs
open Navier.SourceProofs.Arithmetic.ProbeMeaning
open scoped NNReal

noncomputable section

abbrev physicalGrid (domain : Spatial.Domain) (ring : Ring) : Spatial.Grid domain where
  cells := ring.cells
  atLeastThree := ring.minimum

/-- The finite coefficient ratios denote the analytic probe's cell integrals. -/
theorem finite_readout_eq_integral {domain : Spatial.Domain} {ring : Ring}
    (amounts : State ring) :
    (seamTent ring).observe amounts =
      ∫ point, Spatial.seamTent domain point * (physicalGrid domain ring).reconstruct amounts point := by
  rw [(physicalGrid domain ring).reconstruct_readout amounts (Spatial.seamTent domain)
    (Spatial.seamTent_integrable domain)]
  unfold Probe.observe
  apply Finset.sum_congr rfl
  intro cell _
  congr 1
  rw [Spatial.Grid.seamTent_average]
  simp only [seamTent, physicalGrid]
  push_cast
  rfl

/-- A successful source readout encloses the same reference field's physical readout. -/
theorem successful_physical_enclosure {domain : Spatial.Domain} {ring : Ring}
    (field : Field ring) (reading : reference.observation.probe.Evaluation)
    (history : reference.Register 132#usize) (referenceField : State ring)
    (actual : reference.observation.probe.evaluate (Adapter.words field.input) = ok (.Ok reading))
    (within : distance field.real referenceField ≤ historyRadius history) :
    |(scalarReading reading : ℝ) -
      (∫ point, Spatial.seamTent domain point *
        (physicalGrid domain ring).reconstruct referenceField point)| ≤
      (arithmeticRadius reading : ℝ) + historyRadius history := by
  rw [← finite_readout_eq_integral]
  exact seam_tent_retained_history_enclosure field reading history referenceField actual within

def releasedField {domain : Spatial.Domain} {ring : Ring}
    (origin : State ring) {point : Spatial.Position domain}
    (release : Spatial.Barycentric (physicalGrid domain ring) point) (stock : ℝ≥0) : State ring :=
  fun cell => origin cell + (release.amounts stock cell : ℝ)

/-- The reconstructed release and the atom use the same physical position. -/
theorem releasedField_readout {domain : Spatial.Domain} {ring : Ring}
    (origin : State ring) {point : Spatial.Position domain}
    (release : Spatial.Barycentric (physicalGrid domain ring) point) (stock : ℝ≥0) :
    (∫ p, Spatial.seamTent domain p *
      (physicalGrid domain ring).reconstruct (releasedField origin release stock) p) =
      (∫ p, Spatial.seamTent domain p * (physicalGrid domain ring).reconstruct origin p) +
        (stock : ℝ) * release.observe (Spatial.seamTent domain) := by
  have integrable := Spatial.seamTent_integrable domain
  rw [(physicalGrid domain ring).reconstruct_readout _ _ integrable]
  simp only [releasedField, mul_add, Finset.sum_add_distrib]
  rw [← (physicalGrid domain ring).reconstruct_readout origin _ integrable,
    ← (physicalGrid domain ring).reconstruct_readout (fun i => (release.amounts stock i : ℝ)) _ integrable,
    release.reconstruct_readout stock _ integrable]

/-- Zero-age geometry needs no smoothing or reciprocal release age. -/
theorem releasedField_same_cut_error {domain : Spatial.Domain} {ring : Ring}
    (origin : State ring) {point : Spatial.Position domain}
    (release : Spatial.Barycentric (physicalGrid domain ring) point) (stock : ℝ≥0) :
    |(∫ p, Spatial.seamTent domain p *
      (physicalGrid domain ring).reconstruct (releasedField origin release stock) p) -
      ((∫ p, Spatial.seamTent domain p * (physicalGrid domain ring).reconstruct origin p) +
        (stock : ℝ) * Spatial.seamTent domain point)| ≤
      (stock : ℝ) * (4 / domain.length) * (physicalGrid domain ring).spacing / 2 := by
  rw [releasedField_readout]
  have geometry := release.observe_error (Spatial.seamTent domain) _ (Spatial.seamTent_lipschitz domain)
  change |release.observe (Spatial.seamTent domain) - Spatial.seamTent domain point| ≤
    (4 / domain.length) * (physicalGrid domain ring).spacing / 2 at geometry
  have scaled : (stock : ℝ) *
      |release.observe (Spatial.seamTent domain) - Spatial.seamTent domain point| ≤
      (stock : ℝ) * ((4 / domain.length) * (physicalGrid domain ring).spacing / 2) :=
    mul_le_mul_of_nonneg_left geometry stock.property
  have stock_abs : |(stock : ℝ)| = (stock : ℝ) := abs_of_nonneg stock.property
  rw [show ∀ a b c s : ℝ, a + s * b - (a + s * c) = s * (b - c) by intros; ring,
    abs_mul]
  rw [stock_abs]
  simpa only [mul_div_assoc, mul_assoc] using scaled

/-- Physical length cancels only after the probe and grid use the same domain. -/
theorem same_cut_geometry_units (domain : Spatial.Domain) (ring : Ring) (stock : ℝ≥0) :
    (stock : ℝ) * (4 / domain.length) * (physicalGrid domain ring).spacing / 2 =
      2 * (stock : ℝ) / ring.cells := by
  have cells : (ring.cells : ℝ) ≠ 0 := by
    have minimum := ring.minimum
    exact_mod_cast (by omega : ring.cells ≠ 0)
  simp only [Spatial.Grid.spacing]
  field_simp [domain.positive.ne', cells]
  ring

/-- The origin is the pre-release reference field at this cut, including prior evolution. -/
theorem successful_zero_age_release_enclosure {domain : Spatial.Domain} {ring : Ring}
    (field : Field ring) (origin : State ring) {point : Spatial.Position domain}
    (release : Spatial.Barycentric (physicalGrid domain ring) point) (stock : ℝ≥0)
    (reading : reference.observation.probe.Evaluation) (history : reference.Register 132#usize)
    (actual : reference.observation.probe.evaluate (Adapter.words field.input) = ok (.Ok reading))
    (within : distance field.real (releasedField origin release stock) ≤ historyRadius history) :
    |(scalarReading reading : ℝ) -
      ((∫ p, Spatial.seamTent domain p * (physicalGrid domain ring).reconstruct origin p) +
        (stock : ℝ) * Spatial.seamTent domain point)| ≤
      (arithmeticRadius reading : ℝ) + historyRadius history +
        (stock : ℝ) * (4 / domain.length) * (physicalGrid domain ring).spacing / 2 := by
  have scalar := successful_physical_enclosure (domain := domain) field reading history
    (releasedField origin release stock) actual within
  have geometry := releasedField_same_cut_error origin release stock
  exact (abs_sub_le _ _ _).trans (add_le_add scalar geometry)

end
end Navier.Endpoint.FixedProbe

/-- info: 'Navier.Endpoint.FixedProbe.finite_readout_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FixedProbe.finite_readout_eq_integral
/-- info: 'Navier.Endpoint.FixedProbe.successful_physical_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FixedProbe.successful_physical_enclosure
/-- info: 'Navier.Endpoint.FixedProbe.releasedField_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FixedProbe.releasedField_readout
/-- info: 'Navier.Endpoint.FixedProbe.releasedField_same_cut_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FixedProbe.releasedField_same_cut_error
/-- info: 'Navier.Endpoint.FixedProbe.same_cut_geometry_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FixedProbe.same_cut_geometry_units
/-- info: 'Navier.Endpoint.FixedProbe.successful_zero_age_release_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FixedProbe.successful_zero_age_release_enclosure
