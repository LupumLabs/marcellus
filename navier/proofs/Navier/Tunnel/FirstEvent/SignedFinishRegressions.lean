import Navier.Tunnel.FirstEvent.SignedTransfer
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact controls for signed projection, contact chronology and gate boundaries. -/

noncomputable section

namespace Navier.Tunnel.FirstEvent.SignedFinish.Regressions

open Set MeasureTheory

private def descending : Integrated.Certificate where
  start := Point.xyz 1 5 0
  corridor := ⟨Point.xyz (-1) (-10) (-1), Point.xyz 10 10 1⟩
  velocity := Point.xyz 2 (-3) 0
  radius := Point.xyz 1 (3 / 2) 0
  finish := 4
  gateLower := -2
  gateUpper := 3
  earliest := 0
  latest := 2
  horizon := 2

private def cancellingPoint : Point := Point.xyz 4 (1 / 2) 0

/-- Nonzero errors in both coordinates can cancel at the plane, with the sign of the
negative slope fixing both the projected center and the direction of cancellation. -/
theorem negative_slope_and_signed_cancellation :
    descending.InTube 2 cancellingPoint ∧
    cancellingPoint .y - descending.nominal 2 .y = 3 / 2 ∧
    cancellingPoint .x - descending.nominal 2 .x = -1 ∧
    cancellingPoint .y - center descending (-3 / 2) = 0 := by
  have errors : cancellingPoint .y - descending.nominal 2 .y = 3 / 2 ∧
      cancellingPoint .x - descending.nominal 2 .x = -1 := by
    norm_num [descending, cancellingPoint, Integrated.Certificate.nominal, Point.xyz]
  refine ⟨?_, errors.1, errors.2, ?_⟩
  · intro i
    cases i <;> norm_num [descending, cancellingPoint, Integrated.Certificate.nominal, Point.xyz]
  · rw [error_at_plane (t := 2) (by norm_num [descending, Point.xyz])
      (by norm_num [descending, cancellingPoint, Point.xyz]), errors.1, errors.2]
    norm_num

private def edgeCourse : Integrated.Certificate := SignedTransfer.certificate 0.0038 0.00381

private def edgePoint : Point := Point.xyz 0.3705 0.004 0.0615

private theorem edge_projection : |edgePoint .y - center edgeCourse SignedTransfer.slope| ≤
    radius edgeCourse SignedTransfer.slope := by
  apply bound_at_plane (t := 0.1799) (SignedTransfer.slope_eq ..)
  · norm_num [edgeCourse, edgePoint, SignedTransfer.certificate, ReferenceTransfer.certificate, EmptyCorridor.certificate, Point.xyz]
  · intro i
    cases i <;> norm_num [Integrated.Certificate.nominal, edgeCourse, edgePoint, SignedTransfer.certificate,
      ReferenceTransfer.certificate, EmptyCorridor.certificate, ReferenceTransfer.plug, ReferenceTransfer.command, Point.withLateralCommand, Point.xyz]

/-- The same projected endpoint is an inclusive hit at equality and a strict miss
when the lower gate edge is one nanometre above it. -/
theorem gate_equality_and_one_word_separation :
    edgeCourse.toCourse.HasClass (edgePoint .y) .gateHit ∧
    ¬ Certifies { edgeCourse with gateLower := 0.004, gateUpper := 0.005 } SignedTransfer.slope .gateMiss ∧
    Certificate.HasClass
      (Integrated.Certificate.toCourse { edgeCourse with gateLower := 0.004000001, gateUpper := 0.005 })
      (edgePoint .y) .gateMiss := by
  refine ⟨classify (c := edgeCourse) (slope := SignedTransfer.slope) ?_ edge_projection, ?_, ?_⟩
  · norm_num [Certifies, center, radius, edgeCourse, SignedTransfer.certificate, ReferenceTransfer.certificate,
      EmptyCorridor.certificate, SignedTransfer.slope, Point.xyz]
  · norm_num [Certifies, center, radius, edgeCourse, SignedTransfer.certificate, ReferenceTransfer.certificate,
      EmptyCorridor.certificate, SignedTransfer.slope, Point.xyz]
  · apply classify (c := { edgeCourse with gateLower := 0.004000001, gateUpper := 0.005 })
      (slope := SignedTransfer.slope) _ edge_projection
    norm_num [Certifies, center, radius, edgeCourse, SignedTransfer.certificate, ReferenceTransfer.certificate,
      EmptyCorridor.certificate, SignedTransfer.slope, Point.xyz]

private def pastPlane : Point := Point.xyz 0.370500001 0.00400000005 0.0615

/-- Even one axial word past the plane can exceed the projected bound while remaining
in the same affine tube. -/
theorem one_word_off_plane_exceeds_projection :
    edgeCourse.InTube 0.1799000005 pastPlane ∧
    pastPlane .x = edgeCourse.finish + 0.000000001 ∧
    radius edgeCourse SignedTransfer.slope < |pastPlane .y - center edgeCourse SignedTransfer.slope| := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases i <;> norm_num [Integrated.Certificate.nominal, edgeCourse, pastPlane, SignedTransfer.certificate,
      ReferenceTransfer.certificate, EmptyCorridor.certificate, ReferenceTransfer.plug, ReferenceTransfer.command, Point.withLateralCommand, Point.xyz]
  · norm_num [edgeCourse, pastPlane, SignedTransfer.certificate, ReferenceTransfer.certificate, EmptyCorridor.certificate, Point.xyz]
  · norm_num [center, radius, edgeCourse, pastPlane, SignedTransfer.certificate, ReferenceTransfer.certificate,
      EmptyCorridor.certificate, SignedTransfer.slope, Point.xyz]

private def grazingCourse : Integrated.Certificate where
  start := Point.xyz 0 0 0
  corridor := ⟨Point.xyz (-2) (-1) (-1), Point.xyz 5 2 1⟩
  velocity := Point.xyz 3 1 0
  radius := Point.xyz 1 0 0
  finish := 2
  gateLower := -1
  gateUpper := 2
  earliest := 1 / 4
  latest := 1
  horizon := 1

private def grazingGeometry : Geometry :=
  ⟨grazingCourse.corridor, ∅, { q | grazingCourse.corridor.Contains q }⟩

private def grazingPath : Path where
  position t := Point.xyz (3 * t - t ^ 3) t 0
  ambientVelocity t := Point.xyz (3 - 3 * t ^ 2) 1 0
  lateralCommand _ := 0
  endTime := 3 / 2

private def grazingGate : Integrated.Certificate :=
  { grazingCourse with gateLower := 1 / 3, gateUpper := 1 }

private def grazingMissGate : Integrated.Certificate :=
  { grazingCourse with gateLower := 1.000000001, gateUpper := 2 }

private theorem axial_error_continuous : Continuous (fun t : ℝ => 3 * t ^ 2) :=
  continuous_const.mul (continuous_id.pow 2)

private theorem axial_error_integral (t : ℝ) : (∫ u in 0..t, 3 * u ^ 2) = t ^ 3 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

private theorem grazing_dynamics : Integrated.Dynamics grazingPath grazingCourse where
  normalized := by ext i; cases i <;> norm_num [grazingPath, grazingCourse, Point.xyz]
  end_nonneg := by norm_num [grazingPath]
  continuous_path := (continuous_pi fun i => by
    cases i with
    | x => exact (continuous_const.mul continuous_id).sub (continuous_id.pow 3)
    | y => exact continuous_id
    | z => exact continuous_const).continuousOn
  integral_law i t _ _ _ _ := by
    cases i with
    | x =>
      have integrable : IntervalIntegrable (fun u : ℝ => 3 * u ^ 2) volume 0 t :=
        axial_error_continuous.intervalIntegrable 0 t
      refine ⟨IntervalIntegrable.sub intervalIntegrable_const integrable, ?_⟩
      change 3 * t - t ^ 3 - (3 * 0 - 0 ^ 3) = ∫ u in 0..t, 3 - 3 * u ^ 2
      rw [intervalIntegral.integral_sub intervalIntegrable_const integrable, axial_error_integral]
      norm_num [intervalIntegral.integral_const, smul_eq_mul]
      ring
    | y =>
      refine ⟨?_, ?_⟩
      · simp [grazingPath, Path.velocity, Point.withLateralCommand, Point.xyz]
      · simp [grazingPath, Path.velocity, Point.withLateralCommand, Point.xyz, intervalIntegral.integral_const,
          smul_eq_mul]
    | z =>
      exact ⟨intervalIntegrable_const, by simp [grazingPath, Path.velocity, Point.withLateralCommand,
        Point.xyz]⟩

private def grazingBudget : Integrated.Budget grazingCourse.latest grazingCourse.radius where
  rate t := Point.xyz (3 * t ^ 2) 0 0
  integrable i := by
    cases i with
    | x => exact axial_error_continuous.intervalIntegrable ..
    | y | z => exact intervalIntegrable_const
  nonneg i := ae_of_all _ fun t => by
    cases i with
    | x => exact mul_nonneg (by norm_num) (sq_nonneg t)
    | y | z => exact le_rfl
  total_le i := by
    cases i with
    | x => simpa [grazingCourse, Point.xyz] using (axial_error_integral 1).le
    | y | z => simp [grazingCourse, Point.xyz]

private theorem grazing_enclosure : grazingBudget.Encloses grazingPath := by
  intro i
  apply ae_of_all
  intro t _ _ _ _
  cases i with
  | x =>
    change |3 - 3 * t ^ 2 - 3| ≤ 3 * t ^ 2
    rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  | y | z => norm_num [grazingBudget, grazingPath, grazingCourse, Path.velocity,
      Point.withLateralCommand, Point.xyz]

private theorem grazing_arithmetic : grazingCourse.Arithmetic := by
  constructor
  all_goals try (intro i; cases i)
  all_goals norm_num [grazingCourse, Integrated.Certificate.nominal, Point.xyz, min_def, max_def]

/-- The certified first contact grazes the plane at the deadline on the upper gate edge.
The continuation reverses axially after the contact. -/
theorem deadline_graze_preserves_first_contact :
    ¬ grazingGate.Certifies .gateHit ∧
    FirstFinish grazingGeometry grazingGate grazingPath (1 / 3) .gateHit 1 ∧
    FirstFinish grazingGeometry grazingMissGate grazingPath (1 / 3) .gateMiss 1 ∧
    grazingPath.velocity 1 .x = 0 ∧
    grazingPath.position 1 .y = grazingGate.gateUpper ∧
    ¬ Integrated.TimeoutAt grazingGeometry grazingGate (grazingPath.position 1) 1 ∧
    grazingPath.position (3 / 2) .x < grazingCourse.finish := by
  have coverage : grazingGeometry.Covers grazingCourse.toCourse :=
    ⟨id, id, by simp [Geometry.SolidContact, grazingGeometry]⟩
  have wide_gate : grazingCourse.Certifies .gateHit := by
    norm_num [Integrated.Certificate.Certifies, Integrated.Certificate.terminalLower,
      Integrated.Certificate.terminalUpper, Integrated.Certificate.nominal, grazingCourse, Point.xyz,
      min_def, max_def]
  obtain ⟨τ, first⟩ := Integrated.firstFinish grazing_arithmetic wide_gate coverage grazing_dynamics
    grazingBudget grazing_enclosure (Or.inl (by norm_num [grazingCourse, grazingPath]))
  have τ_nonneg := grazing_arithmetic.earliest_nonneg.trans first.time_bounds.1
  have equation : 3 * τ - τ ^ 3 = 2 := first.at_finish.on_plane
  have factor : (τ - 1) ^ 2 * (τ + 2) = 0 := by nlinarith only [equation]
  have at_deadline : τ = 1 := by
    have square := (mul_eq_zero.mp factor).resolve_right (by linarith only [τ_nonneg])
    nlinarith only [square, sq_nonneg (τ - 1)]
  subst τ
  have tube := grazing_dynamics.tube grazing_arithmetic grazingBudget grazing_enclosure
    (t := 1) (by norm_num [grazingPath, grazingCourse])
  have true_gate : Certifies grazingGate (1 / 3) .gateHit := by
    norm_num [Certifies, center, radius, grazingGate, grazingCourse, Point.xyz]
  have signed : FirstFinish grazingGeometry grazingGate grazingPath (1 / 3) .gateHit 1 :=
    reclassify (c := grazingCourse) first (by norm_num [grazingCourse, Point.xyz]) tube true_gate
  have disjoint_gate : Certifies grazingMissGate (1 / 3) .gateMiss := by
    norm_num [Certifies, center, radius, grazingMissGate, grazingCourse, Point.xyz]
  have miss : FirstFinish grazingGeometry grazingMissGate grazingPath (1 / 3) .gateMiss 1 :=
    reclassify (c := grazingCourse) first (by norm_num [grazingCourse, Point.xyz]) tube disjoint_gate
  refine ⟨?_, signed, miss, ?_, rfl, signed.at_finish.noTimeout, ?_⟩
  · norm_num [Integrated.Certificate.Certifies, Integrated.Certificate.terminalLower,
      Integrated.Certificate.terminalUpper, Integrated.Certificate.nominal, grazingGate, grazingCourse,
      Point.xyz, min_def, max_def]
  · norm_num [grazingPath, Path.velocity, Point.withLateralCommand, Point.xyz]
  · norm_num [grazingPath, grazingCourse, Point.xyz]

end Navier.Tunnel.FirstEvent.SignedFinish.Regressions
