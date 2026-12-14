import Navier.IntegratedFirstEventSource.Principal
import Navier.Tunnel.FirstEvent.SignedFinish

/-! Conditional signed gate transfer for the stronger increment budget. -/

noncomputable section

namespace Navier.Tunnel.FirstEvent.SignedTransfer

open Set MeasureTheory
open Aeneas.Std NavierIntegratedFirstEventSource.integrated_first_event
open Navier.IntegratedFirstEventSource

def slope : ℝ := 1 / 20

def strongerBudget : ℝ := 0.00380908

def sharperDeficit : ℝ := 0.000009216656813098

def certificate (axial transverse : ℝ) : Integrated.Certificate :=
  { ReferenceTransfer.certificate with radius := Point.xyz axial transverse transverse }

theorem slope_eq (axial transverse : ℝ) :
    (certificate axial transverse).velocity .y = slope * (certificate axial transverse).velocity .x := by
  norm_num [certificate, ReferenceTransfer.certificate, ReferenceTransfer.plug, ReferenceTransfer.command, Point.withLateralCommand,
    Point.xyz, slope]

theorem center_eq (axial transverse : ℝ) :
    SignedFinish.center (certificate axial transverse) slope = 0 := by
  norm_num [SignedFinish.center, certificate, ReferenceTransfer.certificate, EmptyCorridor.certificate, Point.xyz, slope]

theorem radius_eq (axial transverse : ℝ) :
    SignedFinish.radius (certificate axial transverse) slope = transverse + axial / 20 := by
  norm_num [SignedFinish.radius, certificate, Point.xyz, slope]
  ring

private def chronologyInput (axial transverse : U64) : IntegratedFirstEventInput :=
  { principal with
    x := { principal.x with radius := axial }
    y := { principal.y with radius := transverse }
    z := { principal.z with radius := transverse }
    gate_lower := (-5000000)#i64
    gate_upper := 5000000#i64 }

def originalInput : IntegratedFirstEventInput := chronologyInput 3792591#u64 3770000#u64

def sharperInput : IntegratedFirstEventInput := chronologyInput 3818297#u64 3809080#u64

theorem original_input_accepted :
    check_integrated_first_event originalInput = .ok (.Ok .GateHit) := by rfl

theorem sharper_input_accepted :
    check_integrated_first_event sharperInput = .ok (.Ok .GateHit) := by rfl

/-- Keeping the same chronology data and asking the raw time box to classify the physical gate
produces a refusal at the larger budget. -/
theorem sharper_raw_gate_refused :
    check_integrated_first_event { sharperInput with
      gate_lower := principal.gate_lower, gate_upper := principal.gate_upper } =
        .ok (.Err .UncertifiedGate) := by rfl

private def chronologyCertificate (axial transverse : ℝ) : Integrated.Certificate :=
  { certificate axial transverse with gateLower := -0.005, gateUpper := 0.005 }

private theorem decode_chronology_input (axial transverse : U64) :
    decode (1 / 1000000000) (chronologyInput axial transverse) =
      chronologyCertificate (decodeRadius (1 / 1000000000) axial)
        (decodeRadius (1 / 1000000000) transverse) := by
  unfold decode chronologyCertificate certificate ReferenceTransfer.certificate EmptyCorridor.certificate
  congr 1
  all_goals try (congr 1 <;> funext i <;> cases i)
  all_goals norm_num [chronologyInput, principal, decodeWord, decodeTime, sourceAxis, Point.xyz,
    Point.withLateralCommand, ReferenceTransfer.plug, ReferenceTransfer.command, IScalar.ofInt_val_eq]

private theorem original_decoded :
    decode (1 / 1000000000) originalInput = chronologyCertificate 0.003792591 0.00377 := by
  rw [originalInput, decode_chronology_input]
  norm_num [decodeRadius]

private theorem sharper_decoded :
    decode (1 / 1000000000) sharperInput = chronologyCertificate 0.003818297 0.00380908 := by
  rw [sharperInput, decode_chronology_input]
  norm_num [decodeRadius]

/-- A corridor-uniform reference bound with its axial error charged by an integrated rate. -/
structure AxialHeatBound (deficit : ℝ) where
  rate : ℝ → ℝ
  integrable : IntervalIntegrable rate volume 0 ReferenceTransfer.certificate.latest
  nonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 ReferenceTransfer.certificate.latest)] rate
  total_le : (∫ t in 0..ReferenceTransfer.certificate.latest, rate t) ≤ deficit
  controls : ∀ᵐ t ∂volume, t ∈ Icc 0 ReferenceTransfer.certificate.latest → ∀ q, ReferenceTransfer.InObservationBox q →
    |ReferenceTransfer.heatReference (ReferenceTransfer.releaseAge + t) q .x - ReferenceTransfer.plug .x| ≤ rate t

def oldHeatBound (reference : ReferenceTransfer.ReferenceBarrier) : AxialHeatBound ReferenceTransfer.referenceBudget where
  rate _ := ReferenceTransfer.referenceRate
  integrable := intervalIntegrable_const
  nonneg := ae_of_all _ fun _ => ReferenceTransfer.reference_rate_nonneg
  total_le := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    exact ReferenceTransfer.reference_budget_checked.le
  controls := reference

/-- The componentwise observation is evaluated on the original prepared flight clock. -/
structure IncrementalObservation (velocity : ReferenceTransfer.Velocity) (bound : ℝ) where
  budget : Integrated.Budget ReferenceTransfer.certificate.latest (fun _ => bound)
  controls : ∀ᵐ t ∂volume, t ∈ Icc 0 ReferenceTransfer.certificate.latest → ∀ q, ReferenceTransfer.InObservationBox q →
    ∀ i, |velocity (ReferenceTransfer.releaseAge + t) q i - ReferenceTransfer.heatReference (ReferenceTransfer.releaseAge + t) q i| ≤
      budget.rate t i

private def heatRates {deficit : ℝ} (heat : AxialHeatBound deficit) (t : ℝ) : Point :=
  Point.xyz (heat.rate t) 0 0

private def totalBudget {velocity : ReferenceTransfer.Velocity} {E D : ℝ}
    (heat : AxialHeatBound D) (obs : IncrementalObservation velocity E) :
    Integrated.Budget (certificate (E + D) E).latest (certificate (E + D) E).radius where
  rate t i := obs.budget.rate t i + heatRates heat t i
  integrable i := by
    apply (obs.budget.integrable i).add
    cases i with
    | x => exact heat.integrable
    | y | z => exact intervalIntegrable_const
  nonneg i := by
    cases i with
    | x =>
      filter_upwards [obs.budget.nonneg .x, heat.nonneg] with t response reference
      exact add_nonneg response reference
    | y | z => simpa only [heatRates, Point.xyz, add_zero, certificate] using obs.budget.nonneg _
  total_le i := by
    cases i with
    | x =>
      change (∫ t in 0..ReferenceTransfer.certificate.latest, obs.budget.rate t .x + heat.rate t) ≤ E + D
      rw [intervalIntegral.integral_add (obs.budget.integrable .x) heat.integrable]
      exact add_le_add (obs.budget.total_le .x) heat.total_le
    | y | z => simpa only [heatRates, Point.xyz, add_zero, certificate] using obs.budget.total_le _

private theorem totalEnclosure {velocity : ReferenceTransfer.Velocity} {E D : ℝ}
    {position : ℝ → Point} {endTime : ℝ}
    (heat : AxialHeatBound D) (obs : IncrementalObservation velocity E) :
    (totalBudget heat obs).Encloses (ReferenceTransfer.trajectory velocity position endTime) := by
  intro i
  filter_upwards [heat.controls, obs.controls] with t ref inc ht0 _ ht inside
  have in_box : ReferenceTransfer.InObservationBox (position t) := fun j => ⟨(inside j).1.le, (inside j).2.le⟩
  have reference : |ReferenceTransfer.heatReference (ReferenceTransfer.releaseAge + t) (position t) i - ReferenceTransfer.plug i| ≤
      heatRates heat t i := by
    cases i with
    | x => exact ref ⟨ht0, ht⟩ _ in_box
    | y | z => simp [heatRates, ReferenceTransfer.heatReference, ReferenceTransfer.plug, Point.xyz]
  have split : (ReferenceTransfer.trajectory velocity position endTime).velocity t i -
      (certificate (E + D) E).velocity i =
      (velocity (ReferenceTransfer.releaseAge + t) (position t) i -
        ReferenceTransfer.heatReference (ReferenceTransfer.releaseAge + t) (position t) i) +
      (ReferenceTransfer.heatReference (ReferenceTransfer.releaseAge + t) (position t) i - ReferenceTransfer.plug i) := by
    cases i <;>
      simp only [ReferenceTransfer.trajectory, Path.velocity, certificate, ReferenceTransfer.certificate, Point.withLateralCommand] <;>
      ring
  rw [split]
  exact (abs_add_le ..).trans (add_le_add (inc ⟨ht0, ht⟩ _ in_box i) reference)

private theorem exact_arithmetic {axial transverse E D : ℝ}
    (checked : (chronologyCertificate axial transverse).Arithmetic)
    (outward : ∀ i, (certificate (E + D) E).radius i ≤ (chronologyCertificate axial transverse).radius i)
    (nonnegative : ∀ i, 0 ≤ (certificate (E + D) E).radius i) :
    (certificate (E + D) E).Arithmetic where
  earliest_nonneg := checked.earliest_nonneg
  time_order := checked.time_order
  by_horizon := checked.by_horizon
  radius_nonneg := nonnegative
  finish_excluded := (add_le_add le_rfl (outward .x)).trans_lt checked.finish_excluded
  finish_forced := checked.finish_forced.trans (sub_le_sub_left (outward .x) _)
  corridor_lower i := (checked.corridor_lower i).trans_le (sub_le_sub_left (outward i) _)
  corridor_upper i := (add_le_add le_rfl (outward i)).trans_lt (checked.corridor_upper i)
  gate_order := by norm_num [certificate, ReferenceTransfer.certificate, EmptyCorridor.certificate]

private theorem source_first_finish {p : Path} {E D axial transverse : ℝ}
    {input : IntegratedFirstEventInput}
    (accepted : check_integrated_first_event input = .ok (.Ok .GateHit))
    (decoded : decode (1 / 1000000000) input = chronologyCertificate axial transverse)
    (nonnegative : ∀ i, 0 ≤ (certificate (E + D) E).radius i)
    (axial_outward : E + D ≤ axial) (transverse_outward : E ≤ transverse)
    (exact_gate : SignedFinish.Certifies (certificate (E + D) E) slope .gateHit)
    (rounded_gate : SignedFinish.Certifies (certificate axial transverse) slope .gateHit)
    (dynamics : Integrated.Dynamics p ReferenceTransfer.certificate)
    (budget : Integrated.Budget (certificate (E + D) E).latest (certificate (E + D) E).radius)
    (enclosed : budget.Encloses p) (available : Integrated.Available p ReferenceTransfer.geometry ReferenceTransfer.certificate) :
    ∃ τ, SignedFinish.FirstFinish ReferenceTransfer.geometry (certificate (E + D) E) p slope .gateHit τ ∧
      SignedFinish.FirstFinish ReferenceTransfer.geometry (certificate axial transverse) p slope .gateHit τ := by
  have witness := check_integrated_first_event_sound (unit := 1 / 1000000000) (by norm_num) accepted
  rw [decoded] at witness
  obtain ⟨arithmetic, time_gate⟩ := witness
  have outward (i : Axis) :
      (certificate (E + D) E).radius i ≤ (chronologyCertificate axial transverse).radius i := by
    cases i
    · exact axial_outward
    · exact transverse_outward
    · exact transverse_outward
  let roundedBudget : Integrated.Budget (chronologyCertificate axial transverse).latest
      (chronologyCertificate axial transverse).radius :=
    ⟨budget.rate, budget.integrable, budget.nonneg, fun i => (budget.total_le i).trans (outward i)⟩
  have roundedDynamics : Integrated.Dynamics p (chronologyCertificate axial transverse) :=
    ⟨dynamics.normalized, dynamics.end_nonneg, dynamics.continuous_path, dynamics.integral_law⟩
  have exactDynamics : Integrated.Dynamics p (certificate (E + D) E) :=
    ⟨dynamics.normalized, dynamics.end_nonneg, dynamics.continuous_path, dynamics.integral_law⟩
  have coverage : ReferenceTransfer.geometry.Covers (chronologyCertificate axial transverse).toCourse :=
    ⟨ReferenceTransfer.coverage.interior, ReferenceTransfer.coverage.active, ReferenceTransfer.coverage.empty⟩
  obtain ⟨τ, first⟩ := Integrated.firstFinish arithmetic time_gate coverage roundedDynamics
    roundedBudget enclosed available
  have within : τ ∈ Icc 0 (min p.endTime (chronologyCertificate axial transverse).latest) :=
    ⟨arithmetic.earliest_nonneg.trans first.time_bounds.1,
      le_min first.time_available first.time_bounds.2⟩
  have exactTube := exactDynamics.tube (exact_arithmetic arithmetic outward nonnegative) budget enclosed within
  have roundedTube := roundedDynamics.tube arithmetic roundedBudget enclosed within
  refine ⟨τ, ?_, ?_⟩
  · exact SignedFinish.reclassify (c := chronologyCertificate axial transverse)
      first (slope_eq axial transverse) exactTube exact_gate
  · exact SignedFinish.reclassify (c := chronologyCertificate axial transverse)
      first (slope_eq axial transverse) roundedTube rounded_gate

structure GateHit (c : Integrated.Certificate) (p : Path) (τ clearance : ℝ) : Prop where
  first : SignedFinish.FirstFinish ReferenceTransfer.geometry c p slope .gateHit τ
  lateral_slack : clearance ≤ c.gateUpper - |p.position τ .y|

private theorem hit_with_slack {p : Path} {τ axial transverse clearance : ℝ}
    (first : SignedFinish.FirstFinish ReferenceTransfer.geometry (certificate axial transverse) p slope .gateHit τ)
    (slack : clearance ≤ 0.004 - (transverse + axial / 20)) :
    GateHit (certificate axial transverse) p τ clearance := by
  have tube := first.projected_error
  rw [center_eq, sub_zero, radius_eq] at tube
  refine ⟨first, ?_⟩
  norm_num [certificate, ReferenceTransfer.certificate, EmptyCorridor.certificate]
  linarith only [tube, slack]

private theorem certifies_hit {axial transverse : ℝ} (inside : transverse + axial / 20 ≤ 0.004) :
    SignedFinish.Certifies (certificate axial transverse) slope .gateHit := by
  unfold SignedFinish.Certifies
  rw [center_eq, radius_eq]
  norm_num [certificate, ReferenceTransfer.certificate, EmptyCorridor.certificate]
  linarith only [inside]

/-- The original heat and response premises give the signed clearance, including the
clearance after rounding the axial radius outward to nanometres. -/
theorem original_first_finish {velocity : ReferenceTransfer.Velocity} {position : ℝ → Point} {endTime : ℝ}
    (dynamics : Integrated.Dynamics (ReferenceTransfer.trajectory velocity position endTime) ReferenceTransfer.certificate)
    (available : Integrated.Available (ReferenceTransfer.trajectory velocity position endTime) ReferenceTransfer.geometry ReferenceTransfer.certificate)
    (reference : ReferenceTransfer.ReferenceBarrier) (obs : ReferenceTransfer.IncrementalObservation velocity) :
    ∃ τ, GateHit (certificate ReferenceTransfer.combinedBudget ReferenceTransfer.incrementalBudget)
      (ReferenceTransfer.trajectory velocity position endTime) τ 0.0000403704696186910795 ∧
      GateHit (certificate 0.003792591 0.00377)
        (ReferenceTransfer.trajectory velocity position endTime) τ 0.00004037045 := by
  let response : IncrementalObservation velocity ReferenceTransfer.incrementalBudget := ⟨obs.budget, obs.controls⟩
  let heat := oldHeatBound reference
  have nonnegative (i : Axis) :
      0 ≤ (certificate ReferenceTransfer.combinedBudget ReferenceTransfer.incrementalBudget).radius i := by
    cases i <;>
      norm_num [certificate, Point.xyz, ReferenceTransfer.combinedBudget, ReferenceTransfer.incrementalBudget, ReferenceTransfer.referenceBudget]
  have exact_slack : (0.0000403704696186910795 : ℝ) ≤
      0.004 - (ReferenceTransfer.incrementalBudget + (ReferenceTransfer.incrementalBudget + ReferenceTransfer.referenceBudget) / 20) := by
    norm_num [ReferenceTransfer.incrementalBudget, ReferenceTransfer.referenceBudget]
  have rounded_slack : (0.00004037045 : ℝ) ≤ 0.004 - (0.00377 + 0.003792591 / 20) := by norm_num
  obtain ⟨τ, exactFirst, roundedFirst⟩ := source_first_finish original_input_accepted original_decoded
    nonnegative (by norm_num [ReferenceTransfer.combinedBudget, ReferenceTransfer.incrementalBudget, ReferenceTransfer.referenceBudget])
    (by norm_num [ReferenceTransfer.incrementalBudget]) (certifies_hit (by linarith only [exact_slack]))
    (certifies_hit (by linarith only [rounded_slack])) dynamics
    (totalBudget heat response) (totalEnclosure heat response) available
  exact ⟨τ, hit_with_slack exactFirst exact_slack, hit_with_slack roundedFirst rounded_slack⟩

/-- A validated smaller axial heat deficit permits the larger response budget. The same
physical first finish satisfies both the exact and outward-rounded signed gate bounds. -/
theorem sharper_first_finish {velocity : ReferenceTransfer.Velocity} {position : ℝ → Point} {endTime : ℝ}
    (dynamics : Integrated.Dynamics (ReferenceTransfer.trajectory velocity position endTime) ReferenceTransfer.certificate)
    (available : Integrated.Available (ReferenceTransfer.trajectory velocity position endTime) ReferenceTransfer.geometry ReferenceTransfer.certificate)
    (reference : AxialHeatBound sharperDeficit) (obs : IncrementalObservation velocity strongerBudget) :
    ∃ τ, GateHit (certificate (strongerBudget + sharperDeficit) strongerBudget)
      (ReferenceTransfer.trajectory velocity position endTime) τ 0.0000000051671593451 ∧
      GateHit (certificate 0.003818297 0.00380908)
        (ReferenceTransfer.trajectory velocity position endTime) τ 0.00000000515 := by
  have nonnegative (i : Axis) :
      0 ≤ (certificate (strongerBudget + sharperDeficit) strongerBudget).radius i := by
    cases i <;> norm_num [certificate, strongerBudget, sharperDeficit, Point.xyz]
  have exact_slack : (0.0000000051671593451 : ℝ) ≤
      0.004 - (strongerBudget + (strongerBudget + sharperDeficit) / 20) := by
    norm_num [strongerBudget, sharperDeficit]
  have rounded_slack : (0.00000000515 : ℝ) ≤ 0.004 - (0.00380908 + 0.003818297 / 20) := by norm_num
  obtain ⟨τ, exactFirst, roundedFirst⟩ := source_first_finish sharper_input_accepted sharper_decoded
    nonnegative (by norm_num [strongerBudget, sharperDeficit]) (by norm_num [strongerBudget])
    (certifies_hit (by linarith only [exact_slack])) (certifies_hit (by linarith only [rounded_slack]))
    dynamics (totalBudget reference obs) (totalEnclosure reference obs) available
  exact ⟨τ, hit_with_slack exactFirst exact_slack, hit_with_slack roundedFirst rounded_slack⟩

end Navier.Tunnel.FirstEvent.SignedTransfer
