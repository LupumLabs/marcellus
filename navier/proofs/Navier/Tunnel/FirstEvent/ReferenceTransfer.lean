import Navier.Tunnel.FirstEvent.Integrated
import Navier.Tunnel.FirstEvent.EmptyCorridor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Conditional first-gate transfer for the reference corridor at release age `1/2`.
`ReferenceBarrier` and `IncrementalObservation.controls` are premises on the
closed `certificate.corridor` for almost every flight time in `[0, certificate.latest]`. -/

noncomputable section

namespace Navier.Tunnel.FirstEvent.ReferenceTransfer

open Set MeasureTheory

def releaseAge : ℝ := 1 / 2
def command : ℝ := 1 / 10
def plug : Point := Point.xyz 2 0 0

def referenceBudget : ℝ := 0.00002259060762617841
def incrementalBudget : ℝ := 0.00377
def combinedBudget : ℝ := incrementalBudget + referenceBudget

def certificate : Integrated.Certificate where
  start := EmptyCorridor.certificate.start
  corridor := EmptyCorridor.certificate.corridor
  velocity := plug.withLateralCommand command
  radius _ := combinedBudget
  finish := EmptyCorridor.certificate.finish
  gateLower := EmptyCorridor.certificate.gateLower
  gateUpper := EmptyCorridor.certificate.gateUpper
  earliest := 0.176
  latest := 0.180
  horizon := EmptyCorridor.certificate.horizon

abbrev geometry := EmptyCorridor.geometry

theorem arithmetic : certificate.Arithmetic := by
  constructor
  all_goals try (intro i; cases i)
  all_goals norm_num [certificate, Integrated.Certificate.nominal, EmptyCorridor.certificate, plug,
    command, combinedBudget, incrementalBudget, referenceBudget, Point.withLateralCommand,
    Point.xyz, min_def, max_def]

theorem terminal_bounds : certificate.terminalLower = -0.00399259060762617841 ∧
    certificate.terminalUpper = 0.00399259060762617841 := by
  norm_num [Integrated.Certificate.terminalLower, Integrated.Certificate.terminalUpper,
    Integrated.Certificate.nominal, certificate, EmptyCorridor.certificate, plug, command,
    Point.withLateralCommand, Point.xyz, combinedBudget, incrementalBudget, referenceBudget,
    min_def, max_def]

theorem certifies_hit : certificate.Certifies .gateHit := by
  change certificate.gateLower ≤ certificate.terminalLower ∧
    certificate.terminalUpper ≤ certificate.gateUpper
  rw [terminal_bounds.1, terminal_bounds.2]
  norm_num [certificate, EmptyCorridor.certificate]

theorem coverage : geometry.Covers certificate.toCourse where
  interior := EmptyCorridor.coverage.interior
  active := EmptyCorridor.coverage.active
  empty := EmptyCorridor.coverage.empty

private def expPartial (x : ℚ) : ℚ :=
  (List.range 17).foldl (fun total k => total + x ^ k / (Nat.factorial k : ℚ)) 0

private def erfcUpper (r : ℚ) : ℚ := 1 / ((177 / 100) * r * expPartial (r ^ 2))

private def referenceRateRat : ℚ :=
  2 * (erfcUpper (284 / 100) + erfcUpper (442 / 100) +
    erfcUpper (576 / 100) + erfcUpper (879 / 100))

/-- The rational cap from the report's four comparison barriers. -/
def referenceRate : ℝ := referenceRateRat

private theorem reference_rate_check :
    0 ≤ referenceRateRat ∧
      referenceRateRat * (9 / 50) < 2259060762617841 / 100000000000000000000 := by
  decide +kernel

theorem reference_rate_nonneg : 0 ≤ referenceRate := Rat.cast_nonneg.mpr reference_rate_check.1

theorem reference_budget_checked : certificate.latest * referenceRate < referenceBudget := by
  have clock : certificate.latest = (9 : ℝ) / 50 := by norm_num [certificate]
  have rounded : referenceBudget = (2259060762617841 : ℝ) / 100000000000000000000 := by
    norm_num [referenceBudget]
  rw [clock, rounded, mul_comm, referenceRate]
  have checked := (Rat.cast_lt (K := ℝ)).mpr reference_rate_check.2
  simpa [Rat.cast_mul] using checked

abbrev Velocity := ℝ → Point → Point

/-- The coordinate of the interval heat profile is measured from the lower wall. -/
def heatProfile (length age z : ℝ) : ℝ :=
  (4 / Real.pi) * ∑' k : ℕ,
    let m : ℝ := (2 * k + 1 : ℕ)
    Real.sin (m * Real.pi * z / length) / m *
      Real.exp (-(1 / 10000 : ℝ) * (m * Real.pi / length) ^ 2 * age)

def heatReference : Velocity := fun age q =>
  Point.xyz (2 * heatProfile (6 / 25) age (q .y + 3 / 25) *
    heatProfile (3 / 25) age (q .z)) 0 0

/-- The observation region of the report is the closure of the validation corridor. -/
def InObservationBox (q : Point) : Prop :=
  ∀ i, certificate.corridor.lower i ≤ q i ∧ q i ≤ certificate.corridor.upper i

/-- Analytic input for the four heat barriers on the stated corridor and age interval. -/
def ReferenceBarrier : Prop :=
  ∀ᵐ t ∂volume, t ∈ Icc 0 certificate.latest → ∀ q, InObservationBox q →
    |heatReference (releaseAge + t) q .x - plug .x| ≤ referenceRate

/-- A measurable rate bound holds at every observation point on a common full-measure
set of flight times. The velocity is the spatial representative sampled by the probe. -/
structure IncrementalObservation (velocity : Velocity) where
  budget : Integrated.Budget certificate.latest (fun _ => incrementalBudget)
  controls : ∀ᵐ t ∂volume, t ∈ Icc 0 certificate.latest → ∀ q, InObservationBox q → ∀ i,
    |velocity (releaseAge + t) q i - heatReference (releaseAge + t) q i| ≤ budget.rate t i

/-- The path law evaluates the selected spatial representative at the actual position,
using the fluid age at release plus elapsed flight time and the held lateral command. -/
def trajectory (velocity : Velocity) (position : ℝ → Point) (endTime : ℝ) : Path where
  position := position
  ambientVelocity t := velocity (releaseAge + t) (position t)
  lateralCommand _ := command
  endTime := endTime

private def totalError {velocity : Velocity} (obs : IncrementalObservation velocity) :
    Integrated.Budget certificate.latest certificate.radius where
  rate t i := obs.budget.rate t i + referenceRate
  integrable i := (obs.budget.integrable i).add intervalIntegrable_const
  nonneg i := (obs.budget.nonneg i).mono fun _ h => add_nonneg h reference_rate_nonneg
  total_le i := by
    change (∫ t in 0..certificate.latest, obs.budget.rate t i + referenceRate) ≤ combinedBudget
    rw [intervalIntegral.integral_add (obs.budget.integrable i) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    exact add_le_add (obs.budget.total_le i) reference_budget_checked.le

private theorem totalEnclosure {velocity : Velocity} {position : ℝ → Point} {endTime : ℝ}
    (reference : ReferenceBarrier) (obs : IncrementalObservation velocity) :
    (totalError obs).Encloses (trajectory velocity position endTime) := by
  intro i
  filter_upwards [reference, obs.controls] with t ref inc ht0 _ ht inside
  have in_box : InObservationBox (position t) := fun j =>
    ⟨(inside j).1.le, (inside j).2.le⟩
  have ref_i : |heatReference (releaseAge + t) (position t) i - plug i| ≤ referenceRate := by
    cases i with
    | x => exact ref ⟨ht0, ht⟩ _ in_box
    | y => simpa only [heatReference, plug, Point.xyz, sub_self, abs_zero] using reference_rate_nonneg
    | z => simpa only [heatReference, plug, Point.xyz, sub_self, abs_zero] using reference_rate_nonneg
  have decomposition : (trajectory velocity position endTime).velocity t i - certificate.velocity i =
      (velocity (releaseAge + t) (position t) i - heatReference (releaseAge + t) (position t) i) +
        (heatReference (releaseAge + t) (position t) i - plug i) := by
    cases i <;> simp only [trajectory, Path.velocity, certificate, Point.withLateralCommand] <;> ring
  rw [decomposition]
  exact (abs_add_le ..).trans (add_le_add (inc ⟨ht0, ht⟩ _ in_box i) ref_i)

structure GateHit (p : Path) (τ : ℝ) : Prop where
  first : Integrated.FirstFinish geometry certificate p .gateHit τ
  lateral_slack : certificate.gateUpper - |p.position τ .y| ≥ 0.00000740939237382159

theorem GateHit.slack_gt_7409nm {p : Path} {τ : ℝ} (hit : GateHit p τ) :
    0.000007409 < certificate.gateUpper - |p.position τ .y| :=
  (by norm_num : (0.000007409 : ℝ) < 0.00000740939237382159).trans_le hit.lateral_slack

private theorem physical_slack {p : Path} {τ : ℝ}
    (first : Integrated.FirstFinish geometry certificate p .gateHit τ) : GateHit p τ := by
  have lateral := first.lateral_bounds
  rw [terminal_bounds.1, terminal_bounds.2] at lateral
  have bounded := abs_le.mpr lateral
  refine ⟨first, ?_⟩
  norm_num [certificate, EmptyCorridor.certificate] at bounded ⊢
  linarith only [bounded]

/-- Conditional event theorem for an admitted trajectory through its available end.
The dynamics and continuation premises supply the trajectory, and the observation
premise supplies the incremental estimate for the selected velocity representative. -/
theorem conditional_first_finish {velocity : Velocity} {position : ℝ → Point} {endTime : ℝ}
    (dynamics : Integrated.Dynamics (trajectory velocity position endTime) certificate)
    (available : Integrated.Available (trajectory velocity position endTime) geometry certificate)
    (reference : ReferenceBarrier) (obs : IncrementalObservation velocity) :
    ∃ τ, GateHit (trajectory velocity position endTime) τ := by
  obtain ⟨τ, finish⟩ := Integrated.firstFinish arithmetic certifies_hit coverage dynamics
    (totalError obs) (totalEnclosure reference obs) available
  exact ⟨τ, physical_slack finish⟩

/-- Application to a path admitted up to its physical stopping time. -/
theorem conditional_finish_at_end {velocity : Velocity} {position : ℝ → Point} {endTime : ℝ}
    (dynamics : Integrated.Dynamics (trajectory velocity position endTime) certificate)
    (prolongs : (trajectory velocity position endTime).Prolongs geometry certificate.toCourse)
    (live_before : ∀ t ∈ Ico 0 endTime, ¬ geometry.PhysicalEvent certificate.toCourse (position t))
    (reference : ReferenceBarrier) (obs : IncrementalObservation velocity) :
    GateHit (trajectory velocity position endTime) endTime :=
  physical_slack (Integrated.firstFinishAtEnd arithmetic certifies_hit coverage dynamics
    (totalError obs) (totalEnclosure reference obs) prolongs live_before)

end Navier.Tunnel.FirstEvent.ReferenceTransfer
