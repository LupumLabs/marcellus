import Navier.IntegratedFirstEventSource.Soundness
import Navier.Tunnel.FirstEvent.ReferenceTransfer

/-! Principal integrated first-event fixture on the outward-rounded nanometre grid. -/

namespace Navier.IntegratedFirstEventSource

open Aeneas.Std NavierIntegratedFirstEventSource.integrated_first_event
open Navier.Tunnel.FirstEvent

def principal : IntegratedFirstEventInput where
  x := ⟨14500000#i64, 10000000#i64, 380000000#i64, 2000000000#i64, 3792591#u64⟩
  y := ⟨(-17800000)#i64, (-25000000)#i64, 10000000#i64, 100000000#i64, 3792591#u64⟩
  z := ⟨61500000#i64, 50000000#i64, 73000000#i64, 0#i64, 3792591#u64⟩
  finish := 370500000#i64
  gate_lower := (-4000000)#i64
  gate_upper := 4000000#i64
  time_denominator := 1000#u32
  earliest_tick := 176#u32
  latest_tick := 180#u32
  horizon_tick := 400#u32

theorem principal_accepted : check_integrated_first_event principal = .ok (.Ok .GateHit) := by rfl

noncomputable def roundedCertificate : Integrated.Certificate :=
  { ReferenceTransfer.certificate with radius := fun _ => 0.003792591 }

theorem principal_decoded : decode (1 / 1000000000) principal = roundedCertificate := by
  unfold decode roundedCertificate ReferenceTransfer.certificate EmptyCorridor.certificate
  congr 1
  all_goals try (congr 1 <;> funext i <;> cases i)
  all_goals norm_num [principal, decodeWord, decodeRadius, decodeTime, sourceAxis, Point.xyz,
    Point.withLateralCommand, ReferenceTransfer.plug, ReferenceTransfer.command, IScalar.ofInt_val_eq]

theorem principal_radius_outward (i : Axis) :
    ReferenceTransfer.certificate.radius i ≤ roundedCertificate.radius i := by
  norm_num [roundedCertificate, ReferenceTransfer.certificate, ReferenceTransfer.combinedBudget, ReferenceTransfer.referenceBudget,
    ReferenceTransfer.incrementalBudget]

theorem principal_terminal_bounds : roundedCertificate.terminalLower = -0.003992591 ∧
    roundedCertificate.terminalUpper = 0.003992591 := by
  norm_num [Integrated.Certificate.terminalLower, Integrated.Certificate.terminalUpper,
    Integrated.Certificate.nominal, roundedCertificate, ReferenceTransfer.certificate, EmptyCorridor.certificate,
    ReferenceTransfer.plug, ReferenceTransfer.command, Point.withLateralCommand, Point.xyz, min_def, max_def]

/-- A trajectory satisfying the fixture premises has at least 7,409 nm of
lateral clearance at the source-enclosed first finish. -/
theorem principal_first_finish {p : Path} (dynamics : Integrated.Dynamics p ReferenceTransfer.certificate)
    (budget : Integrated.Budget ReferenceTransfer.certificate.latest ReferenceTransfer.certificate.radius)
    (enclosed : budget.Encloses p) (available : Integrated.Available p ReferenceTransfer.geometry ReferenceTransfer.certificate) :
    ∃ t, Integrated.FirstFinish ReferenceTransfer.geometry roundedCertificate p .gateHit t ∧
      0.000007409 ≤ roundedCertificate.gateUpper - |p.position t .y| := by
  let roundedBudget : Integrated.Budget roundedCertificate.latest roundedCertificate.radius :=
    ⟨budget.rate, budget.integrable, budget.nonneg,
      fun i => (budget.total_le i).trans (principal_radius_outward i)⟩
  have roundedDynamics : Integrated.Dynamics p roundedCertificate :=
    ⟨dynamics.normalized, dynamics.end_nonneg, dynamics.continuous_path, dynamics.integral_law⟩
  have checked := check_integrated_first_event_first_finish (p := p) (g := ReferenceTransfer.geometry)
    (unit := 1 / 1000000000) (by norm_num) principal_accepted
  rw [principal_decoded] at checked
  obtain ⟨t, first⟩ := checked ReferenceTransfer.coverage roundedDynamics roundedBudget enclosed available
  have lateral := first.lateral_bounds
  rw [principal_terminal_bounds.1, principal_terminal_bounds.2] at lateral
  have bounded := abs_le.mpr lateral
  refine ⟨t, first, ?_⟩
  norm_num [roundedCertificate, ReferenceTransfer.certificate, EmptyCorridor.certificate] at ⊢
  linarith only [bounded]

theorem principal_gate_ties :
    check_integrated_first_event { principal with y := { principal.y with radius := 3800000#u64 } }
      = .ok (.Ok .GateHit) ∧
    check_integrated_first_event { principal with y := { principal.y with radius := 3800001#u64 } }
      = .ok (.Err .UncertifiedGate) := ⟨rfl, rfl⟩

theorem principal_gate_separation :
    check_integrated_first_event { principal with gate_lower := 3992591#i64 }
      = .ok (.Err .UncertifiedGate) ∧
    check_integrated_first_event { principal with gate_lower := 3992592#i64 }
      = .ok (.Ok .GateMiss) := ⟨rfl, rfl⟩

theorem principal_corridor_touch :
    check_integrated_first_event { principal with x :=
      { principal.x with corridor_lower := 10707409#i64 } } = .ok (.Err .UncertifiedCorridor) := by
  rfl

theorem principal_early_touch :
    check_integrated_first_event { principal with
      time_denominator := 2000000000#u32
      earliest_tick := 352207409#u32
      latest_tick := 360000000#u32
      horizon_tick := 800000000#u32 } = .ok (.Err .UnbracketedFinish) := by rfl

private def deadline : IntegratedFirstEventInput where
  x := ⟨0#i64, (-1)#i64, 3#i64, 1#i64, 0#u64⟩
  y := ⟨0#i64, (-1)#i64, 1#i64, 0#i64, 0#u64⟩
  z := ⟨0#i64, (-1)#i64, 1#i64, 0#i64, 0#u64⟩
  finish := 2#i64
  gate_lower := 0#i64
  gate_upper := 0#i64
  time_denominator := 1#u32
  earliest_tick := 1#u32
  latest_tick := 2#u32
  horizon_tick := 2#u32

theorem deadline_accepted : check_integrated_first_event deadline = .ok (.Ok .GateHit) := by rfl

end Navier.IntegratedFirstEventSource

/-- info: 'NavierIntegratedFirstEventSource.integrated_first_event.check_integrated_first_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierIntegratedFirstEventSource.integrated_first_event.check_integrated_first_event

/-- info: 'Navier.IntegratedFirstEventSource.check_integrated_first_event_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntegratedFirstEventSource.check_integrated_first_event_sound

/-- info: 'Navier.IntegratedFirstEventSource.check_integrated_first_event_first_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntegratedFirstEventSource.check_integrated_first_event_first_finish

/-- info: 'Navier.IntegratedFirstEventSource.principal_first_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntegratedFirstEventSource.principal_first_finish

/-- info: 'Navier.IntegratedFirstEventSource.principal_gate_ties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntegratedFirstEventSource.principal_gate_ties

/-- info: 'Navier.IntegratedFirstEventSource.deadline_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntegratedFirstEventSource.deadline_accepted
