import Navier.FreeSurfaceGeometrySource.MeterTotal
import Navier.FreeSurfaceGeometrySource.Flow

/-! Bounds concern differences of the actual checked counters, including calls
which refuse after partial accounting. They are independent of CPU timing and
of the numerical enclosure/result propositions. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Accounting

open free_surface.geometry

def Counter (before after : U32) (maximum : Nat) : Prop :=
  before.val ≤ after.val ∧ after.val ≤ before.val+maximum

def Bound (before after : Meter) (batches nodes points phases : Nat) : Prop :=
  after.remaining.val ≤ before.remaining.val ∧
  Counter before.statistics.batches after.statistics.batches batches ∧
  Counter before.statistics.nodes after.statistics.nodes nodes ∧
  Counter before.statistics.point_bundles after.statistics.point_bundles points ∧
  Counter before.statistics.phase_calls after.statistics.phase_calls phases

theorem reflexive (meter : Meter) (batches nodes points phases : Nat) :
    Bound meter meter batches nodes points phases := by
  simp [Bound, Counter]

theorem transitive {before middle after : Meter} {b1 b2 n1 n2 p1 p2 f1 f2 : Nat}
    (first : Bound before middle b1 n1 p1 f1) (second : Bound middle after b2 n2 p2 f2) :
    Bound before after (b1+b2) (n1+n2) (p1+p2) (f1+f2) := by
  rcases first with ⟨r1, b1, n1, p1, f1⟩
  rcases second with ⟨r2, b2, n2, p2, f2⟩
  rcases b1 with ⟨_, _⟩; rcases b2 with ⟨_, _⟩
  rcases n1 with ⟨_, _⟩; rcases n2 with ⟨_, _⟩
  rcases p1 with ⟨_, _⟩; rcases p2 with ⟨_, _⟩
  rcases f1 with ⟨_, _⟩; rcases f2 with ⟨_, _⟩
  simp only [Bound, Counter]
  omega

theorem weaken {before after : Meter} {b1 b2 n1 n2 p1 p2 f1 f2 : Nat}
    (bound : Bound before after b1 n1 p1 f1)
    (batches : b1 ≤ b2) (nodes : n1 ≤ n2) (points : p1 ≤ p2) (phases : f1 ≤ f2) :
    Bound before after b2 n2 p2 f2 := by
  rcases bound with ⟨remaining, b, n, p, f⟩
  rcases b with ⟨_, _⟩; rcases n with ⟨_, _⟩
  rcases p with ⟨_, _⟩; rcases f with ⟨_, _⟩
  simp only [Bound, Counter]
  omega

theorem checked_increment {before after : U32}
    (called : U32.checked_add before 1#u32 = some after) : after.val = before.val+1 := by
  have specification := U32.checked_add_bv_spec before 1#u32
  rw [called] at specification
  simpa only [show (1#u32).val = 1 from rfl] using specification.2.1

theorem charge_bound {before after : Meter} {returned : core.result.Result Unit GeometryRefusal}
    (called : Meter.charge before = ok (returned, after)) : Bound before after 1 0 0 0 := by
  by_cases empty : before.remaining = 0#u32
  · simp only [Meter.charge, if_pos empty, Result.ok.injEq, Prod.mk.injEq] at called
    rcases called with ⟨_, same⟩
    cases same
    exact reflexive _ _ _ _ _
  · obtain ⟨remaining, remainingCall, remainingValue⟩ := spec_imp_exists
      (U32.sub_spec (x := before.remaining) (y := 1#u32) (by scalar_tac))
    cases batchesCall : U32.checked_add before.statistics.batches 1#u32 with
    | none =>
      simp [Meter.charge, empty, batchesCall, fixed.checked, lift,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        GeometryRefusal.Insts.CoreConvertFromCapacity.from] at called
      rcases called with ⟨_, same⟩
      cases same
      exact reflexive _ _ _ _ _
    | some batches =>
      have batchesValue := checked_increment batchesCall
      simp [Meter.charge, empty, batchesCall, remainingCall, fixed.checked, lift,
        core.result.Result.Insts.CoreOpsTry.branch] at called
      rcases called with ⟨_, same⟩
      cases same
      simp only [Bound, Counter]
      scalar_tac

theorem observed_bound {before after : Meter} {returned : core.result.Result Unit GeometryRefusal}
    (cancelled : Bool) (called : Meter.observed before cancelled = ok (returned, after)) :
    Bound before after 1 0 0 0 := by
  cases cancelled with
  | false => exact charge_bound called
  | true =>
    simp only [Meter.observed, if_true, Result.ok.injEq, Prod.mk.injEq] at called
    rcases called with ⟨_, same⟩
    cases same
    exact reflexive _ _ _ _ _

theorem phase_bound {before after : Meter} {returned : core.result.Result Unit GeometryRefusal}
    (called : Meter.phase before = ok (returned, after)) : Bound before after 0 0 0 1 := by
  cases phaseCall : U32.checked_add before.statistics.phase_calls 1#u32 with
  | none =>
    simp [Meter.phase, phaseCall, fixed.checked, lift,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from] at called
    rcases called with ⟨_, same⟩
    cases same
    exact reflexive _ _ _ _ _
  | some phases =>
    have value := checked_increment phaseCall
    simp [Meter.phase, phaseCall, fixed.checked, lift,
      core.result.Result.Insts.CoreOpsTry.branch] at called
    rcases called with ⟨_, same⟩
    cases same
    simp only [Bound, Counter]
    omega

theorem point_bound {before after : Meter} {returned : core.result.Result Unit GeometryRefusal}
    (called : Meter.point before = ok (returned, after)) : Bound before after 1 0 1 0 := by
  simp only [Meter.point] at called
  obtain ⟨pair, charged, tail⟩ := Flow.bind_success called
  rcases pair with ⟨result, chargedMeter⟩
  have first := charge_bound charged
  cases result with
  | Err failure =>
    change (ok (.Err failure, chargedMeter) : Result (core.result.Result Unit GeometryRefusal × Meter)) = ok (returned, after) at tail
    have same : chargedMeter = after := congrArg (fun pair => pair.2) (Result.ok.inj tail)
    rw [← same]
    exact weaken first (by decide) (by decide) (by decide) (by decide)
  | Ok unitValue =>
    cases pointCall : U32.checked_add chargedMeter.statistics.point_bundles 1#u32 with
    | none =>
      simp [pointCall, fixed.checked, lift,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        GeometryRefusal.Insts.CoreConvertFromCapacity.from] at tail
      rcases tail with ⟨_, same⟩
      cases same
      exact weaken first (by decide) (by decide) (by decide) (by decide)
    | some points =>
      have value := checked_increment pointCall
      simp [pointCall, fixed.checked, lift,
        core.result.Result.Insts.CoreOpsTry.branch] at tail
      rcases tail with ⟨_, same⟩
      cases same
      have update : Bound chargedMeter
          { chargedMeter with statistics := { chargedMeter.statistics with point_bundles := points } }
          0 0 1 0 := by simp only [Bound, Counter]; omega
      exact transitive first update

theorem node_bound {before after : Meter} {returned : core.result.Result Unit GeometryRefusal}
    (cancelled : Bool) (called : Meter.node before cancelled = ok (returned, after)) :
    Bound before after 1 1 0 0 := by
  simp only [Meter.node] at called
  obtain ⟨pair, observed, tail⟩ := Flow.bind_success called
  rcases pair with ⟨result, observedMeter⟩
  have first := observed_bound cancelled observed
  cases result with
  | Err failure =>
    change (ok (.Err failure, observedMeter) : Result (core.result.Result Unit GeometryRefusal × Meter)) = ok (returned, after) at tail
    have same : observedMeter = after := congrArg (fun pair => pair.2) (Result.ok.inj tail)
    rw [← same]
    exact weaken first (by decide) (by decide) (by decide) (by decide)
  | Ok unitValue =>
    cases nodeCall : U32.checked_add observedMeter.statistics.nodes 1#u32 with
    | none =>
      simp [nodeCall, fixed.checked, lift,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        GeometryRefusal.Insts.CoreConvertFromCapacity.from] at tail
      rcases tail with ⟨_, same⟩
      cases same
      exact weaken first (by decide) (by decide) (by decide) (by decide)
    | some nodes =>
      have value := checked_increment nodeCall
      simp [nodeCall, fixed.checked, lift,
        core.result.Result.Insts.CoreOpsTry.branch] at tail
      rcases tail with ⟨_, same⟩
      cases same
      have update : Bound observedMeter
          { observedMeter with statistics := { observedMeter.statistics with nodes } }
          0 1 0 0 := by simp only [Bound, Counter]; omega
      exact transitive first update

#print axioms charge_bound
#print axioms observed_bound
#print axioms transitive
#print axioms phase_bound
#print axioms point_bound
#print axioms node_bound

end Navier.FreeSurfaceGeometrySource.Accounting
