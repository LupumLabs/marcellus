import Navier.Endpoint.Stability

/-! Finite error bounds evolve a separate reference state through the same durations. -/

namespace Navier.Endpoint

open scoped NNReal

noncomputable section

structure Step {ring : Ring} (source target : State ring) where
  duration : ℝ≥0
  radius : ℝ≥0
  within : distance target (ring.endpoint duration source) ≤ radius

inductive Trace (ring : Ring) : State ring → State ring → Type where
  | nil (source : State ring) : Trace ring source source
  | cons {source middle target : State ring} (first : Step source middle)
      (rest : Trace ring middle target) : Trace ring source target

def Trace.elapsed {ring : Ring} {source target : State ring} : Trace ring source target → ℝ≥0
  | .nil _ => 0
  | .cons first rest => first.duration + rest.elapsed

def Trace.radius {ring : Ring} {source target : State ring} : Trace ring source target → ℝ≥0
  | .nil _ => 0
  | .cons first rest => first.radius + rest.radius

def Trace.append {ring : Ring} {source middle target : State ring}
    (first : Trace ring source middle) (rest : Trace ring middle target) : Trace ring source target :=
  match first with
  | .nil _ => rest
  | .cons step next => .cons step (next.append rest)

theorem Trace.append_elapsed {ring : Ring} {source middle target : State ring}
    (first : Trace ring source middle) (rest : Trace ring middle target) :
    (first.append rest).elapsed = first.elapsed + rest.elapsed := by
  induction first with
  | nil => simp [append, elapsed]
  | cons step next ih => simp only [append, elapsed, ih, add_assoc]

theorem Trace.append_radius {ring : Ring} {source middle target : State ring}
    (first : Trace ring source middle) (rest : Trace ring middle target) :
    (first.append rest).radius = first.radius + rest.radius := by
  induction first with
  | nil => simp [append, radius]
  | cons step next ih => simp only [append, radius, ih, add_assoc]

theorem Trace.error {ring : Ring} {source target : State ring} (trace : Trace ring source target) :
    distance target (ring.endpoint trace.elapsed source) ≤ trace.radius := by
  induction trace with
  | nil => simp [elapsed, radius, ring.endpoint_zero, distance]
  | @cons source middle target first rest ih =>
    have bound := ring.endpoint_error rest.elapsed rest.elapsed.property
      middle (ring.endpoint first.duration source) target rest.radius first.radius ih first.within
    simpa only [elapsed, radius, NNReal.coe_add, ring.endpoint_add, add_comm] using bound

theorem Trace.propagates {ring : Ring} {source target : State ring} (trace : Trace ring source target)
    (reference : State ring) (initialRadius : ℝ≥0) (prior : distance source reference ≤ initialRadius) :
    distance target (ring.endpoint trace.elapsed reference) ≤ initialRadius + trace.radius := by
  have bound := ring.endpoint_error trace.elapsed trace.elapsed.property source reference target
    trace.radius initialRadius trace.error prior
  simpa only [add_comm] using bound

end
end Navier.Endpoint

/-- info: 'Navier.Endpoint.Trace.append_elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Trace.append_elapsed

/-- info: 'Navier.Endpoint.Trace.append_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Trace.append_radius

/-- info: 'Navier.Endpoint.Trace.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Trace.error

/-- info: 'Navier.Endpoint.Trace.propagates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Trace.propagates
