import Navier.Endpoint.Trace

/-! Ordered flow and deposition resets evolve the reference alongside the numerical field. -/

namespace Navier.Endpoint

open scoped NNReal

noncomputable section

inductive Action (ring : Ring) where
  | delay (duration : ℝ≥0)
  | release (amounts : State ring)
  | unchanged

def Action.apply {ring : Ring} : Action ring → State ring → State ring
  | .delay duration, field => ring.endpoint duration field
  | .release amounts, field => field + amounts
  | .unchanged, field => field

theorem Action.contracts {ring : Ring} (action : Action ring) (first second : State ring) :
    distance (action.apply first) (action.apply second) ≤ distance first second := by
  cases action with
  | delay duration => exact ring.endpoint_contracts duration duration.property first second
  | release amounts => simp only [apply, distance, Pi.add_apply, add_sub_add_right_eq_sub, le_refl]
  | unchanged => exact le_rfl

structure Transition {ring : Ring} (source target : State ring) where
  action : Action ring
  radius : ℝ≥0
  within : distance target (action.apply source) ≤ radius

inductive Evolution (ring : Ring) : State ring → State ring → Type where
  | nil (source : State ring) : Evolution ring source source
  | cons {source middle target : State ring} (first : Transition source middle)
      (rest : Evolution ring middle target) : Evolution ring source target

def Evolution.reference {ring : Ring} {source target : State ring} :
    Evolution ring source target → State ring → State ring
  | .nil _, field => field
  | .cons first rest, field => rest.reference (first.action.apply field)

def Evolution.radius {ring : Ring} {source target : State ring} : Evolution ring source target → ℝ≥0
  | .nil _ => 0
  | .cons first rest => first.radius + rest.radius

theorem Evolution.propagates {ring : Ring} {source target : State ring}
    (history : Evolution ring source target) (reference : State ring) (initial : ℝ≥0)
    (prior : distance source reference ≤ initial) :
    distance target (history.reference reference) ≤ initial + history.radius := by
  induction history generalizing reference initial with
  | nil => simpa only [Evolution.reference, radius, NNReal.coe_zero, add_zero] using prior
  | @cons source middle target first rest ih =>
    have localBound : distance middle (first.action.apply reference) ≤ (initial + first.radius : ℝ≥0) := by
      have triangle := distance_triangle middle (first.action.apply source) (first.action.apply reference)
      have propagated := first.action.contracts source reference
      have bound := first.within
      simp only [NNReal.coe_add]
      linarith
    have result := ih (first.action.apply reference) (initial + first.radius) localBound
    simpa only [Evolution.reference, radius, NNReal.coe_add, add_assoc] using result

def Evolution.append {ring : Ring} {source middle target : State ring}
    (first : Evolution ring source middle) (rest : Evolution ring middle target) : Evolution ring source target :=
  match first with
  | .nil _ => rest
  | .cons step next => .cons step (next.append rest)

theorem Evolution.append_reference {ring : Ring} {source middle target : State ring}
    (first : Evolution ring source middle) (rest : Evolution ring middle target) (field : State ring) :
    (first.append rest).reference field = rest.reference (first.reference field) := by
  induction first generalizing field with
  | nil => rfl
  | cons step next ih => exact ih rest _

theorem Evolution.append_radius {ring : Ring} {source middle target : State ring}
    (first : Evolution ring source middle) (rest : Evolution ring middle target) :
    (first.append rest).radius = first.radius + rest.radius := by
  induction first with
  | nil => simp only [append, radius, zero_add]
  | cons step next ih => simp only [append, radius, ih, add_assoc]

end
end Navier.Endpoint

/-- info: 'Navier.Endpoint.Action.contracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Action.contracts

/-- info: 'Navier.Endpoint.Evolution.propagates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Evolution.propagates

/-- info: 'Navier.Endpoint.Evolution.append_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Evolution.append_reference

/-- info: 'Navier.Endpoint.Evolution.append_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Evolution.append_radius
