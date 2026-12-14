import Navier.Semantics.FreeSurfacePositiveParametersRegressions

/-! Kernel axiom guards for the positive analytic lane and admitted specialization. -/

namespace Navier.Semantics.FreeSurfacePositiveParametersAudit

open FreeSurfacePhysical FreeSurfacePositiveParametersRegressions

example : (p : Parameters) → Positive p → PositivePoint := fun p positive => ⟨p, positive⟩
example : ∀ {p : Parameters}, InBox p → Positive p := @InBox.positive
example : FreeSurfaceHilbert.AdmittedPoint → PositivePoint := FreeSurfaceHilbert.toPositivePoint
example : ¬InBox waterPoint.1 := water_outside_native_box

/-- info: 'Navier.Semantics.FreeSurfacePhysical.InBox.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysical.InBox.positive

/-- info: 'Navier.Semantics.FreeSurfacePositiveParametersRegressions.water_outside_native_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePositiveParametersRegressions.water_outside_native_box

/-- info: 'Navier.Semantics.FreeSurfacePositiveParametersRegressions.water_physical_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePositiveParametersRegressions.water_physical_energy

/-- info: 'Navier.Semantics.FreeSurfacePositiveParametersRegressions.water_physical_traction_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePositiveParametersRegressions.water_physical_traction_work

/-- info: 'Navier.Semantics.FreeSurfacePositiveParametersRegressions.water_weighted_tail_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePositiveParametersRegressions.water_weighted_tail_factor

end Navier.Semantics.FreeSurfacePositiveParametersAudit
