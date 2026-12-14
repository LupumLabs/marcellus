import Navier.Endpoint.Reference

/-! Exact exposures preserve the stored-word generator and its orientation. -/

namespace Navier.Endpoint

open scoped NNReal

noncomputable section

def Ring.exposure (ring : Ring) (duration : ℝ≥0) : Transport.Exposure :=
  Transport.Exposure.ofRates
    (.mk (decode ring.right.val) (by exact_mod_cast decode_nonneg ring.right.val))
    (.mk (decode ring.left.val) (by exact_mod_cast decode_nonneg ring.left.val)) duration

theorem Ring.exposure_exponent (ring : Ring) (duration : ℝ≥0) :
    (ring.exposure duration).exponent ring.cells = (duration : ℝ) • ring.generator := by
  ext q i
  change (ring.exposure duration).exponent ring.cells q i = (duration : ℝ) * ring.generator q i
  simp only [Transport.Exposure.exponent_apply, Ring.generator_apply, exposure,
    Transport.Exposure.ofRates, NNReal.coe_mul, NNReal.coe_mk, Ring.outgoing, Rat.cast_add]
  ring

theorem Ring.endpoint_eq_flow (ring : Ring) (duration : ℝ≥0) (q : State ring) :
    ring.endpoint duration q = (ring.exposure duration).flow ring.cells q := by
  rw [Transport.Exposure.flow, ring.exposure_exponent]
  rfl

theorem Ring.exposure_add (ring : Ring) (first second : ℝ≥0) :
    ring.exposure (first + second) = (ring.exposure first).add (ring.exposure second) := by
  unfold exposure Transport.Exposure.ofRates Transport.Exposure.add
  congr 1 <;> exact add_mul _ _ _

theorem Ring.equal_exposures {first second : Ring} (cells : first.cells = second.cells)
    (firstDuration secondDuration : ℝ≥0)
    (same : first.exposure firstDuration = second.exposure secondDuration)
    (q : Fin first.cells → ℝ) :
    first.endpoint firstDuration q =
      fun i => second.endpoint secondDuration (fun j => q (Fin.cast cells.symm j)) (Fin.cast cells i) := by
  cases first with
  | mk n minimum maximum right left =>
    cases second with
    | mk m minimum' maximum' right' left' =>
      dsimp at cells
      subst m
      simp only [Fin.cast_eq_self]
      rw [Ring.endpoint_eq_flow, Ring.endpoint_eq_flow, same]

end
end Navier.Endpoint

/-- info: 'Navier.Endpoint.Ring.exposure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.exposure


/-- info: 'Navier.Endpoint.Ring.exposure_exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.exposure_exponent


/-- info: 'Navier.Endpoint.Ring.endpoint_eq_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.endpoint_eq_flow


/-- info: 'Navier.Endpoint.Ring.exposure_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.exposure_add


/-- info: 'Navier.Endpoint.Ring.equal_exposures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.equal_exposures
