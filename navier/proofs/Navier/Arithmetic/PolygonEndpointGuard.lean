import Navier.Arithmetic.AffineGuard
import Navier.Endpoint.PolygonGuard

/-! The actual endpoint pair uses one radius and preserves short-circuit order. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory
open Navier.SourceProofs.Arithmetic.Signed
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.AffineGuard
open reference.transport.periodic.audit.polygon
open scoped NNReal

namespace Navier.SourceProofs.Arithmetic.PolygonEndpointGuard

private theorem zero_valid : MagnitudeValid binary64.Finite.ZERO.magnitude := by
  norm_num [MagnitudeValid, binary64.Finite.ZERO]

private theorem zero_duration : durationValue binary64.Finite.ZERO.magnitude = 0 := by
  simp only [durationValue, scaledMagnitude, binary64.Finite.ZERO]
  norm_num

private theorem point_success (value threshold : binary64.Finite)
    (radius : reference.Register 132#usize) (value_valid : MagnitudeValid value.magnitude)
    (threshold_valid : MagnitudeValid threshold.magnitude) :
    ∃ decision, reference.transport.periodic.audit.affine.time.guard.below value
        binary64.Finite.ZERO binary64.Finite.ZERO.magnitude radius threshold = ok (.Ok decision) ∧
      (decision = true ↔ finiteValue value + radiusValue radius < finiteValue threshold) := by
  obtain ⟨decision, called, sound⟩ := below_scalar value binary64.Finite.ZERO threshold
    binary64.Finite.ZERO.magnitude radius value_valid zero_valid threshold_valid zero_valid
  exact ⟨decision, called, by simpa only [zero_duration, zero_mul, add_zero] using sound⟩

theorem first_error (first last threshold : binary64.Finite) (radius : reference.Register 132#usize)
    (error : reference.signed.Capacity)
    (called : reference.transport.periodic.audit.affine.time.guard.below first
      binary64.Finite.ZERO binary64.Finite.ZERO.magnitude radius threshold = ok (.Err error)) :
    endpoints_below first last radius threshold = ok (.Err error) := by
  simp! only [endpoints_below, binary64.Finite.impl.magnitude, called, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame, core.convert.FromSame.from]

theorem first_false (first last threshold : binary64.Finite) (radius : reference.Register 132#usize)
    (called : reference.transport.periodic.audit.affine.time.guard.below first
      binary64.Finite.ZERO binary64.Finite.ZERO.magnitude radius threshold = ok (.Ok false)) :
    endpoints_below first last radius threshold = ok (.Ok false) := by
  simp! only [endpoints_below, binary64.Finite.impl.magnitude, called, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, Bool.false_eq_true, ↓reduceIte]

theorem first_true (first last threshold : binary64.Finite) (radius : reference.Register 132#usize)
    (called : reference.transport.periodic.audit.affine.time.guard.below first
      binary64.Finite.ZERO binary64.Finite.ZERO.magnitude radius threshold = ok (.Ok true)) :
    endpoints_below first last radius threshold =
      reference.transport.periodic.audit.affine.time.guard.below last
        binary64.Finite.ZERO binary64.Finite.ZERO.magnitude radius threshold := by
  simp! only [endpoints_below, binary64.Finite.impl.magnitude, called, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, ↓reduceIte]

theorem endpoints_success (first last threshold : binary64.Finite)
    (radius : reference.Register 132#usize) (first_valid : MagnitudeValid first.magnitude)
    (last_valid : MagnitudeValid last.magnitude) (threshold_valid : MagnitudeValid threshold.magnitude) :
    ∃ decision, endpoints_below first last radius threshold = ok (.Ok decision) ∧
      (decision = true ↔ max (finiteValue first) (finiteValue last) + radiusValue radius <
        finiteValue threshold) := by
  have maximum : max (finiteValue first) (finiteValue last) + radiusValue radius < finiteValue threshold ↔
      finiteValue first + radiusValue radius < finiteValue threshold ∧
      finiteValue last + radiusValue radius < finiteValue threshold := by
    rw [← max_add_add_right, max_lt_iff]
  obtain ⟨decision, called, sound⟩ := point_success first threshold radius first_valid threshold_valid
  cases decision with
  | false =>
    refine ⟨false, first_false first last threshold radius called, ?_⟩
    simp only [Bool.false_eq_true, false_iff, maximum]
    intro separated
    have impossible := sound.mpr separated.1
    cases impossible
  | true =>
    obtain ⟨last_decision, last_called, last_sound⟩ := point_success last threshold radius
      last_valid threshold_valid
    refine ⟨last_decision, (first_true first last threshold radius called).trans last_called, ?_⟩
    rw [maximum]
    constructor
    · intro accepted
      exact ⟨sound.mp rfl, last_sound.mp accepted⟩
    · intro separated
      exact last_sound.mpr separated.2

theorem endpoints_spec (first last threshold : binary64.Finite)
    (radius : reference.Register 132#usize) (first_valid : MagnitudeValid first.magnitude)
    (last_valid : MagnitudeValid last.magnitude) (threshold_valid : MagnitudeValid threshold.magnitude) :
    endpoints_below first last radius threshold ⦃ returned =>
      ∃ decision, returned = .Ok decision ∧
        (decision = true ↔ max (finiteValue first) (finiteValue last) + radiusValue radius <
          finiteValue threshold) ⦄ := by
  obtain ⟨decision, called, sound⟩ := endpoints_success first last threshold radius
    first_valid last_valid threshold_valid
  rw [called]
  exact ⟨decision, rfl, sound⟩

theorem endpoints_true_iff (first last threshold : binary64.Finite)
    (radius : reference.Register 132#usize) (first_valid : MagnitudeValid first.magnitude)
    (last_valid : MagnitudeValid last.magnitude) (threshold_valid : MagnitudeValid threshold.magnitude) :
    endpoints_below first last radius threshold = ok (.Ok true) ↔
      max (finiteValue first) (finiteValue last) + radiusValue radius < finiteValue threshold := by
  obtain ⟨decision, called, sound⟩ := endpoints_success first last threshold radius
    first_valid last_valid threshold_valid
  simpa only [called, Result.ok.injEq, core.result.Result.Ok.injEq] using sound

theorem endpoints_false_iff (first last threshold : binary64.Finite)
    (radius : reference.Register 132#usize) (first_valid : MagnitudeValid first.magnitude)
    (last_valid : MagnitudeValid last.magnitude) (threshold_valid : MagnitudeValid threshold.magnitude) :
    endpoints_below first last radius threshold = ok (.Ok false) ↔
      finiteValue threshold ≤ max (finiteValue first) (finiteValue last) + radiusValue radius := by
  obtain ⟨decision, called, sound⟩ := endpoints_success first last threshold radius
    first_valid last_valid threshold_valid
  have complement : decision = false ↔ ¬decision = true := by cases decision <;> decide
  simp only [called, Result.ok.injEq, core.result.Result.Ok.injEq, complement, sound, not_lt]

theorem equality_false (first last threshold : binary64.Finite)
    (radius : reference.Register 132#usize) (first_valid : MagnitudeValid first.magnitude)
    (last_valid : MagnitudeValid last.magnitude) (threshold_valid : MagnitudeValid threshold.magnitude)
    (contact : max (finiteValue first) (finiteValue last) + radiusValue radius = finiteValue threshold) :
    endpoints_below first last radius threshold = ok (.Ok false) :=
  (endpoints_false_iff first last threshold radius first_valid last_valid threshold_valid).mpr contact.symm.le

theorem admitted_no_capacity (first last threshold : binary64.Finite)
    (radius : reference.Register 132#usize) (first_valid : MagnitudeValid first.magnitude)
    (last_valid : MagnitudeValid last.magnitude) (threshold_valid : MagnitudeValid threshold.magnitude)
    (error : reference.signed.Capacity) :
    endpoints_below first last radius threshold ≠ ok (.Err error) := by
  obtain ⟨decision, called, _⟩ := endpoints_success first last threshold radius
    first_valid last_valid threshold_valid
  simp only [called, ne_eq, Result.ok.injEq, reduceCtorEq, not_false_eq_true]

theorem cell_guarded_cons_of_success (first last threshold : binary64.Finite)
    (radius : reference.Register 132#usize) (first_valid : MagnitudeValid first.magnitude)
    (last_valid : MagnitudeValid last.magnitude) (threshold_valid : MagnitudeValid threshold.magnitude)
    (ring : Navier.Endpoint.Ring) (start middle finish : Navier.Endpoint.State ring)
    (duration : ℝ≥0) (positive : 0 < (duration : ℝ))
    (rest : Navier.Endpoint.PolygonChain ring middle finish) (cell : Fin ring.cells) (inherited : ℝ≥0)
    (first_matches : finiteValue first = start cell) (last_matches : finiteValue last = middle cell)
    (radius_matches : radiusValue radius =
      ((inherited + Navier.Endpoint.PolygonChain.slabCharge ring start middle duration : ℝ≥0) : ℝ))
    (remaining : rest.CellGuarded cell
      (inherited + Navier.Endpoint.PolygonChain.slabCharge ring start middle duration) (finiteValue threshold))
    (called : endpoints_below first last radius threshold = ok (.Ok true)) :
    (Navier.Endpoint.PolygonChain.cons duration positive rest : Navier.Endpoint.PolygonChain ring start finish).CellGuarded
      cell inherited (finiteValue threshold) := by
  apply (Navier.Endpoint.PolygonChain.cellGuarded_cons duration positive rest cell inherited
    (finiteValue threshold)).mpr
  refine ⟨?_, remaining⟩
  have separated := (endpoints_true_iff first last threshold radius first_valid last_valid threshold_valid).mp called
  simpa only [first_matches, last_matches, radius_matches] using separated

end Navier.SourceProofs.Arithmetic.PolygonEndpointGuard

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonEndpointGuard.first_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonEndpointGuard.first_error

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonEndpointGuard.first_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonEndpointGuard.first_false

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonEndpointGuard.first_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonEndpointGuard.first_true

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonEndpointGuard.endpoints_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonEndpointGuard.endpoints_success

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonEndpointGuard.endpoints_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonEndpointGuard.endpoints_spec

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonEndpointGuard.endpoints_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonEndpointGuard.endpoints_true_iff

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonEndpointGuard.endpoints_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonEndpointGuard.endpoints_false_iff

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonEndpointGuard.equality_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonEndpointGuard.equality_false

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonEndpointGuard.admitted_no_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonEndpointGuard.admitted_no_capacity

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonEndpointGuard.cell_guarded_cons_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonEndpointGuard.cell_guarded_cons_of_success
