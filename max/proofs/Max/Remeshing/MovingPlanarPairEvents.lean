import Max.Remeshing.MovingPlanarBoundary
import Max.Remeshing.MovingPlanarCountedEventCover

/-! Reconstruct the event predicates for a registered pair of nonincident edges. -/

namespace Max.MovingPlanar

open BranchHeatRootCover

set_option autoImplicit false

private def coord {F : Type*} (axis : Axis) (p : Point F) : F :=
  match axis with
  | .x => p.1
  | .y => p.2

private def boxPoly (axis : Axis) (a b p : Trajectory) : Quadratic :=
  let u := coord axis p.initial - coord axis a.initial
  let v := coord axis p.initial - coord axis b.initial
  let du := coord axis p.velocity - coord axis a.velocity
  let dv := coord axis p.velocity - coord axis b.velocity
  ⟨u * v, du * v + u * dv, du * dv⟩

private theorem boxPoly_eval (axis : Axis) (a b p : Trajectory) (t : ℝ) :
    (boxPoly axis a b p).eval t =
      (coord axis (p.position t) - coord axis (a.position t)) *
        (coord axis (p.position t) - coord axis (b.position t)) := by
  cases axis <;>
    simp [boxPoly, coord, Trajectory.velocity, Trajectory.position, segmentPoint, Quadratic.eval] <;>
    ring

private structure EndpointTest where
  start : Trajectory
  finish : Trajectory
  point : Trajectory

private def EndpointTest.poly (test : EndpointTest) (component : Fin 3) : Quadratic :=
  ![orientPoly test.start test.finish test.point,
    boxPoly .x test.start test.finish test.point,
    boxPoly .y test.start test.finish test.point] component

private def endpointTests (a b c d : Trajectory) : Fin 4 → EndpointTest :=
  ![⟨a, b, c⟩, ⟨a, b, d⟩, ⟨c, d, a⟩, ⟨c, d, b⟩]

/-- The endpoint order is C, D, A, B. Each contributes orientation, x and y box products. -/
def nonincidentContactColumns (a b c d : Trajectory) : Columns 12 := fun i =>
  let (test, component) := finProdFinEquiv.symm i
  ((endpointTests a b c d test).poly component).toPolynomial

private def testSign (signs : Fin 12 → SignType) (test : Fin 4) (component : Fin 3) : SignType :=
  signs (finProdFinEquiv (test, component))

private def opposite (a b : SignType) : Prop :=
  a = -1 ∧ b = 1 ∨ a = 1 ∧ b = -1

private instance (a b : SignType) : Decidable (opposite a b) := by
  unfold opposite
  infer_instance

private theorem opposite_signs (a b : ℝ) :
    opposite (SignType.sign a) (SignType.sign b) ↔ a * b < 0 := by
  rw [opposite, sign_eq_neg_one_iff, sign_eq_one_iff, sign_eq_one_iff, sign_eq_neg_one_iff,
    mul_neg_iff]
  tauto

private def endpointTouches (signs : Fin 12 → SignType) (test : Fin 4) : Prop :=
  testSign signs test 0 = 0 ∧ testSign signs test 1 ≤ 0 ∧ testSign signs test 2 ≤ 0

private instance (signs : Fin 12 → SignType) (test : Fin 4) :
    Decidable (endpointTouches signs test) := by
  unfold endpointTouches
  infer_instance

private def avoidsContact (signs : Fin 12 → SignType) : Bool :=
  decide (¬ ((opposite (testSign signs 0 0) (testSign signs 1 0) ∧
    opposite (testSign signs 2 0) (testSign signs 3 0)) ∨
    endpointTouches signs 0 ∨ endpointTouches signs 1 ∨
    endpointTouches signs 2 ∨ endpointTouches signs 3))

private theorem testSign_at (a b c d : Trajectory) (t : ℝ) (test : Fin 4) (component : Fin 3) :
    testSign (signsAt (nonincidentContactColumns a b c d) t) test component =
      SignType.sign (((endpointTests a b c d test).poly component).eval t) := by
  simp [testSign, signsAt, nonincidentContactColumns, Quadratic.realEval_toPolynomial]

private theorem endpointTouches_at (a b c d : Trajectory) (t : ℝ) (test : Fin 4) :
    endpointTouches (signsAt (nonincidentContactColumns a b c d) t) test ↔
      let row := endpointTests a b c d test
      EndpointContact (row.start.position t) (row.finish.position t) (row.point.position t) := by
  simp [endpointTouches, testSign_at, EndpointTest.poly, orientPoly_eval, boxPoly_eval, coord,
    EndpointContact, InCoordinateBox]

private theorem avoidsContact_correct (a b c d : Trajectory) (t : ℝ) :
    avoidsContact (signsAt (nonincidentContactColumns a b c d) t) = true ↔
      ¬ Intersect (a.position t) (b.position t) (c.position t) (d.position t) := by
  rw [intersect_iff_closedContact]
  simp [avoidsContact, endpointTouches_at, testSign_at, endpointTests, EndpointTest.poly,
    orientPoly_eval, opposite_signs, ClosedContact, ProperCross]
  simp only [← not_lt]
  tauto

/-- Decide disjointness on `[0, 1]`. Isolators must cover all real roots of the
nonzero contact columns and both step guards, including roots outside the step.
`some false` detects contact. Invalid evidence or an incident pair returns `none`. -/
def checkNonincidentPairEvents {V : Type*} [DecidableEq V] {n : ℕ} (motion : V → Trajectory)
    (a b : V × V) (records : Fin n → Isolator (12 + 2)) : Option Bool :=
  if Nonincident a b then
    checkCountedUnitStep (nonincidentContactColumns
      (motion a.1) (motion a.2) (motion b.1) (motion b.2)) records avoidsContact
  else none

theorem checkNonincidentPairEvents_correct {V : Type*} [DecidableEq V] {n : ℕ}
    (motion : V → Trajectory) (a b : V × V) (records : Fin n → Isolator (12 + 2))
    {result : Bool} (checked : checkNonincidentPairEvents motion a b records = some result) :
    result = true ↔ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → PairGood motion a b t := by
  unfold checkNonincidentPairEvents at checked
  split at checked
  next separate =>
    rw [checkCountedUnitStep_correct _ _ _ checked]
    simp only [avoidsContact_correct, separate.pairGood_iff]
  next => simp at checked

end Max.MovingPlanar
