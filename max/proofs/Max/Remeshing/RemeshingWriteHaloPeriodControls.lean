import Max.Remeshing.RemeshingWriteHaloPeriod

/-! # Exact controls for free and forced harmonic periods

These finite rational row problems use the mass `3 x² + 2 y²` and period `y`.
-/

namespace Max.RemeshingWriteHaloPeriod.Controls

open LinearMap (BilinForm)
open Module (Dual)
open PassiveFeedback (IsMetric productForm)
open RemeshingJointCopy (leastLift)

set_option autoImplicit false

private abbrev Plane := ℚ × ℚ
private def scalar : BilinForm ℚ ℚ := LinearMap.mul ℚ ℚ
private def mass : BilinForm ℚ Plane := productForm ((3 : ℚ) • scalar) ((2 : ℚ) • scalar)

private theorem metric : IsMetric mass := by
  constructor
  · exact ⟨fun x y => by
      change 3 * (x.1 * y.1) + 2 * (x.2 * y.2) = 3 * (y.1 * x.1) + 2 * (y.2 * x.2)
      ring⟩
  · rintro ⟨x, y⟩ nonzero
    change 0 < 3 * (x * x) + 2 * (y * y)
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy => nonzero (Prod.ext hx hy)
      nlinarith only [sq_pos_of_ne_zero hy, sq_nonneg x]
    · nlinarith only [sq_pos_of_ne_zero hx, sq_nonneg y]

private def period : Dual ℚ Plane := LinearMap.snd ℚ ℚ ℚ
private def h : Plane := (0, 1)
private theorem harmonic : IsHarmonic mass period h := by
  refine ⟨rfl, fun g zero => ?_⟩
  change g.2 = 0 at zero
  change 3 * (0 * g.1) + 2 * (1 * g.2) = 0
  rw [zero]
  ring

private def rows : Dual ℚ Plane := LinearMap.fst ℚ ℚ ℚ + (2 : ℚ) • period

private theorem attainable (b : ℚ) : b ∈ LinearMap.range (zeroPeriodRows rows period) := by
  refine ⟨⟨(b, 0), rfl⟩, ?_⟩
  change b + 2 * 0 = b
  ring

private theorem compatible : LinearMap.range (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ≤ LinearMap.range rows := by
  rintro b _
  obtain ⟨g, trace⟩ := attainable b
  exact ⟨(g : Plane), trace⟩

private theorem zeroPeriod_value (r : LinearMap.range (zeroPeriodRows rows period)) :
    (zeroPeriodLift metric rows period r : Plane) = ((r : ℚ), 0) := by
  let g := zeroPeriodLift metric rows period r
  have gp : g.val.2 = 0 := LinearMap.mem_ker.mp g.property
  have copies : g.val.1 + 2 * g.val.2 = r := zeroPeriodLift_copies metric r
  exact Prod.ext (by linarith only [gp, copies]) gp

/-- Copying `x + 2y = 1` allows a free period. Its optimal value is three-sevenths
and its mass is three-sevenths. The period-zero solution has mass three. -/
theorem weighted_free_period :
    let v := leastLift metric rows LinearMap.id compatible 1
    v = (1 / 7, 3 / 7) ∧ period v = 3 / 7 ∧ mass v v = 3 / 7 ∧
      mass (1, 0) (1, 0) = 3 := by
  have solution : leastLift metric rows LinearMap.id compatible 1 = (1 / 7, 3 / 7) := by
    rw [leastLift_apply_of_free metric harmonic (attainable (rows h))]
    simp only [zeroPeriod_value]
    apply Prod.ext <;> norm_num [freeCoefficient, mass, scalar, h, rows, period,
      PassiveFeedback.productForm_apply]
  dsimp only
  rw [solution]
  norm_num [period, mass, scalar, PassiveFeedback.productForm_apply]

private def both : Plane →ₗ[ℚ] Plane := LinearMap.id
private def diagonal : ℚ →ₗ[ℚ] Plane := LinearMap.id.prod LinearMap.id
private theorem both_compatible : LinearMap.range diagonal ≤ LinearMap.range both :=
  fun x _ => ⟨x, rfl⟩

private theorem forced : both h ∉ LinearMap.range (zeroPeriodRows both period) := by
  rintro ⟨g, trace⟩
  have zero : period g = 0 := LinearMap.mem_ker.mp g.property
  change (g : Plane) = h at trace
  rw [trace, harmonic.normalized] at zero
  exact one_ne_zero zero

/-- Copying both coordinates to one forces period one. The harmonic cost is two
and the residual copied first coordinate costs another three. -/
theorem weighted_forced_period :
    let v := leastLift metric both diagonal both_compatible 1
    (∃! t, ∃ z : Plane, both z = (1, 1) ∧ period z = t) ∧
      period v = 1 ∧ mass h h = 2 ∧ mass v v = 5 := by
  have feasible := (prescribed_feasible_iff (J := both) harmonic.normalized (diagonal 1) 1).mp
    ⟨(1, 1), rfl, rfl⟩
  have fixed := leastLift_apply_of_forced metric harmonic forced diagonal both_compatible 1 1 feasible
  have rowsAtOne := (prescribedLift_rows metric harmonic.normalized feasible).1
  have value : leastLift metric both diagonal both_compatible 1 = (1, 1) := fixed.trans rowsAtOne
  refine ⟨forced_period_unique harmonic.normalized forced ⟨(1, 1), rfl⟩, ?_⟩
  rw [value]
  norm_num [period, mass, scalar, h, PassiveFeedback.productForm_apply]

end Max.RemeshingWriteHaloPeriod.Controls

/-- info: 'Max.RemeshingWriteHaloPeriod.Controls.weighted_free_period' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHaloPeriod.Controls.weighted_free_period

/-- info: 'Max.RemeshingWriteHaloPeriod.Controls.weighted_forced_period' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHaloPeriod.Controls.weighted_forced_period
