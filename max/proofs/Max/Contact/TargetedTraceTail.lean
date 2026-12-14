import Max.BackwardEuler.BoundaryReturnRegressions
import Mathlib.LinearAlgebra.Dual.Defs

/-! Targeted trace witnesses with original residual forcing. -/

namespace Max.TargetedTraceTail

set_option autoImplicit false

open LinearMap (BilinForm)
open LocalResidualTarget (HasTail remainder)
open PassiveFeedback (IsMetric)

variable {K X R Q Y : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Module K X] [AddCommGroup R] [Module K R]
  [AddCommGroup Q] [Module K Q] [AddCommGroup Y] [Module K Y]

/-- Trace equations are identities on the full original state space. -/
structure TraceEquations (D : X →ₗ[K] R) (T : X →ₗ[K] Y) (W : R →ₗ[K] Y)
    (trace : X →ₗ[K] Q) (back : Q →ₗ[K] Q) (inject : R →ₗ[K] Q) (measure : Q →ₗ[K] Y) :
    Prop where
  error : remainder D T W = measure.comp trace
  forcing : (LinearMap.id - back).comp trace = inject.comp D

variable {D : X →ₗ[K] R} {T : X →ₗ[K] Y} {W : R →ₗ[K] Y} {P : R →ₗ[K] R}
  {trace : X →ₗ[K] Q} {back : Q →ₗ[K] Q} {inject : R →ₗ[K] Q} {measure : Q →ₗ[K] Y}
  {B : BilinForm K R} {C : BilinForm K Y} {g : K}

/-- A trace adjoint supplies only the directions seen by the target. The return can have
lossless directions. -/
theorem of_adjoint (equations : TraceEquations D T W trace back inject measure)
    (hB : IsMetric B) (hC : IsMetric C) (support : W.comp P = W) (nonnegative : 0 ≤ g)
    (Z : Y →ₗ[K] Module.Dual K Q) (V : Y →ₗ[K] R)
    (traceAdjoint : ∀ y q, Z y (q - back q) = C y (measure q))
    (forcingAdjoint : ∀ y r, B (V y) r = Z y (inject r))
    (gram : ∀ y, B (V y) (V y) ≤ g * C y y) : HasTail B C D T P W g := by
  refine HasTail.of_dual hB hC support nonnegative V (fun y x => ?_) gram
  have forced := LinearMap.congr_fun equations.forcing x
  change trace x - back (trace x) = inject (D x) at forced
  rw [forcingAdjoint, ← forced]
  rw [traceAdjoint, equations.error, LinearMap.comp_apply]

/-- The forcing block comparison bounds the pulled-back adjoint without a bound on the
full return. It is evaluated on the original residual and on trace covectors. -/
theorem of_forcing_covariance [FiniteDimensional K R]
    (equations : TraceEquations D T W trace back inject measure)
    (hB : IsMetric B) (hC : IsMetric C) (support : W.comp P = W) (nonnegative : 0 ≤ g)
    (Z : Y →ₗ[K] Module.Dual K Q)
    (traceAdjoint : ∀ y q, Z y (q - back q) = C y (measure q))
    (covariance : BilinForm K (Module.Dual K Q))
    (block : ∀ r ℓ, 0 ≤ B r r + 2 * ℓ (inject r) + covariance ℓ ℓ)
    (budget : ∀ y, covariance (Z y) (Z y) ≤ g * C y y) : HasTail B C D T P W g := by
  have separated : B.Nondegenerate := by
    constructor <;> intro r zero <;> by_contra nz <;> exact (hB.pos r nz).ne' (zero r)
  let V := (B.toDual separated).symm.toLinearMap.comp ((LinearMap.dualMap inject).comp Z)
  have forcingAdjoint (y : Y) (r : R) : B (V y) r = Z y (inject r) := by
    simp [V]
  refine of_adjoint equations hB hC support nonnegative Z V traceAdjoint forcingAdjoint (fun y => ?_)
  have slack := block (-(V y)) (Z y)
  rw [BilinForm.neg_left, BilinForm.neg_right, neg_neg, map_neg, map_neg, ← forcingAdjoint] at slack
  linarith only [slack, budget y]

end Max.TargetedTraceTail

namespace Max.TargetedTraceTail.Controls

open LinearMap (BilinForm)
open BoundaryReturnRegressions (Plane first planeForm planeForm_apply unitForm unitForm_apply)
open PassiveFeedback (IsMetric)
open LocalResidualTarget (HasTail)

private def second : Plane →ₗ[ℚ] ℚ := LinearMap.snd ℚ ℚ ℚ
private def secondColumn : ℚ →ₗ[ℚ] Plane := LinearMap.inr ℚ ℚ ℚ
private def back : Plane →ₗ[ℚ] Plane := first.prod ((1 / 4 : ℚ) • second)
private def D : Plane →ₗ[ℚ] Plane := LinearMap.id - back
private def T : Plane →ₗ[ℚ] ℚ := (1 / 4 : ℚ) • second
private def V : ℚ →ₗ[ℚ] Plane := (1 / 3 : ℚ) • secondColumn

private theorem residual_metric : IsMetric planeForm := by
  refine ⟨⟨fun x y => by simp only [planeForm_apply]; ring⟩, fun x hx => ?_⟩
  have coordinate : x.1 ≠ 0 ∨ x.2 ≠ 0 := by
    by_contra! eq
    exact hx (Prod.ext eq.1 eq.2)
  rw [planeForm_apply]
  rcases coordinate with h | h
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h)

private theorem target_metric : IsMetric unitForm :=
  ⟨⟨mul_comm⟩, fun _ hx => mul_self_pos.mpr hx⟩

private def dual : ℚ →ₗ[ℚ] Module.Dual ℚ Plane :=
  LinearMap.comp (planeForm : Plane →ₗ[ℚ] Module.Dual ℚ Plane) V

private def dualCoordinates : Module.Dual ℚ Plane →ₗ[ℚ] Plane :=
  (Module.Dual.eval ℚ Plane (1, 0)).prod (Module.Dual.eval ℚ Plane (0, 1))

private def covariance : BilinForm ℚ (Module.Dual ℚ Plane) :=
  planeForm.compl₁₂ dualCoordinates dualCoordinates

private theorem forcing_block (r : Plane) (ℓ : Module.Dual ℚ Plane) :
    0 ≤ planeForm r r + 2 * ℓ ((LinearMap.id : Plane →ₗ[ℚ] Plane) r) + covariance ℓ ℓ := by
  have pairing : ℓ r = r.1 * ℓ (1, 0) + r.2 * ℓ (0, 1) := by
    calc
      ℓ r = ℓ (r.1 • ((1, 0) : Plane) + r.2 • ((0, 1) : Plane)) :=
        congrArg (fun z : Plane => ℓ z) (Prod.ext (by simp) (by simp))
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul]
  simp [covariance, dualCoordinates, pairing]
  nlinarith [sq_nonneg (r.1 + ℓ (1, 0)), sq_nonneg (r.2 + ℓ (0, 1))]

/-- The trace equation uses the singular defect `I - back`. The return and target are
jointly passive. -/
theorem singular_trace_passive (x : Plane) :
    planeForm (back x) (back x) + unitForm (T x) (T x) ≤ planeForm x x := by
  simp [back, T, first, second, smul_eq_mul]
  nlinarith [sq_nonneg x.2]

/-- The lossless first axis forbids full contraction. The second axis attains the
targeted squared gain on an original unit residual. -/
theorem singular_trace_exact :
    HasTail planeForm unitForm D T 0 0 (1 / 9) ∧
      (∀ g : ℚ, (∀ x, planeForm (back x) (back x) ≤ g * planeForm x x) → 1 ≤ g) ∧
      D (1, 0) = 0 ∧ T (1, 0) = 0 ∧ D (0, 4 / 3) = (0, 1) ∧ T (0, 4 / 3) = 1 / 3 := by
  have equations : TraceEquations D T 0 LinearMap.id back LinearMap.id T := by
    constructor <;> simp [LocalResidualTarget.remainder, D]
  refine ⟨of_forcing_covariance equations residual_metric target_metric (by simp) (by norm_num)
    dual (fun y q => ?_) covariance forcing_block (fun y => ?_), ?_, ?_, ?_, ?_, ?_⟩
  · simp [dual, V, back, T, first, second, secondColumn, smul_eq_mul]
    ring
  · simp [covariance, dualCoordinates, dual, V, secondColumn, smul_eq_mul]
    linarith
  · intro g bound
    simpa [back, first, second] using bound (1, 0)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Max.TargetedTraceTail.Controls

/-- info: 'Max.TargetedTraceTail.of_forcing_covariance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TargetedTraceTail.of_forcing_covariance
