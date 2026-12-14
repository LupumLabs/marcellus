import Max.BackwardEuler.PassivePrincipalElimination
import Max.Contact.ResidualTarget
import Max.Contact.SingularElimination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Exact controls for compatibility, retained freedom, and original residual transport. -/

namespace Max.SingularElimination

set_option autoImplicit false

open LinearMap (BilinForm)

private abbrev ScalarElimination := Elimination ℚ ℚ ℚ ℚ ℚ
private abbrev coordinate := LinearMap.id (R := ℚ) (M := ℚ)

private def zeroPivotCompatibility : ScalarElimination where
  pivot := 0
  upper := coordinate
  lower := 0
  retained := 0
  lift := 0
  innerInverse := by simp

/-- The retained equation alone admits a state that violates the removed row. -/
theorem compatibility_row_required :
    let e := zeroPivotCompatibility
    (e.reduced (0, 0)).2 = (e.transport (1, 0)).2 ∧
      e.reduced (0, 0) ≠ e.transport (1, 0) ∧
      e.original (e.reconstruct (1, 0) (1, 0)) = (1, 0) := by
  norm_num [Elimination.reconstruct, zeroPivotCompatibility]

private def zeroPivotSeam : ScalarElimination where
  pivot := 0
  upper := 0
  lower := coordinate
  retained := 0
  lift := 0
  innerInverse := by simp

private def hiddenOne : LinearMap.ker zeroPivotSeam.pivot := ⟨1, by simp [zeroPivotSeam]⟩

/-- The remaining seam fixes a mode that was free in the removed equation. -/
theorem remaining_row_needs_hidden_mode :
    let e := zeroPivotSeam
    e.original (e.reconstruct (0, 1) (0, hiddenOne)) = (0, 1) ∧
      e.original (e.reconstruct (0, 1) (0, 0)) ≠ (0, 1) := by
  dsimp only
  simp only [Elimination.reconstruct_solves_iff]
  norm_num [zeroPivotSeam, hiddenOne, Elimination.reconstruct]

private def triangular (c : ℚ) : ScalarElimination where
  pivot := coordinate
  upper := 0
  lower := c • coordinate
  retained := coordinate
  lift := coordinate
  innerInverse := by simp

private theorem triangular_target_factor (c : ℚ) :
    (LinearMap.snd ℚ ℚ ℚ).comp (triangular c).reduced =
      (triangular c).reducedTarget coordinate coordinate := by
  apply LinearMap.ext
  intro x
  have zero : (x.2 : ℚ) = 0 := LinearMap.mem_ker.mp x.2.property
  change ((triangular c).reduced x).2 = _
  rw [Elimination.reduced_apply, Elimination.reducedTarget, LinearMap.coprod_apply]
  simp [triangular, zero]
  exact zero

/-- The original residual is fixed at `(1, 0)`. The reduced row receives `-c`
and the original target error includes the removed contribution `1`. -/
theorem removed_residual_reappears (c : ℚ) :
    let e := triangular c
    e.original (1, -c) = (1, 0) ∧ e.transport (1, 0) = (0, -c) ∧
      (coordinate.coprod coordinate) (1, -c) - (coordinate.coprod coordinate) 0 = 1 - c := by
  dsimp only
  have original : (triangular c).original (1, -c) = (1, 0) := by simp [triangular]
  have transported : (triangular c).transport (1, 0) = (0, -c) := by simp [triangular]
  have lifted := (triangular c).target_factor_lifts (triangular_target_factor c)
  have error := ResidualTarget.target_error_eq lifted (map_zero (triangular c).original) (1, -c)
  refine ⟨original, transported, error.trans ?_⟩
  rw [original, sub_zero]
  simp only [Elimination.liftTargetFactor, LinearMap.add_apply, LinearMap.coprod_apply,
    LinearMap.comp_apply, LinearMap.zero_apply, add_zero]
  rw [transported]
  simp [triangular, sub_eq_add_neg]

private def hiddenEquation : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ := (LinearMap.fst ℚ ℚ ℚ).prod 0

private theorem first_coordinate_factors :
    (LinearMap.fst ℚ ℚ ℚ).comp hiddenEquation = LinearMap.fst ℚ ℚ ℚ := by
  apply LinearMap.ext
  intro x
  rfl

/-- An exact factor evaluates on an incompatible load, which has no exact target value. -/
theorem factor_requires_compatibility :
    ¬ (∃! t : ℚ, ∃ z, hiddenEquation z = (1, 1) ∧ z.1 = t) := by
  intro claim
  obtain ⟨z, equation⟩ := (ResidualTarget.unique_target_iff_compatible first_coordinate_factors (1, 1)).mp claim
  have second := congrArg Prod.snd equation
  norm_num [hiddenEquation] at second

/-- A nonzero reported error can remain after the submitted state solves every equation. -/
theorem zero_residual_reported_error :
    hiddenEquation (1, 7) = (1, 0) ∧ (3 : ℚ) - (0 + (LinearMap.fst ℚ ℚ ℚ) (1, 0)) = 2 := by
  refine ⟨rfl, ?_⟩
  have error := ResidualTarget.reported_error_eq first_coordinate_factors
    (y := ((1, 0) : ℚ × ℚ)) (b := (1, 0)) rfl (1, 7) 0 3
  exact error.trans (by norm_num [hiddenEquation])

private abbrev first := LinearMap.fst ℚ ℚ ℚ
private abbrev second := LinearMap.snd ℚ ℚ ℚ

private def residualMetric : BilinForm ℚ (ℚ × ℚ) :=
  (2 : ℚ) • BilinForm.linMulLin first first + (3 : ℚ) • BilinForm.linMulLin second second

private def targetMetric : BilinForm ℚ ℚ := (6 : ℚ) • LinearMap.mul ℚ ℚ

private def weightedAdjoint : ℚ →ₗ[ℚ] ℚ × ℚ := ((3 : ℚ) • coordinate).prod 0

private theorem residualMetric_apply (x y : ℚ × ℚ) :
    residualMetric x y = 2 * (x.1 * y.1) + 3 * (x.2 * y.2) := rfl

private theorem targetMetric_apply (x y : ℚ) : targetMetric x y = 6 * (x * y) := rfl

/-- A scalar adjoint check in unequal metrics gives the exact squared gain three. -/
theorem weighted_gain :
    (∀ x, targetMetric (first x) (first x) ≤ (3 : ℚ) * residualMetric x x) ∧
      targetMetric (first (1, 0)) (first (1, 0)) = 3 * residualMetric (1, 0) (1, 0) := by
  have residual : residualMetric.IsPosSemidef := by
    refine ⟨⟨fun x y => ?_⟩, ⟨fun x => ?_⟩⟩
    · simp [residualMetric_apply, mul_comm]
    · rw [residualMetric_apply]
      nlinarith only [sq_nonneg x.1, sq_nonneg x.2]
  have target : targetMetric.IsPosSemidef := by
    refine ⟨⟨fun x y => ?_⟩, ⟨fun x => ?_⟩⟩
    · simp [targetMetric_apply, mul_comm]
    · rw [targetMetric_apply]
      nlinarith only [sq_nonneg x]
  have adjoint (z : ℚ) (x : ℚ × ℚ) : residualMetric (weightedAdjoint z) x = targetMetric z (first x) := by
    simp [residualMetric_apply, targetMetric_apply, weightedAdjoint]
    ring
  refine ⟨(ResidualTarget.energy_bound_iff_adjoint residualMetric targetMetric residual target
    first weightedAdjoint adjoint (by norm_num : (0 : ℚ) ≤ 3)).2 ?_, ?_⟩
  · intro z
    simp [residualMetric_apply, targetMetric_apply, weightedAdjoint]
    exact le_of_eq (by ring)
  · norm_num [residualMetric_apply, targetMetric_apply]

private def turnCos (t : ℚ) : ℚ := (1 - t ^ 2) / (1 + t ^ 2)
private def turnSin (t : ℚ) : ℚ := 2 * t / (1 + t ^ 2)

private def cycle (t : ℚ) : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ := second.prod (turnCos t • first)
private def leakage (t : ℚ) : ℚ × ℚ →ₗ[ℚ] ℚ := turnSin t • first
private def cycleDefect (t : ℚ) : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ := LinearMap.id - cycle t

private theorem cycle_probe (t : ℚ) : cycleDefect t (1, 1) = (0, 1 - turnCos t) := by
  simp [cycleDefect, cycle]

private theorem turn_relation (t : ℚ) : t * turnSin t = 1 - turnCos t := by
  have denominator : (1 + t ^ 2 : ℚ) ≠ 0 := by positivity
  unfold turnSin turnCos
  field_simp
  ring

/-- The two-channel cycle preserves joint energy and has identity diagonal defect blocks. -/
theorem passive_cycle_identity_diagonals (t : ℚ) :
    let metric := LinearMap.mul ℚ ℚ
    PassivePrincipalElimination.JointContractive metric metric metric (cycle t) (leakage t) ∧
      (∀ a, (cycleDefect t (a, 0)).1 = a) ∧ (∀ z, (cycleDefect t (0, z)).2 = z) := by
  dsimp only
  have circle : turnCos t ^ 2 + turnSin t ^ 2 = 1 := by
    have denominator : (1 + t ^ 2 : ℚ) ≠ 0 := by positivity
    unfold turnCos turnSin
    field_simp
    ring
  refine ⟨?_, fun a => by simp [cycleDefect, cycle], fun z => by simp [cycleDefect, cycle]⟩
  rintro ⟨a, z⟩
  apply le_of_eq
  change (z * z + (turnCos t * a) * (turnCos t * a)) + (turnSin t * a) * (turnSin t * a) = a * a + z * z
  calc
    _ = (turnCos t ^ 2 + turnSin t ^ 2) * (a * a) + z * z := by ring
    _ = _ := by rw [circle, one_mul]

/-- Even with identity diagonal blocks, a squared exterior gain must be at least `1 / t²`. -/
theorem passive_cycle_gain {t a : ℚ} (positive : 0 < t)
    (bound : (leakage t (1, 1)) ^ 2 ≤ a * ((cycleDefect t (1, 1)).1 ^ 2 + (cycleDefect t (1, 1)).2 ^ 2)) :
    1 ≤ a * t ^ 2 := by
  have output : 0 < turnSin t := by unfold turnSin; positivity
  rw [cycle_probe, ← turn_relation] at bound
  have squared : turnSin t ^ 2 ≤ turnSin t ^ 2 * (a * t ^ 2) := calc
    _ ≤ a * ((0 : ℚ) ^ 2 + (t * turnSin t) ^ 2) := by simpa [leakage] using bound
    _ = _ := by ring
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using squared) (pow_pos output 2)

private def principalFeedback : (ℚ × ℚ) × ℚ →ₗ[ℚ] (ℚ × ℚ) × ℚ :=
  ((first ∘ₗ LinearMap.fst ℚ (ℚ × ℚ) ℚ).prod (LinearMap.snd ℚ (ℚ × ℚ) ℚ)).prod 0

private def principalOutput : (ℚ × ℚ) × ℚ →ₗ[ℚ] ℚ := second ∘ₗ LinearMap.fst ℚ (ℚ × ℚ) ℚ

open PassivePrincipalElimination
open PassiveFeedback (IsMetric productForm)

/-- The first removed coordinate is hidden. The nonzero drive lifts into the second
removed coordinate and reaches the physical output with unit gain. -/
theorem passive_principal_singular_drive :
    let K := principalFeedback
    let G := principalOutput
    let Y := LinearMap.inr ℚ ℚ ℚ
    let metric := LinearMap.mul ℚ ℚ
    (∃ n ≠ 0, pivot K n = 0) ∧ drive K 1 ≠ 0 ∧ pivot K ∘ₗ Y = drive K ∧
      (∀ n, pivot K n = 0 → (K (n, 0)).2 = 0 ∧ G (n, 0) = 0) ∧
      ∀ z, let out := effective K G Y z
           out = (0, z) ∧ productForm metric metric out out ≤ metric z z := by
  dsimp only
  let metric := LinearMap.mul ℚ ℚ
  have hm : IsMetric metric := ⟨⟨mul_comm⟩, fun _ h => mul_self_pos.mpr h⟩
  have passive : JointContractive (productForm metric metric) metric metric principalFeedback principalOutput := by
    rintro ⟨⟨a, b⟩, z⟩
    change (a * a + z * z + 0 * 0) + b * b ≤ (a * a + b * b) + z * z
    exact le_of_eq (by ring)
  have checked : pivot principalFeedback ∘ₗ LinearMap.inr ℚ ℚ ℚ = drive principalFeedback := by
    apply LinearMap.ext
    intro z
    change ((0 : ℚ) - 0, z - 0) = (0, z)
    simp
  refine ⟨⟨(1, 0), by decide, ?_⟩, ?_, checked, fun _ h => hidden_outputs hm hm passive h,
    fun z => ⟨rfl, effective_contractive passive checked z⟩⟩
  · change ((1 : ℚ) - 1, (0 : ℚ) - 0) = 0
    norm_num
  · change ((0, 1) : ℚ × ℚ) ≠ 0
    decide

end Max.SingularElimination
