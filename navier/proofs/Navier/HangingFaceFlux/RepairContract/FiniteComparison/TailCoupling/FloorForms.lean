import Navier.HangingFaceFlux.RepairContract.FiniteComparison.BudgetEvidence
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Floor

/-! Equivalent forms of a floor `β ‖h‖² ≤ ‖P_W h‖²` on the weak projection of one field `h`, the
target weak-floor inequality. `W` is the weak space and `Wᗮ` the stream space. The forms are one
conforming test `g ∈ W` with `β ‖h‖² ≤ dualLower h g`, the stream component, the distance to
every stream, the squared `minimumError` of `h` to `Wᗮ`, and the norm comparison. These are
abstract real inner product space equivalences. Nothing here establishes a tail floor for the
physical patch. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (W : Submodule ℝ E) [W.HasOrthogonalProjection]

/-- The distance `minimumError Wᗮ 0 h` from `h` to the streams is the weak norm `‖P_W h‖`. -/
theorem minimumError_streams (h : E) : minimumError Wᗮ 0 h = ‖W.starProjection h‖ := by
  simp [minimumError, affineMinimizer, Submodule.starProjection_orthogonal_val]

/-- No conforming test scores above the squared weak norm: `dualLower_le_minimumError_sq` on
the streams at `a = 0`. -/
theorem dualLower_le_projection_sq (h : E) {g : E} (hg : g ∈ W) :
    dualLower h g ≤ ‖W.starProjection h‖ ^ 2 := by
  have hdual := dualLower_le_minimumError_sq Wᗮ (a := 0) (q := h) (W.le_orthogonal_orthogonal hg)
  rwa [sub_zero, minimumError_streams] at hdual

/-- The projection is a conforming test that attains the squared weak norm. -/
theorem dualLower_projection (h : E) :
    dualLower h (W.starProjection h) = ‖W.starProjection h‖ ^ 2 := by
  rw [dualLower, real_inner_comm, ← inner_projection_projection, real_inner_self_eq_norm_sq]
  ring

/-- Dual form: the floor holds iff some conforming test `g ∈ W` has `β ‖h‖² ≤ dualLower h g`.
The forward witness is `P_W h`. `Controls.Detector.test_choice_matters` has a conforming test
certifying a strictly smaller floor. -/
theorem floor_iff_exists_test (h : E) (β : ℝ) :
    β * ‖h‖ ^ 2 ≤ ‖W.starProjection h‖ ^ 2 ↔ ∃ g ∈ W, β * ‖h‖ ^ 2 ≤ dualLower h g := by
  constructor
  · intro hfloor
    exact ⟨W.starProjection h, W.starProjection_apply_mem h, by rwa [dualLower_projection]⟩
  · rintro ⟨g, hg, hscore⟩
    exact hscore.trans (dualLower_le_projection_sq W h hg)

/-- Stream form: the floor holds iff the stream component carries at most `(1 - β) ‖h‖²`. -/
theorem floor_iff_stream_component (h : E) (β : ℝ) :
    β * ‖h‖ ^ 2 ≤ ‖W.starProjection h‖ ^ 2 ↔
      ‖Wᗮ.starProjection h‖ ^ 2 ≤ (1 - β) * ‖h‖ ^ 2 := by
  have hpyth := W.norm_sq_eq_add_norm_sq_starProjection h
  constructor <;> intro hf <;> nlinarith

/-- Every stream `z ∈ Wᗮ` is at squared distance at least `‖P_W h‖²` from `h`. -/
theorem projection_sq_le_dist_sq (h : E) {z : E} (hz : z ∈ Wᗮ) :
    ‖W.starProjection h‖ ^ 2 ≤ ‖h - z‖ ^ 2 := by
  have hsame : W.starProjection (h - z) = W.starProjection h := by
    rw [map_sub, W.starProjection_apply_eq_zero_iff.mpr hz, sub_zero]
  rw [← hsame]
  exact norm_sq_projection_le W (h - z)

/-- Distance form: the floor holds iff every stream is at squared distance at least `β ‖h‖²`
from `h`. -/
theorem floor_iff_dist (h : E) (β : ℝ) :
    β * ‖h‖ ^ 2 ≤ ‖W.starProjection h‖ ^ 2 ↔ ∀ z ∈ Wᗮ, β * ‖h‖ ^ 2 ≤ ‖h - z‖ ^ 2 := by
  constructor
  · intro hfloor z hz
    exact hfloor.trans (projection_sq_le_dist_sq W h hz)
  · intro hall
    have hz := hall (Wᗮ.starProjection h) (Wᗮ.starProjection_apply_mem h)
    rwa [Submodule.starProjection_orthogonal_val, sub_sub_cancel] at hz

/-- Repair form: the floor is a lower bound on the squared optimal stream repair error
`minimumError Wᗮ 0 h`. -/
theorem floor_iff_minimumError (h : E) (β : ℝ) :
    β * ‖h‖ ^ 2 ≤ ‖W.starProjection h‖ ^ 2 ↔ β * ‖h‖ ^ 2 ≤ minimumError Wᗮ 0 h ^ 2 := by
  rw [minimumError_streams]

/-- Comparison form. For `0 < C`, the floor `C⁻² ‖h‖² ≤ ‖P_W h‖²` is `‖h‖ ≤ C ‖P_W h‖`. At
`C = 0` the left side holds for every `h` and the right side forces `h = 0`. -/
theorem floor_iff_comparison (h : E) {C : ℝ} (hC : 0 < C) :
    (C ^ 2)⁻¹ * ‖h‖ ^ 2 ≤ ‖W.starProjection h‖ ^ 2 ↔ ‖h‖ ≤ C * ‖W.starProjection h‖ := by
  have hC2 : 0 < C ^ 2 := by positivity
  rw [inv_mul_le_iff₀ hC2, ← mul_pow]
  exact pow_le_pow_iff_left₀ (norm_nonneg h) (by positivity) two_ne_zero

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling
