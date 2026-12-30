import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting

/-! # Certifying a regular zero by contraction on a closed ball

The derivative estimate also proves that both the approximate inverse
and the derivative are invertible. Strict slack at the center puts the
fixed point in the open ball.
-/

namespace Max.Hypotheses.PolyMax.Witness

open Metric Set
open scoped NNReal

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem invertible_factors (A D : E →L[ℝ] E)
    (bound : ∀ v, ‖v - A (D v)‖ ≤ (1 / 2 : ℝ) * ‖v‖) :
    Function.Injective A ∧ Function.Bijective D := by
  have inj : Function.Injective (A.comp D) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => norm_le_zero_iff.mp ?_
    have h := bound v
    rw [show A (D v) = 0 from hv, sub_zero] at h
    linarith
  have sur : Function.Surjective (A.comp D) :=
    (LinearMap.injective_iff_surjective (f := (A.comp D).toLinearMap)).mp inj
  have hs : Function.Surjective A := Function.Surjective.of_comp (g := D) sur
  have hi : Function.Injective D := Function.Injective.of_comp (f := A) inj
  exact ⟨(LinearMap.injective_iff_surjective (f := A.toLinearMap)).mpr hs,
    hi, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hi⟩

variable {F : E → E}

/-- The certificate produces a regular zero in the open ball and excludes
every other zero throughout the closed ball. -/
theorem contraction_root_unique (A : E →L[ℝ] E) {x : E} {r : ℝ} (hr : 0 < r)
    (smooth : Differentiable ℝ F) (small : 2 * ‖A (F x)‖ < r)
    (bound : ∀ z ∈ closedBall x r, ∀ v, ‖v - A (fderiv ℝ F z v)‖ ≤ (1 / 2 : ℝ) * ‖v‖) :
    ∃ z ∈ ball x r, F z = 0 ∧ Function.Bijective (fderiv ℝ F z) ∧
      ∀ y ∈ closedBall x r, F y = 0 → y = z := by
  let T (z) := z - A (F z)
  let L (z) := ContinuousLinearMap.id ℝ E - A.comp (fderiv ℝ F z)
  have der (z) (_ : z ∈ closedBall x r) : HasFDerivWithinAt T (L z) (closedBall x r) z :=
    ((hasFDerivAt_id z).fun_sub (A.hasFDerivAt.comp z (smooth z).hasFDerivAt)).hasFDerivWithinAt
  have op (z) (hz : z ∈ closedBall x r) : ‖L z‖ ≤ (1 / 2 : ℝ) :=
    (L z).opNorm_le_bound (by norm_num) (bound z hz)
  have lip (y) (hy : y ∈ closedBall x r) (z) (hz : z ∈ closedBall x r) :
      dist (T y) (T z) ≤ (1 / 2 : ℝ) * dist y z := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall x r).norm_image_sub_le_of_norm_hasFDerivWithin_le der op hz hy
  have hx := mem_closedBall_self (x := x) hr.le
  have inside : MapsTo T (closedBall x r) (ball x r) := by
    intro y hy
    have step : dist (T x) x = ‖A (F x)‖ := by
      rw [dist_comm, dist_eq_norm, show T x = x - A (F x) from rfl, sub_sub_cancel]
    apply mem_ball.mpr
    refine (dist_triangle (T y) (T x) x).trans_lt ?_
    rw [step]
    linarith only [mem_closedBall.mp hy, lip y hy x hx, small]
  have inv : MapsTo T (closedBall x r) (closedBall x r) :=
    inside.mono_right ball_subset_closedBall
  have contract : ContractingWith (⟨1 / 2, by norm_num⟩ : ℝ≥0)
      (inv.restrict T (closedBall x r) (closedBall x r)) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun y z => lip y y.property z z.property⟩
    change (1 / 2 : ℝ) < 1
    norm_num
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨z, hz, fixed, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete inv contract hx (edist_ne_top _ _)
  have eq : T z = z := fixed
  obtain ⟨inj, reg⟩ := invertible_factors A _ (bound z hz)
  refine ⟨z, eq ▸ inside hz, inj ?_, reg, ?_⟩
  · rw [map_zero]
    exact sub_eq_self.mp eq
  · intro y hy fy
    have e : T y = y := by simp [T, fy]
    have l := lip y hy z hz
    rw [e, eq] at l
    exact dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)

/-- A contraction certificate suffices for a regular zero, with no separate
invertibility hypothesis on the approximate inverse. -/
theorem contraction_root (A : E →L[ℝ] E) {x : E} {r : ℝ} (hr : 0 < r)
    (smooth : Differentiable ℝ F) (small : 2 * ‖A (F x)‖ < r)
    (bound : ∀ z ∈ closedBall x r, ∀ v, ‖v - A (fderiv ℝ F z v)‖ ≤ (1 / 2 : ℝ) * ‖v‖) :
    ∃ z ∈ ball x r, F z = 0 ∧ Function.Bijective (fderiv ℝ F z) := by
  obtain ⟨z, hz, zero, reg, _⟩ := contraction_root_unique A hr smooth small bound
  exact ⟨z, hz, zero, reg⟩

end Max.Hypotheses.PolyMax.Witness
