import Max.Hypotheses.PolyMax.Meridian.Orientation

/-! # Adding a normal identity to a planar field

The three-dimensional index formula computes the planar count once
the unused coordinate is carried by the identity.
-/

namespace Max.Hypotheses.PolyMax.Meridian

open Electrostatics Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

private def normal : Space →L[ℝ] Space :=
  (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).smulRight (EuclideanSpace.single 2 1)

def suspend (F : Space → Space) (z : Space) : Space :=
  F (plane (project z)) + normal z

variable {F : Space → Space}

theorem suspend_smooth (smooth : ContDiff ℝ 2 F) : ContDiff ℝ 2 (suspend F) :=
  (smooth.comp (includePlane.comp project).contDiff).add normal.contDiff

theorem plane_project {z : Space} (h : z 2 = 0) : plane (project z) = z := by
  ext i
  fin_cases i <;> simp [plane, h]

theorem suspend_zero (flat : ∀ x, F (plane x) 2 = 0) (z : Space) :
    suspend F z = 0 ↔ z 2 = 0 ∧ F z = 0 := by
  have cut (h : z 2 = 0) : suspend F z = F z := by
    rw [suspend, plane_project h]
    simp [normal, h]
  constructor
  · intro h
    have hz : z 2 = 0 := by
      have c := congrArg (fun w : Space => w 2) h
      simpa [suspend, normal, flat] using c
    exact ⟨hz, (cut hz).symm.trans h⟩
  · exact fun h => (cut h.1).trans h.2

theorem suspend_det (smooth : ContDiff ℝ 2 F) (x : ℝ × ℝ) :
    (fderiv ℝ (suspend F) (plane x)).det = minor (fderiv ℝ F (plane x)) := by
  have der : fderiv ℝ (suspend F) (plane x) =
      (fderiv ℝ F (plane x)).comp (includePlane.comp project) + normal :=
    (((smooth.differentiable (by decide) (plane x)).hasFDerivAt.comp (plane x)
      (includePlane.comp project).hasFDerivAt).add normal.hasFDerivAt).fderiv
  let b := PiLp.basisFun 2 ℝ (Fin 3)
  have hz : plane (project (b 2)) = 0 := by
    ext j
    fin_cases j <;> simp [plane, b, PiLp.basisFun_apply]
  have hi (i : Fin 3) (h : i ≠ 2) : plane (project (b i)) = EuclideanSpace.basisFun (Fin 3) ℝ i := by
    ext j
    fin_cases j <;> simp [plane, b, PiLp.basisFun_apply, PiLp.single_apply, Ne.symm h]
  rw [der]
  let L := (fderiv ℝ F (plane x)).comp (includePlane.comp project) + normal
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  simp only [L, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    add_apply, ContinuousLinearMap.comp_apply,
    includePlane_apply, hi 0 (by decide), hi 1 (by decide), hz, map_zero]
  simp [minor, normal, b, PiLp.basisFun_apply]

theorem suspend_outward (smooth : Continuous F) (flat : ∀ x, F (plane x) 2 = 0)
    {R : ℝ} (pos : 0 < R) (out : ∀ x, R ≤ ‖x‖ → 0 < ⟪x, F x⟫) :
    ∃ S : ℝ, 0 < S ∧ ∀ z : Space, S ≤ ‖z‖ → 0 < ⟪z, suspend F z⟫ := by
  obtain ⟨u, _, low⟩ := (isCompact_closedBall (0 : Space) R).exists_isMinOn
    (Metric.nonempty_closedBall.mpr pos.le) (continuous_id.inner (𝕜 := ℝ) smooth).continuousOn
  let t := ⟪u, F u⟫
  refine ⟨R^2 + |t| + 1, by positivity, fun z hz => ?_⟩
  let w := plane (project z)
  have key : ⟪z, suspend F z⟫ = ⟪w, F w⟫ + (z 2)^2 := by
    have zero : F w 2 = 0 := flat _
    change ⟪z, F w + normal z⟫ = _
    rw [inner_add_right, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
    simp only [Fin.sum_univ_three, Real.inner_apply, zero]
    simp [normal, w, plane]
    ring
  rw [key]
  by_cases far : R ≤ ‖w‖
  · exact add_pos_of_pos_of_nonneg (out _ far) (sq_nonneg _)
  have bound : t ≤ ⟪w, F w⟫ := low (show w ∈ Metric.closedBall 0 R by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_ge far)
  have norm : ‖z‖^2 = ‖w‖^2 + (z 2)^2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp [w, plane, Fin.sum_univ_three]
  nlinarith only [bound, hz, norm, neg_le_abs t, sq_nonneg (‖z‖ - 1/2),
    pow_le_pow_left₀ (norm_nonneg w) (le_of_not_ge far) 2]

end
end Max.Hypotheses.PolyMax.Meridian
