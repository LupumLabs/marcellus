import Navier.FreeSurfaceResponseCurl.GraphFlux.Column
import Navier.FreeSurfaceResponseCurl.Transport.BalanceIntegral
import Navier.Semantics.FreeSurfaceGraphStressPiola

/-! Geometry and period conservation of the fixed Eulerian graph flux. -/

namespace Navier.FreeSurfaceResponseCurl.GraphFlux

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open Stretching Transport
open scoped BigOperators ContDiff Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The upward graph normal carries horizontal area to oriented surface area. -/
def graphNormal (eta : Horizontal → ℝ) (x : Horizontal) (i : Fin 3) : ℝ :=
  ![-horizontalPartial eta x 0, -horizontalPartial eta x 1, 1] i

theorem graphFlux_eq_normal_dot (v : SlabVelocity) (eta : Horizontal → ℝ) (x : Horizontal) :
    graphFlux v eta x = ∑ i, v (eta x) x i * graphNormal eta x i := by
  simp [graphFlux, graphNormal, Fin.sum_univ_three, Fin.sum_univ_two]
  ring

private theorem physicalHeight_abs_le_phaseSum (p : Parameters) (a : Fin 3 → PhaseVector)
    (x : Horizontal) :
    |physicalHeight p a x| ≤ Real.sqrt 2 * ∑ m, ∑ ph : Fin 2, |a m ph| := by
  have coefficient_sums (m : Fin 3) :
      |height (responseBand.frequency m).wavevector (a m) (p.fundamental • x)| ≤
        Real.sqrt 2 * ∑ ph : Fin 2, |a m ph| := by
    let theta := angle (responseBand.frequency m).wavevector (p.fundamental • x)
    rw [height_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Fin.sum_univ_two]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    calc
      |a m 0 * Real.cos theta + a m 1 * Real.sin theta| ≤
          |a m 0 * Real.cos theta| + |a m 1 * Real.sin theta| := abs_add_le _ _
      _ ≤ |a m 0| + |a m 1| := by
        rw [abs_mul, abs_mul]
        exact add_le_add
          (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one theta))
          (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one theta))
  rw [Finset.mul_sum]
  unfold physicalHeight bandHeight
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => coefficient_sums m)

/-- The square-only rational clearance check suffices for positive depth at
every horizontal point of the original orthonormal height field. -/
theorem physicalHeight_wet_of_squaredBound (p : Parameters) (a : Fin 3 → PhaseVector)
    (clearance : 2 * (∑ m : Fin 3, ∑ ph : Fin 2, |a m ph|) ^ 2 < p.physical.1.depth ^ 2)
    (x : Horizontal) :
    -p.physical.1.depth < physicalHeight p a x := by
  have squared : (Real.sqrt 2 * ∑ m : Fin 3, ∑ ph : Fin 2, |a m ph|) ^ 2 <
      p.physical.1.depth ^ 2 := by
    simpa only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using clearance
  have strict : Real.sqrt 2 * ∑ m : Fin 3, ∑ ph : Fin 2, |a m ph| < p.physical.1.depth := by
    apply lt_of_not_ge
    intro le
    exact (not_le_of_gt squared) (pow_le_pow_left₀ p.physical.2.depth.le le 2)
  exact (abs_lt.mp ((physicalHeight_abs_le_phaseSum p a x).trans_lt strict)).1

/-- A signed graph-amplitude interval with the bed strictly below the surface
everywhere. The polynomial velocity is already defined across the flat top. -/
theorem physicalHeight_wet_near_flat (p : Parameters) (a : Fin 3 → PhaseVector) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ e, |e| < delta →
      ∀ x, -p.physical.1.depth < e * physicalHeight p a x := by
  let bound := Real.sqrt 2 * ∑ m : Fin 3, ∑ ph : Fin 2, |a m ph|
  have nonneg : 0 ≤ bound := by unfold bound; positivity
  refine ⟨p.physical.1.depth / (bound + 1), div_pos p.physical.2.depth (by positivity), ?_⟩
  intro e small x
  have height_le : |physicalHeight p a x| ≤ bound := physicalHeight_abs_le_phaseSum p a x
  have clearance : |e| * (bound + 1) < p.physical.1.depth :=
    (lt_div_iff₀ (by positivity : 0 < bound + 1)).mp small
  have product : |e * physicalHeight p a x| ≤ |e| * (bound + 1) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (height_le.trans (by linarith)) (abs_nonneg e)
  exact (abs_lt.mp (product.trans_lt clearance)).1

private def liftHorizontal (f : Horizontal → ℝ) : SlabScalar := fun _ x => f x

private theorem liftHorizontal_smooth {f : Horizontal → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (packed (liftHorizontal f)) := by
  unfold packed liftHorizontal
  apply hf.comp
  rw [contDiff_pi]
  intro j
  fin_cases j <;> simp <;> fun_prop

private theorem horizontalPartial_eq_lifted {f : Horizontal → ℝ} (hf : ContDiff ℝ ∞ f)
    (j : Fin 2) (z : ℝ) (x : Horizontal) :
    horizontalPartial f x j = derivative (liftHorizontal f) j.castSucc z x := by
  simpa only [cartesianGradient, Fin.lastCases_castSucc, liftHorizontal] using!
    gradient_eq_derivative (fun _ y _ => f y) 2 j.castSucc z x
      ((liftHorizontal_smooth hf).differentiable (by simp))

private theorem horizontalPartial_continuous {f : Horizontal → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 2) :
    Continuous (fun x => horizontalPartial f x j) := by
  simp_rw [horizontalPartial_eq_lifted hf j 0]
  unfold derivative
  exact (coordinateDerivative_smooth (liftHorizontal_smooth hf) j.castSucc).continuous.comp
    (by unfold position; fun_prop)

private theorem normalizedMean_horizontalPartial_zero (p : Parameters)
    {f : Horizontal → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 2)
    (periodic : ∀ x, f (x + p.period • Pi.single j 1) = f x) :
    normalizedMean p (fun x => horizontalPartial f x j) = 0 := by
  have mean := columnMean_horizontal_derivative_zero p (liftHorizontal_smooth hf) j
    (fun _ x => periodic x)
  simp_rw [← horizontalPartial_eq_lifted hf j] at mean
  simpa [columnMean, intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc,
    p.physical.2.depth.ne'] using mean

private theorem normalizedMean_neg_divergence_zero (p : Parameters)
    (f : Fin 2 → Horizontal → ℝ) (smooth : ∀ j, ContDiff ℝ ∞ (f j))
    (periodic : ∀ j x, f j (x + p.period • Pi.single j 1) = f j x) :
    normalizedMean p (fun x => -∑ j : Fin 2, horizontalPartial (f j) x j) = 0 := by
  unfold normalizedMean
  let g : Fin 2 → Horizontal → ℝ :=
    fun j x => horizontalPartial (f j) (p.fundamental⁻¹ • x) j
  change patchMean (fun x => -∑ j, g j x) = 0
  have neg : (fun x => -∑ j, g j x) = (-1 : ℝ) • (fun x => ∑ j, g j x) := by
    funext x
    simp [Pi.smul_apply, smul_eq_mul]
  rw [neg, patchMean_smul, patchMean_sum g
    (fun j => (horizontalPartial_continuous (smooth j) j).comp (by fun_prop))]
  have means (j : Fin 2) : patchMean (g j) = 0 :=
    normalizedMean_horizontalPartial_zero p (smooth j) j (periodic j)
  simp [means]

/-- The graph-normal flux has exactly zero period mean at every graph
amplitude by periodic column conservation and impermeability at the bed. -/
theorem graphFlux_mean_zero (p : Parameters) (w b : DepthPolynomials)
    (eta : Horizontal → ℝ) (smooth : ContDiff ℝ ∞ eta)
    (periodic : ∀ x j, eta (x + p.period • Pi.single j 1) = eta x)
    (bed : ∀ m ph, (w m ph).eval 0 = 0) :
    normalizedMean p (graphFlux (physicalVelocity p w b) eta) = 0 := by
  have flux : graphFlux (physicalVelocity p w b) eta =
      fun x => -columnDivergence p (physicalVelocity p w b) eta x :=
    funext (graphFlux_eq_neg_columnDivergence p w b eta (smooth.differentiable (by simp)) bed)
  rw [flux]
  exact normalizedMean_neg_divergence_zero p (fun j x => columnFlux p (physicalVelocity p w b) eta x j)
    (columnFlux_smooth p w b eta smooth) (fun j x => columnFlux_periodic p w b eta periodic x j j)

theorem firstVariation_mean_zero (p : Parameters) (w b : DepthPolynomials)
    (eta : Horizontal → ℝ) (smooth : ContDiff ℝ ∞ eta)
    (periodic : ∀ x j, eta (x + p.period • Pi.single j 1) = eta x) :
    normalizedMean p (firstVariation (physicalVelocity p w b) eta) = 0 := by
  have variation : firstVariation (physicalVelocity p w b) eta =
      fun x => -∑ j : Fin 2, horizontalPartial (fun y => eta y *
        physicalVelocity p w b 0 y j.castSucc) x j :=
    funext (firstVariation_eq_neg_divergence p w b eta (smooth.differentiable (by simp)))
  rw [variation]
  exact normalizedMean_neg_divergence_zero p
    (fun j y => eta y * physicalVelocity p w b 0 y j.castSucc)
    (fun j => smooth.mul (velocity_horizontal_smooth p w b 0 j.castSucc))
    (fun j x => by rw [periodic, physicalVelocity_periodic])

open FreeSurfaceGraphStressChart FreeSurfaceGraphStressPiola in
/-- Transporting the velocity by the graph's vector Piola map preserves the
flat top flux. The nonzero shape variation above holds the Eulerian field
fixed on both sides of the flat top. -/
theorem piola_graphFlux_eq_flat (g : FreeSurfaceGraphStressChart.Chart)
    (v : FreeSurfaceGraphStressChart.Point → FreeSurfaceGraphStressChart.Point)
    (x : FreeSurfaceHorizontalRealization.Horizontal) (wet : FreeSurfaceGraphStressChart.jacobian g
      (FreeSurfaceGraphStressChart.point x 0) ≠ 0) :
    let lid := FreeSurfaceGraphStressChart.point x 0
    (∑ i : Fin 3, FreeSurfaceGraphStressPiola.vectorPiola g v
      (FreeSurfaceGraphStressChart.phi g lid) i * FreeSurfaceGraphStressChart.normal g x i) = v lid 2 := by
  dsimp only
  have atTop : r g (point x 0) = 1 := by simp [r, point]
  simp [vectorPiola, psi_phi g (point x 0) wet, jacobian_phi, phi_horizontal, horizontal_point, atTop, normal,
    Fin.sum_univ_three, div_eq_mul_inv]
  ring

end
end Navier.FreeSurfaceResponseCurl.GraphFlux
