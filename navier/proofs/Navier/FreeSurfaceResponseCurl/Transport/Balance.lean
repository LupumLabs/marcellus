import Navier.FreeSurfaceResponseCurl.Transport.BalanceIntegral

/-! Inviscid vorticity transport through the fixed reference slab. -/

namespace Navier.FreeSurfaceResponseCurl.Transport

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceHorizontalRealization Stretching
open scoped BigOperators ContDiff Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- Half the squared norm of the physical Cartesian curl. -/
def enstrophyDensity (v : SlabVelocity) (z : ℝ) (x : Horizontal) : ℝ :=
  (∑ i, cartesianCurl v z x i ^ 2) / 2

/-- Upward transport of enstrophy, with the same orientation at both depths. -/
def enstrophyFluxDensity (v : SlabVelocity) (z : ℝ) (x : Horizontal) : ℝ :=
  v z x 2 * enstrophyDensity v z x

/-- The inviscid vorticity direction `(ω · ∇)v − (v · ∇)ω` in metre coordinates. -/
def vorticityTendency (v : SlabVelocity) (z : ℝ) (x : Horizontal) (i : Fin 3) : ℝ :=
  let omega := cartesianCurl v
  ∑ j, (cartesianGradient v z x i j * omega z x j - cartesianGradient omega z x i j * v z x j)

def transportDensity (v : SlabVelocity) (z : ℝ) (x : Horizontal) : ℝ :=
  ∑ i, cartesianCurl v z x i * vorticityTendency v z x i

def areaFlux (p : Parameters) (v : SlabVelocity) (z : ℝ) : ℝ :=
  normalizedMean p (enstrophyFluxDensity v z)

abbrev SmoothVelocity (v : SlabVelocity) : Prop :=
  ∀ i, ContDiff ℝ ∞ (packed fun z x => v z x i)

theorem gradient_smooth {v : SlabVelocity} (smooth : SmoothVelocity v) (i j : Fin 3) :
    ContDiff ℝ ∞ (packed fun z x => cartesianGradient v z x i j) := by
  simp_rw [gradient_eq_derivative _ _ _ _ _ ((smooth i).differentiable (by simp))]
  rw [packed_derivative]
  exact coordinateDerivative_smooth (smooth i) j

theorem curl_smooth {v : SlabVelocity} (smooth : SmoothVelocity v) :
    SmoothVelocity (cartesianCurl v) := by
  intro i
  simp_rw [cartesianCurl_eq_gradient]
  fin_cases i
  · exact (gradient_smooth smooth 2 1).sub (gradient_smooth smooth 1 2)
  · exact (gradient_smooth smooth 0 2).sub (gradient_smooth smooth 2 0)
  · exact (gradient_smooth smooth 1 0).sub (gradient_smooth smooth 0 1)

theorem enstrophy_smooth {v : SlabVelocity} (smooth : SmoothVelocity v) :
    ContDiff ℝ ∞ (packed (enstrophyDensity v)) := by
  change ContDiff ℝ ∞ (fun q : SlabPoint => (∑ i, (packed (fun z x => cartesianCurl v z x i) q) ^ 2) / 2)
  exact (ContDiff.sum (fun i _ => (curl_smooth smooth i).pow 2)).div_const 2

private theorem enstrophy_derivative {v : SlabVelocity} (smooth : SmoothVelocity v)
    (j : Fin 3) (z : ℝ) (x : Horizontal) :
    derivative (enstrophyDensity v) j z x =
      ∑ i, cartesianCurl v z x i * cartesianGradient (cartesianCurl v) z x i j := by
  let q := position z x
  let f (i : Fin 3) := packed (fun z x => cartesianCurl v z x i)
  have has (i : Fin 3) := coordinateDerivative_hasDerivAt ((curl_smooth smooth i).differentiable (by simp)) j q
  have squared (i : Fin 3) : HasDerivAt (fun t : ℝ => (f i (q + t • axisVector j)) ^ 2)
      (2 * f i q * coordinateDerivative (f i) j q) 0 := by
    simpa [f] using (has i).fun_pow 2
  have sum := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => squared i)).div_const 2
  have diff := coordinateDerivative_hasDerivAt ((enstrophy_smooth smooth).differentiable (by simp)) j q
  have unique := diff.unique sum
  change derivative (enstrophyDensity v) j z x = _ at unique
  rw [Finset.sum_div] at unique
  rw [unique]
  apply Finset.sum_congr rfl
  intro i _
  change (2 * f i q * derivative (fun z x => cartesianCurl v z x i) j z x) / 2 = _
  rw [gradient_eq_derivative _ _ _ _ _ ((curl_smooth smooth i).differentiable (by simp))]
  dsimp only [f, q]
  rw [packed_position]
  ring

private def fluxComponent (v : SlabVelocity) (j : Fin 3) (z : ℝ) (x : Horizontal) : ℝ :=
  v z x j * enstrophyDensity v z x

private theorem flux_smooth {v : SlabVelocity} (smooth : SmoothVelocity v) (j : Fin 3) :
    ContDiff ℝ ∞ (packed (fluxComponent v j)) :=
  (smooth j).mul (enstrophy_smooth smooth)

private theorem flux_derivative {v : SlabVelocity} (smooth : SmoothVelocity v)
    (j : Fin 3) (z : ℝ) (x : Horizontal) :
    derivative (fluxComponent v j) j z x =
      cartesianGradient v z x j j * enstrophyDensity v z x +
        v z x j * ∑ i, cartesianCurl v z x i * cartesianGradient (cartesianCurl v) z x i j := by
  let q := position z x
  have u := coordinateDerivative_hasDerivAt ((smooth j).differentiable (by simp)) j q
  have e := coordinateDerivative_hasDerivAt ((enstrophy_smooth smooth).differentiable (by simp)) j q
  have f := coordinateDerivative_hasDerivAt ((flux_smooth smooth j).differentiable (by simp)) j q
  have product := f.unique (u.mul e)
  change derivative (fluxComponent v j) j z x =
    derivative (fun z x => v z x j) j z x * packed (enstrophyDensity v) (q + (0 : ℝ) • axisVector j) +
      packed (fun z x => v z x j) (q + (0 : ℝ) • axisVector j) * derivative (enstrophyDensity v) j z x
    at product
  rw [product, zero_smul, add_zero]
  simp only [q, packed_position, enstrophy_derivative smooth, ← gradient_eq_derivative _ _ _ _ _
    ((smooth j).differentiable (by simp))]

private theorem transportDensity_eq_stretching_sub_divergence {v : SlabVelocity}
    (smooth : SmoothVelocity v) (z : ℝ) (x : Horizontal)
    (divergence : ∑ j, cartesianGradient v z x j j = 0) :
    transportDensity v z x = stretchingDensity v z x - ∑ j, derivative (fluxComponent v j) j z x := by
  simp only [flux_derivative smooth, Finset.sum_add_distrib, ← Finset.sum_mul, divergence, zero_mul, zero_add]
  simp only [transportDensity, vorticityTendency, stretchingDensity, Finset.sum_sub_distrib, mul_sub,
    Finset.mul_sum, mul_assoc]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem stretching_smooth {v : SlabVelocity} (smooth : SmoothVelocity v) :
    ContDiff ℝ ∞ (packed (stretchingDensity v)) := by
  unfold packed stretchingDensity
  exact ContDiff.sum (fun i _ => ContDiff.sum (fun j _ =>
    ((curl_smooth smooth i).mul (gradient_smooth smooth i j)).mul (curl_smooth smooth j)))

private theorem physical_flux_periodic (p : Parameters) (w b : DepthPolynomials) (i : Fin 3)
    (j : Fin 2) (z : ℝ) (x : Horizontal) :
    fluxComponent (physicalVelocity p w b) i z (x + p.period • Pi.single j 1) =
      fluxComponent (physicalVelocity p w b) i z x := by
  simp only [fluxComponent, enstrophyDensity, physicalVelocity_periodic, physicalCurl_periodic]

/-- On the fixed slab, the physical vorticity direction changes mean enstrophy
by column stretching minus the net upward boundary flux per unit depth. -/
theorem physical_column_transport_balance (p : Parameters) (w b : DepthPolynomials) :
    let v := physicalVelocity p w b
    columnMean p (transportDensity v) = columnMean p (stretchingDensity v) -
      (areaFlux p v 0 - areaFlux p v (-p.physical.1.depth)) / p.physical.1.depth := by
  intro v
  have smooth : SmoothVelocity v := physicalVelocity_smooth p w b
  let d (i : Fin 3) : SlabScalar := fun z x => derivative (fluxComponent v i) i z x
  have continuous (i : Fin 3) : Continuous (packed (d i)) := by
    dsimp only [d]
    rw [packed_derivative]
    exact (coordinateDerivative_smooth (flux_smooth smooth i) i).continuous
  have total : Continuous (packed fun z x => ∑ i, d i z x) :=
    continuous_finsetSum _ (fun i _ => continuous i)
  have pointwise : transportDensity v = fun z x => stretchingDensity v z x - ∑ i, d i z x := by
    funext z x
    exact transportDensity_eq_stretching_sub_divergence smooth z x (physicalVelocity_divergence_zero p w b z x)
  rw [pointwise, columnMean_sub p (stretching_smooth smooth).continuous total, columnMean_sum p d continuous,
    Fin.sum_univ_three]
  have horizontalX : columnMean p (d 0) = 0 := columnMean_horizontal_derivative_zero p
    (flux_smooth smooth 0) 0 (physical_flux_periodic p w b 0 0)
  have horizontalY : columnMean p (d 1) = 0 := columnMean_horizontal_derivative_zero p
    (flux_smooth smooth 1) 1 (physical_flux_periodic p w b 1 1)
  have vertical : columnMean p (d 2) =
      (areaFlux p v 0 - areaFlux p v (-p.physical.1.depth)) / p.physical.1.depth :=
    columnMean_vertical_derivative p (flux_smooth smooth 2)
  rw [horizontalX, horizontalY, vertical, zero_add, zero_add]

/-- Clamping the poloidal value at the bed eliminates its enstrophy flux. -/
theorem areaFlux_bed_zero (p : Parameters) (w b : DepthPolynomials)
    (bed : ∀ m s, (w m s).eval 0 = 0) :
    areaFlux p (physicalVelocity p w b) (-p.physical.1.depth) = 0 := by
  have value : (fun m => evaluateDepth w m (depthCoordinate p (-p.physical.1.depth))) = 0 := by
    funext m
    apply PiLp.ext
    intro s
    simpa [evaluateDepth, depthCoordinate] using bed m s
  have flux : enstrophyFluxDensity (physicalVelocity p w b) (-p.physical.1.depth) = fun _ => 0 := by
    funext x
    change physicalHeight p (fun m => evaluateDepth w m (depthCoordinate p (-p.physical.1.depth))) x * _ = _
    rw [value]
    simp [physicalHeight, bandHeight, height]
  simp [areaFlux, flux, normalizedMean, patchMean_const]

end
end Navier.FreeSurfaceResponseCurl.Transport
