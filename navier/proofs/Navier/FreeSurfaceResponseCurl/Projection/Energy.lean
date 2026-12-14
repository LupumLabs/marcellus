import Navier.FreeSurfaceResponseCurl.Transport.BalanceMomentum

/-! Finite enstrophy of the affine snapshot after projected convection. -/

namespace Navier.FreeSurfaceResponseCurl.Projection

open Navier.FreeSurfaceResponse Navier.Semantics Transport
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- Mean vorticity pairing over the physical reference slab. -/
def curlPairing (p : Parameters) (u v : SlabVelocity) : ℝ :=
  columnMean p (fun z x => ∑ i, cartesianCurl u z x i * cartesianCurl v z x i)

def meanEnstrophy (p : Parameters) (u : SlabVelocity) : ℝ :=
  columnMean p (enstrophyDensity u)

/-- The rational Galerkin rate represents `√2` times the projected acceleration. -/
def splitVelocity (dt : ℝ) (u g : SlabVelocity) : SlabVelocity :=
  fun z x i => u z x i + (dt / Real.sqrt 2) * g z x i

def enstrophyChange (p : Parameters) (dt : ℝ) (u g : SlabVelocity) : ℝ :=
  meanEnstrophy p (splitVelocity dt u g) - meanEnstrophy p u

theorem meanEnstrophy_eq_half_curlPairing (p : Parameters) (u : SlabVelocity) :
    meanEnstrophy p u = curlPairing p u u / 2 := by
  have half : enstrophyDensity u = fun z x => (1 / 2 : ℝ) * ∑ i, cartesianCurl u z x i * cartesianCurl u z x i := by
    funext z x
    simp only [enstrophyDensity, pow_two]
    ring
  rw [meanEnstrophy, half, columnMean_const_mul, curlPairing]
  ring

private theorem curl_zero (z : ℝ) (x : FreeSurfaceHorizontalRealization.Horizontal) (i : Fin 3) :
    cartesianCurl (0 : SlabVelocity) z x i = 0 := by
  fin_cases i <;> simp [cartesianCurl, horizontalPartial, Matrix.cons_val_two, Matrix.tail_cons]

private theorem curl_scaled {u : SlabVelocity} (hu : SmoothVelocity u) (a : ℝ)
    (z : ℝ) (x : FreeSurfaceHorizontalRealization.Horizontal) (i : Fin 3) :
    cartesianCurl (fun z x i => a * u z x i) z x i = a * cartesianCurl u z x i := by
  have hzero : SmoothVelocity 0 := fun _ => contDiff_const
  simpa only [Pi.zero_apply, zero_add, curl_zero] using curl_add_scaled hzero hu a z x i

theorem curlPairing_scaled (p : Parameters) {u v : SlabVelocity}
    (hu : SmoothVelocity u) (hv : SmoothVelocity v) (a b : ℝ) :
    curlPairing p (fun z x i => a * u z x i) (fun z x i => b * v z x i) = a * b * curlPairing p u v := by
  unfold curlPairing
  have density (z : ℝ) (x : FreeSurfaceHorizontalRealization.Horizontal) :
      (∑ i, cartesianCurl (fun z x i => a * u z x i) z x i *
        cartesianCurl (fun z x i => b * v z x i) z x i) =
      a * b * ∑ i, cartesianCurl u z x i * cartesianCurl v z x i := by
    simp only [curl_scaled hu, curl_scaled hv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [density, columnMean_const_mul]

/-- The finite difference retains the quadratic term in the actual curl of the kick. -/
theorem enstrophyChange_eq (p : Parameters) (dt : ℝ) {u g : SlabVelocity}
    (hu : SmoothVelocity u) (hg : SmoothVelocity g) :
    enstrophyChange p dt u g =
      (dt / Real.sqrt 2) * curlPairing p u g + dt ^ 2 / 4 * curlPairing p g g := by
  let tau := dt / Real.sqrt 2
  let cross : SlabScalar := fun z x => ∑ i, cartesianCurl u z x i * cartesianCurl g z x i
  let square : SlabScalar := fun z x => ∑ i, cartesianCurl g z x i * cartesianCurl g z x i
  have crossContinuous : Continuous (packed cross) :=
    continuous_finsetSum _ (fun i _ => (curl_smooth hu i).continuous.mul (curl_smooth hg i).continuous)
  have squareContinuous : Continuous (packed square) :=
    continuous_finsetSum _ (fun i _ => (curl_smooth hg i).continuous.mul (curl_smooth hg i).continuous)
  have density : (fun z x => enstrophyDensity (splitVelocity dt u g) z x - enstrophyDensity u z x) =
      (fun z x => tau * cross z x - (-(tau ^ 2 / 2)) * square z x) := by
    funext z x
    change enstrophyDensity (fun z x i => u z x i + tau * g z x i) z x - enstrophyDensity u z x = _
    simp only [enstrophyDensity, curl_add_scaled hu hg, cross, square, Fin.sum_univ_three]
    ring
  have hs : SmoothVelocity (splitVelocity dt u g) := add_scaled_smooth hu hg tau
  have linearContinuous : Continuous (packed fun z x => tau * cross z x) :=
    crossContinuous.const_mul tau
  have quadraticContinuous : Continuous (packed fun z x => (-(tau ^ 2 / 2)) * square z x) :=
    squareContinuous.const_mul _
  rw [enstrophyChange, meanEnstrophy, meanEnstrophy,
    ← columnMean_sub p (enstrophy_smooth hs).continuous (enstrophy_smooth hu).continuous,
    density, columnMean_sub p linearContinuous quadraticContinuous, columnMean_const_mul, columnMean_const_mul]
  have hroot : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  change tau * curlPairing p u g - -(tau ^ 2 / 2) * curlPairing p g g = _
  rw [show tau ^ 2 / 2 = dt ^ 2 / 4 by
    change (dt / Real.sqrt 2) ^ 2 / 2 = _
    rw [div_pow, hroot]
    ring]
  ring

end
end Navier.FreeSurfaceResponseCurl.Projection
