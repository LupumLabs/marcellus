import Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint
import Navier.Stokes3Analytic.Observation.AbsolutePatchGrouping
import Navier.Stokes3Analytic.Observation.AbsolutePatchPressure

/-! Finite absolute traction of a Fourier reference on a lifted torus patch.
The prescribed pressure is supplied in the requested gauge. The viscous and pressure
sums use their own complete carriers. -/

namespace Navier.Stokes3Analytic.Observation.AbsolutePatch

open AbsolutePatchEndpoint AbsolutePatchPressure

/-- The finite supplier's exact target, including prescribed pressure. Each moment
uses the physical side lengths and original signed frequencies. -/
theorem traction_eq_finite {S T : Finset Mode} {z : Coeff} {f : Pressure.Scalar}
    (velocity : ∀ m ∉ S, z m = 0) (prescribed : ∀ m ∉ T, f m = 0)
    (nu : ℝ) (L : Lengths) (axis : Fin 3) (positive : Bool) (plane : ℝ)
    (start span : Fin 2 → ℝ) (span_nonneg : ∀ j, 0 ≤ span j) :
    let P := Trace.Patch.ofTurns L axis positive plane start span span_nonneg
    let moment := patchMoment L axis plane start span
    Trace.traction nu L P z (Pressure.pressure L z z + f) =
      P.sign • (∑ m ∈ S, (moment m * (Complex.I * nu)) • Trace.shear L axis m (z m)) +
      (-(P.sign * ∑ m ∈ pressureCarrier S ∪ T,
        moment m * (sixChannelPressure L S z m + f m))) • EuclideanSpace.single axis 1 := by
  dsimp only
  let P := Trace.Patch.ofTurns L axis positive plane start span span_nonneg
  have moments : ∀ m, Trace.patchIntegral L P m = patchMoment L axis plane start span m :=
    patchIntegral_ofTurns L axis positive plane start span span_nonneg
  have viscous_zero (m : Mode) (outside : m ∉ S) :
      (Trace.patchIntegral L P m * (Complex.I * nu)) • Trace.shear L P.axis m (z m) = 0 := by
    simp [velocity m outside, Trace.shear]
  have pressure_zero (m : Mode) (outside : m ∉ pressureCarrier S ∪ T) :
      Trace.patchIntegral L P m * (Pressure.pressure L z z + f) m = 0 := by
    have hs : m ∉ pressureCarrier S := fun hm => outside (Finset.mem_union_left _ hm)
    have ht : m ∉ T := fun hm => outside (Finset.mem_union_right _ hm)
    rw [Pi.add_apply, pressure_eq_zero_outside velocity L hs, prescribed m ht, add_zero, mul_zero]
  change Trace.viscous nu L P z + Trace.pressureTraction L P (Pressure.pressure L z z + f) = _
  rw [Trace.viscous, Trace.pressureTraction, tsum_eq_sum viscous_zero, tsum_eq_sum pressure_zero]
  simp only [Pi.add_apply, moments, pressure_eq_sixChannelPressure velocity]
  rfl

end Navier.Stokes3Analytic.Observation.AbsolutePatch
