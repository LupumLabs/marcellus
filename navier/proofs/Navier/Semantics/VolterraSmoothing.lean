import Navier.Semantics.CyclicSmoothing
import Navier.Semantics.VolterraDynamics

/-! A mesh-uniform local uniqueness gain for diffusion-limited histories. -/

namespace Navier.Semantics.VolterraDiffusion

open Set DissolutionKinetics CoupledAmount HybridModel CyclicSpectrum
open scoped NNReal

noncomputable section

variable {cells : ℕ} [NeZero cells]

theorem solutions_equal_of_diffusive_scaling (m : Model cells Unit) (p : Law) (r : StockRange)
    {d : ℝ} {C : ℝ≥0} (scaling : m.DiffusiveScaling d C)
    (T : ℝ≥0) (x y : ℝ → State cells Unit)
    (hx : ∀ t ∈ Icc 0 (T : ℝ), HasDerivWithinAt x (m.rhs (x t)) (Icc 0 (T : ℝ)) t)
    (hy : ∀ t ∈ Icc 0 (T : ℝ), HasDerivWithinAt y (m.rhs (y t)) (Icc 0 (T : ℝ)) t)
    (initial : x 0 = y 0) (field_nonnegative : ∀ j, 0 ≤ x 0 (.inl j))
    (saturation : m.saturation = p.saturation)
    (conductance : ∀ s, m.conductance () s = p.coefficient * s ^ (1 / 3 : ℝ))
    (stocks_x : ∀ t ∈ Icc 0 (T : ℝ), r.Contains (x t (.inr ())))
    (stocks_y : ∀ t ∈ Icc 0 (T : ℝ), r.Contains (y t (.inr ())))
    (gain : (p.stockLip r : ℝ) * T + p.sampleLip r * smoothingMass d C T < 1) :
    ∀ t ∈ Icc 0 (T : ℝ), x t = y t := by
  let mass : ℝ≥0 := ⟨smoothingMass d C T, smoothingMass_nonnegative d C T.property⟩
  exact solutions_equal_of_kernel_mass m p r T mass x y hx hy initial field_nonnegative
    saturation conductance stocks_x stocks_y
    (fun t ht => (m.responseKernel_smoothing_integral scaling () () ht.1).trans
      (smoothingMass_mono d C ht.2)) gain

end
end Navier.Semantics.VolterraDiffusion

/-- info: 'Navier.Semantics.VolterraDiffusion.solutions_equal_of_diffusive_scaling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.solutions_equal_of_diffusive_scaling
