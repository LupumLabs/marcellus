import Navier.HangingFaceFlux.DefectNorm
import Navier.HangingFaceFlux.MeshOrthogonality
import Navier.HangingFaceFluxSource.SharpSubface

/-! The scalar sharp subface certificate from a checked rectangular reconstruction. -/

open Aeneas Aeneas.Std InnerProductSpace

namespace Navier.HangingFaceFluxSource

open Navier.HangingFaceFlux NavierHangingFaceFluxSource

noncomputable section

/-- The load and trace checks supply midpoint orthogonality. At disk radius
`h / 2` only a constitutive mismatch bound and the true-mean box remain
as numerical bounds. -/
theorem upper_sharp_range_of_mesh_midpoint (words : FiveMeans (I64 × I64))
    {nx ny : ℕ} {grid : RectGrid nx ny} {pressure load boundary : ℂ → ℝ}
    {d h κ residualBound : ℝ} (hd : 0 < d) (hh : 0 < h) (hκ : 0 < κ)
    (enclosed : PressureBox d words (pressureMeans pressure h))
    (reconstruction : RectReconstruction grid load boundary)
    (solution : RectExactPressure grid κ load boundary pressure)
    (containsSupport : upperDiskCollar h (h / 2) ∪ upperRowBox h ⊆ grid.domain)
    (harmonic : HarmonicOnNhd pressure (upperDiskCollar h (h / 2)))
    (residual : ‖reconstruction.equilibratedLp - reconstruction.conformingLp κ‖ /
      Real.sqrt κ ≤ residualBound) :
    let center := ⟪upperDefectWeightLp grid.domain hh (by positivity : 0 < h / 2),
      fluxMidpoint (reconstruction.conformingLp κ) reconstruction.equilibratedLp⟫_ℝ
    let radius := Real.sqrt κ * residualBound / 2 * (3 / h)
    leaf.upper_numerator_range words.coarse words.lower words.upper words.nextLower words.nextUpper ⦃ q =>
      κ / h * ((q.1.val : ℝ) / (8 * d)) + (center - radius) ≤
        upperSharpMean h (horizontalFlux κ pressure) ∧
      upperSharpMean h (horizontalFlux κ pressure) ≤
        κ / h * ((q.2.val : ℝ) / (8 * d)) + (center + radius) ⦄ := by
  obtain ⟨U, openU, containsGrid, smooth⟩ := solution.smooth
  have rowNeighborhood : upperRowBox h ⊆ U :=
    fun _ hz => containsGrid (grid.domain_subset_closedDomain (containsSupport (Or.inr hz)))
  exact upper_sharp_range_of_volume_midpoint words hd hh hκ (by positivity) enclosed
    openU rowNeighborhood (smooth.of_le (by norm_num)) containsSupport harmonic
    solution.exactFluxMem (reconstruction.conformingLp κ) reconstruction.equilibratedLp
    (reconstruction.orthogonal solution) residual (norm_upperDefectWeightLp_half_le grid.domain hh)

end

end Navier.HangingFaceFluxSource
