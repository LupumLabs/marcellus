import Navier.FreeSurfaceResponseCurl.GraphMechanical.Bounds
import Navier.FreeSurfaceResponseCurl.GraphMechanical.EnclosureBounds
import Navier.FreeSurfaceResponseCurl.GraphMechanical.SpectrumMean

/-! Certified enclosure of the true graph storage and work by the shifted
exact proxy centers. The products in the work radii are recomputed spectra. -/

namespace Navier.FreeSurfaceResponseCurl.GraphMechanical

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private def workEnvelopes (o : Operands) :
    WorkEnvelopes o.velocity o.graph o.graphRate o.stress.applied where
  q := o.stress.slopeCap
  slopeRate := spectrumL1 (slopeRate o)
  loadVelocity := spectrumL1 (loadPower o)
  laplacianFlux := spectrumL1 (laplacianFlux o)
  hessianFlux := spectrumL1 (hessianFlux o)
  laplacianSlip := spectrumL1 (laplacianSlip o)
  hessianSlip := spectrumL1 (hessianSlip o)
  q_le := o.stress.slopeSquare_le
  slopeRate_le := fun x => abs_le_spectrumL1 (value_slopeRate o x)
  loadVelocity_le := fun x => by
    rw [← loadPowerDensity_eq o x]
    exact abs_le_spectrumL1 (value_loadPower o x)
  laplacianFlux_le := fun x => abs_le_spectrumL1 (value_laplacianFlux o x)
  hessianFlux_le := fun x => abs_le_spectrumL1 (value_hessianFlux o x)
  laplacianSlip_le := fun x => abs_le_spectrumL1 (value_laplacianSlip o x)
  hessianSlip_le := fun x => abs_le_spectrumL1 (value_hessianSlip o x)

private theorem areaErrorQ_cast (M : ℚ) : (areaErrorQ M : ℝ) = areaError (M : ℝ) := by
  unfold areaErrorQ areaError
  push_cast
  ring

private theorem slopeErrorQ_cast (M : ℚ) : (slopeErrorQ M : ℝ) = slopeError (M : ℝ) := by
  unfold slopeErrorQ slopeError
  push_cast
  ring

private theorem hessianErrorQ_cast (M : ℚ) : (hessianErrorQ M : ℝ) = hessianError (M : ℝ) := by
  unfold hessianErrorQ hessianError
  push_cast
  ring

private theorem surface_bound_cast (o : Operands) :
    let proxy := physicalLedger .polynomial o
    let exact_ := physicalLedger .exact o
    proxy.capillaryEnergy - (energyError o : ℝ) ≤ exact_.capillaryEnergy ∧
    exact_.capillaryEnergy ≤ proxy.capillaryEnergy ∧
    |exact_.capillaryRate - proxy.capillaryRate| ≤ (rateError o : ℝ) ∧
    |exact_.windWork - proxy.windWork| ≤ (windError o : ℝ) ∧
    |exact_.tractionDefectWork - proxy.tractionDefectWork| ≤ (tractionError o : ℝ) ∧
    |exact_.surfaceKinematicWork - proxy.surfaceKinematicWork| ≤ (kinematicError o : ℝ) := by
  have h := surfaceWork_bounds o.p (velocity_smooth o) o.pressure_smooth.continuous
    (graph_smooth o) (graphRate_smooth o) (fun i => (applied_smooth o i).continuous) (workEnvelopes o)
  simpa only [physicalLedger, energyError, rateError, windError, tractionError, kinematicError,
    Rat.cast_mul, Rat.cast_add, capillaryWeight_cast, areaErrorQ_cast, slopeErrorQ_cast,
    hessianErrorQ_cast, workEnvelopes] using h

private theorem physicalIntervals_eq (o : Operands) :
    physicalIntervals o = (physicalLedger .polynomial o).zipWith
      (fun c (shift : ℚ × ℚ) => (c + (shift.1 : ℝ), c + (shift.2 : ℝ))) (intervalShifts o) := by
  rw [← spectra_mean]
  rfl

private theorem encloses_exact (x : ℝ) :
    Encloses (x + ((0 : ℚ) : ℝ), x + ((0 : ℚ) : ℝ)) x := by
  simp [Encloses]

private theorem encloses_below {center truth : ℝ} {radius : ℚ}
    (lo : center - (radius : ℝ) ≤ truth) (hi : truth ≤ center) :
    Encloses (center + ((-radius : ℚ) : ℝ), center + ((0 : ℚ) : ℝ)) truth := by
  simpa only [Encloses, Rat.cast_neg, Rat.cast_zero, add_zero, sub_eq_add_neg] using And.intro lo hi

private theorem encloses_symmetric {center truth : ℝ} {radius : ℚ}
    (difference : |truth - center| ≤ (radius : ℝ)) :
    Encloses (center + ((-radius : ℚ) : ℝ), center + (radius : ℝ)) truth := by
  rw [abs_le] at difference
  simp only [Encloses, Rat.cast_neg]
  exact ⟨by linarith [difference.1], by linarith [difference.2]⟩

/-- Each real interval encloses the corresponding physical ledger term
before the signed Q96 rounding is applied. -/
theorem physical_bounds (o : Operands) :
    Ledger.Rel Encloses (physicalIntervals o) (physicalLedger .exact o) := by
  let proxy := physicalLedger .polynomial o
  let exact_ := physicalLedger .exact o
  obtain ⟨energyLower, energyUpper, rate, wind, traction, kinematic⟩ := surface_bound_cast o
  have totalEnergyGap :
      exact_.totalEnergy - proxy.totalEnergy = exact_.capillaryEnergy - proxy.capillaryEnergy := by
    dsimp only [exact_, proxy, physicalLedger]
    ring
  have totalRateGap :
      exact_.totalRate - proxy.totalRate = exact_.capillaryRate - proxy.capillaryRate := by
    dsimp only [exact_, proxy, physicalLedger]
    ring
  rw [physicalIntervals_eq]
  constructor
  · exact encloses_exact proxy.gravityEnergy
  · exact encloses_below energyLower energyUpper
  · apply encloses_below
    · linarith [totalEnergyGap, energyLower]
    · linarith [totalEnergyGap, energyUpper]
  · exact encloses_exact proxy.gravityRate
  · exact encloses_symmetric rate
  · apply encloses_symmetric
    rwa [totalRateGap]
  · exact encloses_symmetric wind
  · exact encloses_symmetric traction
  · exact encloses_symmetric kinematic
  · exact encloses_exact proxy.dissipation
  · exact encloses_exact proxy.linearBulkWork
  · exact encloses_exact proxy.advectiveBulkWork
  · exact encloses_exact proxy.kineticSurfaceSlip

end
end Navier.FreeSurfaceResponseCurl.GraphMechanical
