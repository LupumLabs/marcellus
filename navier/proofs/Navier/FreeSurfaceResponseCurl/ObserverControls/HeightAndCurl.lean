import Navier.FreeSurfaceResponseCurl.VolumeControl
import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.ObserverIntervals
import Navier.FreeSurfaceResponseCurl.WetVolume.Readout

/-! Full-depth curl invisible to height and mid-depth curl readouts. -/

namespace Navier.FreeSurfaceResponseCurl.ObserverControls

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open FreeSurfaceCellCertificate FreeSurfaceModeTraction ReciprocalGraph
open Navier.FreeSurfaceResponseVerticalEnstrophy (horizontalVelocity)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable {ι : Type} [Fintype ι]

theorem flat_height_observers (p : Parameters) (band : Band ι) (obs : HeightObserver) :
    obs.measure p band (fun _ _ => 0) = 0 := by
  rw [← obs.observe, (observer_normalization p band _ _).1]
  simp

/-- Both height observers give zero on a sine-only surface. -/
theorem sine_height_observers (p : Parameters) (band : Band ι) (obs : HeightObserver)
    (a : Heights ι) (sineOnly : ∀ i, a i 0 = 0) : obs.measure p band a = 0 := by
  rw [← obs.observe, (observer_normalization p band _ _).1]
  apply Finset.sum_eq_zero
  intro i _
  by_cases cosine : i.2 = 0
  · rw [cosine, sineOnly, mul_zero]
  · cases obs <;> simp [HeightObserver.weights, quarterWeights, cosine]

/-- The catalogue `[1,0]` cosine with transverse amplitudes `(1, 2, 2)` in order `4/3`. -/
def transverseShear (p : Parameters) : Transport.SlabVelocity :=
  Navier.FreeSurfaceResponseCurl.physicalVelocity p 0 (Controls.cosineMode Controls.blindPolynomial)

theorem vertical_component_zero (p : Parameters) (z : ℝ) (x : Horizontal) : transverseShear p z x 2 = 0 := by
  simp [transverseShear, Navier.FreeSurfaceResponseCurl.physicalVelocity, Navier.FreeSurfaceResponse.physicalHeight,
    bandHeight, height_apply, evaluateDepth, Matrix.cons_val_two]

theorem flat_flux_zero (p : Parameters) (x : Horizontal) : GraphFlux.graphFlux (transverseShear p) 0 x = 0 := by
  rw [GraphFlux.graphFlux_flat, vertical_component_zero]

/-- Flat height and zero mid-depth curl coexist with positive full-depth mean-square curl. -/
theorem flat_height_positive_volume_curl (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (band : Band ι) :
    (∀ obs : HeightObserver, obs.measure p band (fun _ _ => 0) = 0) ∧
      (∀ x, GraphFlux.graphFlux (transverseShear p) 0 x = 0) ∧
      (∀ x axis, VolumeControl.curlFromRest p (-(1 / 2)) x axis = 0) ∧
      (∑ axis : Fin 3, VolumeMean.volumeMeanSquare p (fun z x => VolumeControl.curlFromRest p z x axis)) =
        338 / 105 ∧
      0 < (∑ axis : Fin 3, VolumeMean.volumeMeanSquare p (fun z x => VolumeControl.curlFromRest p z x axis)) := by
  obtain ⟨mid, _, volume⟩ := VolumeControl.mid_depth_curl_blind_plane p depth fundamental
  exact ⟨flat_height_observers p band, flat_flux_zero p, mid, volume, volume ▸ (by norm_num)⟩

theorem quarter_depth_horizontal_velocity (p : Parameters) (fundamental : p.fundamental = 1) :
    transverseShear p (p.physical.1.depth * (1 / 4) - p.physical.1.depth) 0 1 = Real.sqrt 2 / 16 := by
  have profile : (realPolynomial Controls.blindPolynomial).eval (4 : ℝ)⁻¹ = 1 / 16 := by
    rw [(Controls.blindPolynomial_values _).1]
    norm_num
  change horizontalVelocity p (evaluateDepth (differentiateDepth 0))
    (evaluateDepth (Controls.cosineMode Controls.blindPolynomial))
    (depthCoordinate p (p.physical.1.depth * (1 / 4) - p.physical.1.depth)) 1 0 = _
  rw [depthCoordinate_at]
  simp [horizontalVelocity, Navier.FreeSurfaceResponse.physicalHeight, bandHeight, GraphHeightUpdate.height_origin,
    Fin.sum_univ_three, horizontalCoefficient, evaluateDepth, differentiateDepth, Controls.cosineMode,
    perpendicular, wave, catalogue_words, fundamental, phaseTurn_apply, Matrix.cons_val_two,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]
  rw [profile]
  ring

theorem quarter_depth_positive_horizontal_curl (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) :
    VolumeControl.curlFromRest p (p.physical.1.depth * (1 / 4) - p.physical.1.depth) 0 0 =
      Real.sqrt 2 / 4 := by
  have slope : ((realPolynomial Controls.blindPolynomial).derivative).eval (4 : ℝ)⁻¹ = -(1 / 4) := by
    have value := (Controls.blindPolynomial_values (1 / 4)).2
    norm_num at value
    simpa only [realPolynomial, Polynomial.derivative_map, one_div] using value
  unfold VolumeControl.curlFromRest
  rw [cartesianCurl_eq, cartesianCurl_eq, depthCoordinate_at]
  simp [Navier.FreeSurfaceResponse.physicalHeight,
    bandHeight, GraphHeightUpdate.height_origin, Fin.sum_univ_three, depthCoefficient, modalCoefficient,
    poloidalDifference, evaluateDepth, differentiateDepth, Controls.cosineMode, perpendicular, wave,
    catalogue_words, depth, fundamental, phaseTurn_apply, Matrix.cons_val_two,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]
  rw [slope]
  ring

/-- The two height readings and mid-depth curl RMS give no finite
multiplicative bound on the full-depth mean-square curl of this field. -/
theorem no_height_plane_curl_bound (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (band : Band ι) (C : ℝ) :
    let h : Heights ι := fun _ _ => 0
    let curl := VolumeControl.curlFromRest p
    ¬ (∑ i : Fin 3, VolumeMean.volumeMeanSquare p (fun z x => curl z x i)) ≤
      C * (|HeightObserver.origin.measure p band h| + |HeightObserver.square.measure p band h| +
        WetVolume.curlRms p (curl (-(1 / 2)))) := by
  intro h curl
  obtain ⟨height, _, plane, _, positive⟩ := flat_height_positive_volume_curl p depth fundamental band
  have planeRms : WetVolume.curlRms p (curl (-(1 / 2))) = 0 := by
    have allZero : (fun x => ∑ i, curl (-(1 / 2)) x i ^ 2) = 0 := by
      funext x
      simp only [curl, plane, zero_pow two_ne_zero, Finset.sum_const_zero, Pi.zero_apply]
    rw [WetVolume.curlRms, allZero]
    simp [normalizedMean, patchMean]
  rw [show HeightObserver.origin.measure p band h = 0 from height _,
    show HeightObserver.square.measure p band h = 0 from height _, planeRms]
  simpa only [abs_zero, add_zero, mul_zero] using not_le.mpr positive

end
end Navier.FreeSurfaceResponseCurl.ObserverControls
