import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.Physical

/-! Contact with the actual stored dense height and ambient three-component
velocity, and with the finite signed source height-impulse quadrature. -/

namespace Navier.FreeSurfaceResponseCurl.ReciprocalGraph

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open GraphFlux (graphFlux graphFlux_flat)
open GraphWindImpulse (Trajectory startSeconds)
open scoped BigOperators ContDiff Interval

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

noncomputable section

theorem receiptGraph_smooth (c : Trajectory) (θ : ℝ) : ContDiff ℝ ∞ (c.graph θ) :=
  GraphFlux.physicalHeight_smooth c.parameters _

theorem receiptVelocity_smooth (c : Trajectory) (θ : ℝ) : Transport.SmoothVelocity (c.velocity θ) :=
  Projection.activeVelocity_smooth _ _ _

theorem receipt_mismatch (c : Trajectory) (a : Heights (Fin 3)) (θ : ℝ) :
    mismatch c.parameters responseBand (c.graph θ) a (c.velocity θ) =
      normalizedMean c.parameters (fun x =>
        pressure c.parameters responseBand a x * GraphHeightUpdate.rate c θ x) := by
  simp only [mismatch, GraphHeightUpdate.rate, graphFlux_flat]

/-- The original ambient velocity, graph and both normalized phases reach
the finite Galerkin work pairing at any physical receipt time. -/
theorem receipt_wet_contact (c : Trajectory)
    (clearance : 2 * GraphWindImpulse.heightCap c ^ 2 < c.parametersQ.depth ^ 2) {t : ℝ}
    (inside : t ∈ Set.Icc (startSeconds c) (startSeconds c + wordValue c.receipt.duration.bits.val))
    (a : Heights (Fin 3)) :
    let u := GraphKinetic.storedVelocity c.receipt c.admitted (t - startSeconds c)
    let ζ := GraphKinetic.storedGraph c.receipt c.admitted (t - startSeconds c)
    (∀ x, -c.parameters.physical.1.depth < ζ x) ∧
      (restoringWork c.parameters responseBand 0 a u +
        potentialPair c.parameters responseBand a (projectedFlux c.parameters responseBand ζ u) =
          normalizedMean c.parameters (fun x => pressure c.parameters responseBand a x *
            GraphHeightUpdate.rate c ((t - startSeconds c) / c.duration) x)) ∧
      (restoringWork c.parameters responseBand ζ a u +
        potentialPair c.parameters responseBand a (projectedFlux c.parameters responseBand ζ u) = 0) := by
  dsimp only
  refine ⟨GraphHeightUpdate.wet_on_originalSeconds c clearance inside, ?_, ?_⟩
  · rw [← c.graph_stored, ← c.velocity_stored, flat_restoring_defect _ _
      (receiptGraph_smooth c _) _ (receiptVelocity_smooth c _), receipt_mismatch]
  · rw [← c.graph_stored, ← c.velocity_stored]
    exact matched_restoring_cancels _ _ (receiptGraph_smooth c _) _ (receiptVelocity_smooth c _)

/-- The source graph-minus-lid pressure work also pairs with the negative
divergence of the actual excess horizontal water-column discharge. -/
theorem receipt_mismatch_column (c : Trajectory) (a : Heights (Fin 3)) (θ : ℝ) :
    mismatch c.parameters responseBand (c.graph θ) a (c.velocity θ) =
      normalizedMean c.parameters (fun x => -pressure c.parameters responseBand a x *
        ∑ j : Fin 2, horizontalPartial (fun y => GraphHeightUpdate.excessColumn c θ y j) x j) := by
  rw [receipt_mismatch]
  congr 1
  funext x
  rw [GraphHeightUpdate.rate_eq_neg_divergence]
  ring

/-- Test the recorded full signed height impulse against a fixed physical
gravity-capillary pressure on the original retained band. -/
def recordedMoment (c : Trajectory) (a : Heights (Fin 3)) : ℝ :=
  potentialPair c.parameters responseBand a (fun m ph => GraphHeightUpdate.phaseVector
    (GraphHeightUpdate.spectrum c) (responseBand.frequency m).wavevector ph)

theorem recordedMoment_physical (c : Trajectory) (a : Heights (Fin 3)) :
    recordedMoment c a = normalizedMean c.parameters (fun x =>
      pressure c.parameters responseBand a x * GraphHeightUpdate.impulse c x) := by
  have field : Continuous (GraphHeightUpdate.impulse c) := by
    rw [← GraphHeightUpdate.physical_spectrum c]
    exact (GraphFlux.Spectrum.denote_continuous _).comp (continuous_id.const_smul _)
  rw [recordedMoment, ← physical_projection_pair _ _ _ field]
  congr 1
  funext m ph
  rw [GraphHeightUpdate.phaseVector_projection c _ (responseBand.frequency m).nonzero ph]
  change _ = normalizedMean c.parameters (fun x =>
    GraphHeightUpdate.impulse c x * phaseField c.parameters responseBand m ph x)
  congr 1
  funext x
  congr 2
  apply PiLp.ext
  intro j
  by_cases same : j = ph <;> simp [phase, GraphFlux.ExactSpectrum.phases, same]

/-- The work of a fixed pressure test on the original height impulse is the
finite signed Newton-Cotes moment of the actual source graph-minus-lid rates. -/
theorem recordedMoment_quadrature (c : Trajectory) (a : Heights (Fin 3)) :
    recordedMoment c a =
      ∑ i : GraphHeightUpdate.Node c,
        ((c.duration * GraphHeightUpdate.weight c i : ℚ) : ℝ) *
          mismatch c.parameters responseBand (c.graph (GraphHeightUpdate.node c i))
            a (c.velocity (GraphHeightUpdate.node c i)) := by
  open GraphHeightUpdate in
  have quadrature (x : Horizontal) : impulse c x =
      ∑ i : Node c, ((c.duration * weight c i : ℚ) : ℝ) * rate c (node c i) x := by
    have h := congrArg Complex.re (value_spectrum c x)
    simpa only [GraphHeightUpdate.spectrum, map_sum, map_mul, Complex.re_sum, GraphFlux.ExactSpectrum.value_rational,
      value_sampleRate, ← Complex.ofReal_mul, Complex.ofReal_re, Rat.cast_mul] using h.symm
  have continuousRate (i : GraphHeightUpdate.Node c) :
      Continuous (fun x => GraphHeightUpdate.rate c (GraphHeightUpdate.node c i) x) := by
    let θ : ℝ := GraphHeightUpdate.node c i
    have g := GraphKinetic.graphFlux_continuous (receiptGraph_smooth c θ)
      (fun a => (receiptVelocity_smooth c θ a).continuous)
    have l := GraphKinetic.graphFlux_continuous
      (show ContDiff ℝ ∞ (0 : Horizontal → ℝ) from contDiff_const)
      (fun a => (receiptVelocity_smooth c θ a).continuous)
    rw [show graphFlux (c.velocity θ) 0 = (fun x => c.velocity θ 0 x 2) from funext (graphFlux_flat _)] at l
    exact g.sub l
  have q : Continuous (pressure c.parameters responseBand a) := surface_continuous c.parameters responseBand
    (fun m ph => stiffness c.parameters (responseBand.frequency m) * a m ph)
  rw [recordedMoment_physical]
  simp only [receipt_mismatch]
  have rewrite (x : Horizontal) : pressure c.parameters responseBand a x * GraphHeightUpdate.impulse c x =
      ∑ i : GraphHeightUpdate.Node c,
        ((c.duration * GraphHeightUpdate.weight c i : ℚ) : ℝ) *
          (pressure c.parameters responseBand a x * GraphHeightUpdate.rate c (GraphHeightUpdate.node c i) x) := by
    rw [quadrature, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [rewrite]
  have continuousWork (i : GraphHeightUpdate.Node c) : Continuous (fun x =>
      ((c.duration * GraphHeightUpdate.weight c i : ℚ) : ℝ) * (pressure c.parameters responseBand a x *
        GraphHeightUpdate.rate c (GraphHeightUpdate.node c i) x)) := (q.mul (continuousRate i)).const_mul _
  rw [mean_sum _ _ continuousWork]
  exact Finset.sum_congr rfl fun i _ => GraphKinetic.normalizedMean_const_mul _ _ _

end
end Navier.FreeSurfaceResponseCurl.ReciprocalGraph
