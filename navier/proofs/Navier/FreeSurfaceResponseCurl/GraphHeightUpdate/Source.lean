import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Enclosure
import Navier.FreeSurfaceResponseCurl.GraphKinetic.Calculus
import Navier.FreeSurfaceResponseCurl.GraphKinetic.Column

/-! Exact conservation of the graph-minus-lid height correction on the original receipt interpolant. -/

namespace Navier.FreeSurfaceResponseCurl.GraphHeightUpdate

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open Navier.FreeSurfaceResponseDetail (Sector)
open GraphWindImpulse (Trajectory)
open GraphFlux (graphFlux graphFlux_flat)
open MeasureTheory
open scoped ContDiff BigOperators Interval

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

/-- The graph and lid sample the same exact ambient velocity at each time. -/
def rate (c : Trajectory) (θ : ℝ) (x : Horizontal) : ℝ :=
  graphFlux (c.velocity θ) (c.graph θ) x - c.velocity θ 0 x 2

/-- This time integral has units of metres. -/
def impulse (c : Trajectory) (x : Horizontal) : ℝ :=
  (c.duration : ℝ) * ∫ θ in (0 : ℝ)..1, rate c θ x

private def profile (c : Trajectory) (θ : ℝ) (s : Sector) : DepthPolynomials :=
  Projection.realActiveProfile c.order
    (fun sector m ph i => Trajectory.powerValue θ (c.velocityCoefficient sector m ph i)) s

private theorem velocity_eq (c : Trajectory) (θ : ℝ) :
    c.velocity θ = physicalVelocity c.parameters (profile c θ .poloidal) (profile c θ .transverse) := rfl

private theorem bed (c : Trajectory) (θ : ℝ) (m : Fin 3) (ph : Fin 2) :
    (profile c θ .poloidal m ph).eval 0 = 0 := by
  unfold profile Projection.realActiveProfile
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_eq_zero
  intro i _
  rw [Polynomial.eval_mul]
  change _ * (realPolynomial (poloidal i).polynomial).eval 0 = 0
  rw [realPolynomial, Polynomial.eval_zero_map, (poloidal i).bottom, map_zero, mul_zero]

/-- The reconstructed Cartesian vertical velocity vanishes at the fixed
bed at every time, including between stored stage words. -/
theorem velocity_bed_zero (c : Trajectory) (θ : ℝ) (x : Horizontal) :
    c.velocity θ (-c.parameters.physical.1.depth) x 2 = 0 := by
  rw [velocity_eq]
  exact GraphFlux.physicalVelocity_bed_vertical_zero _ _ _ (bed c θ) x

theorem rate_of_flat_graph (c : Trajectory) (θ : ℝ) (flat : c.graph θ = 0)
    (x : Horizontal) : rate c θ x = 0 := by
  rw [rate, flat, graphFlux_flat, sub_self]

private theorem graph_smooth (c : Trajectory) (θ : ℝ) : ContDiff ℝ ∞ (c.graph θ) :=
  GraphFlux.physicalHeight_smooth c.parameters _

private theorem graph_periodic (c : Trajectory) (θ : ℝ) (x : Horizontal) (j : Fin 2) :
    c.graph θ (x + c.parameters.period • Pi.single j 1) = c.graph θ x :=
  Transport.physicalHeight_periodic c.parameters _ x j

private theorem flux_continuous (c : Trajectory) :
    Continuous (fun q : ℝ × Horizontal => graphFlux (c.velocity q.1) (c.graph q.1) q.2) := by
  unfold graphFlux
  exact (GraphWindImpulse.power_on_surface_continuous c true 2).sub
    (continuous_finsetSum _ fun j _ => (GraphWindImpulse.power_on_surface_continuous c true j.castSucc).mul
      (GraphWindImpulse.slope_continuous c j))

private theorem rate_continuous (c : Trajectory) : Continuous (Function.uncurry (rate c)) :=
  (flux_continuous c).sub (GraphWindImpulse.power_on_surface_continuous c false 2)

theorem rate_mean_zero (c : Trajectory) (θ : ℝ) : normalizedMean c.parameters (rate c θ) = 0 := by
  have moving := GraphFlux.graphFlux_mean_zero c.parameters (profile c θ .poloidal)
    (profile c θ .transverse) (c.graph θ) (graph_smooth c θ) (graph_periodic c θ) (bed c θ)
  have lid := GraphFlux.graphFlux_mean_zero c.parameters (profile c θ .poloidal)
    (profile c θ .transverse) 0 contDiff_const (fun _ _ => rfl) (bed c θ)
  rw [← velocity_eq] at moving lid
  rw [show graphFlux (c.velocity θ) 0 = (fun x => c.velocity θ 0 x 2) from funext (graphFlux_flat _)] at lid
  have movingContinuous := GraphWindImpulse.continuous_slice
    (f := fun t => graphFlux (c.velocity t) (c.graph t)) (flux_continuous c) θ
  have lidContinuous := GraphWindImpulse.continuous_slice
    (f := fun t x => c.velocity t 0 x 2) (GraphWindImpulse.power_on_surface_continuous c false 2) θ
  unfold rate
  rw [GraphKinetic.normalizedMean_sub c.parameters movingContinuous lidContinuous, moving, lid, sub_zero]

private theorem integral_mean_zero (p : Parameters) {f : ℝ → Horizontal → ℝ}
    (continuousF : Continuous (Function.uncurry f)) (zeroMean : ∀ θ, normalizedMean p (f θ) = 0) :
    normalizedMean p (fun x => ∫ θ in (0 : ℝ)..1, f θ x) = 0 := by
  let integral (s : ℝ) (x : Horizontal) := ∫ θ in (0 : ℝ)..s, f θ x
  have continuousIntegral : Continuous (Function.uncurry integral) := by
    have chart : Continuous (fun q : (ℝ × Horizontal) × ℝ => (q.2, q.1.2)) :=
      continuous_snd.prodMk (continuous_snd.comp continuous_fst)
    have jointly := continuousF.comp chart
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := (0 : ℝ))
      (f := fun q : ℝ × Horizontal => fun θ : ℝ => f θ q.2) jointly continuous_fst
  have integralDerivative (s : ℝ) (x : Horizontal) :
      HasDerivAt (fun t => integral t x) (f s x) s := by
    have slice : Continuous (fun t : ℝ => (t, x)) := continuous_id.prodMk continuous_const
    have continuousRate := continuousF.comp slice
    exact intervalIntegral.integral_hasDerivAt_right (continuousRate.intervalIntegrable _ _)
      continuousRate.stronglyMeasurable.stronglyMeasurableAtFilter continuousRate.continuousAt
  have meanDerivative (s : ℝ) : HasDerivAt (fun t => normalizedMean p (integral t)) 0 s := by
    rw [← zeroMean s]
    exact GraphKinetic.normalizedMean_hasDerivAt p (f := integral) (ft := f) s
      continuousIntegral continuousF integralDerivative
  have const := is_const_of_deriv_eq_zero (fun s => (meanDerivative s).differentiableAt)
    (fun s => (meanDerivative s).deriv) 1 0
  have initial : integral 0 = 0 := by funext x; simp [integral]
  change normalizedMean p (integral 1) = 0
  rw [const, initial]
  simp [normalizedMean, patchMean_const]

/-- The rate's zero mode stays zero through exact full-cell time integration. -/
theorem impulse_mean_zero (c : Trajectory) : normalizedMean c.parameters (impulse c) = 0 := by
  unfold impulse
  rw [GraphKinetic.normalizedMean_const_mul, integral_mean_zero c.parameters (rate_continuous c) (rate_mean_zero c),
    mul_zero]

/-- The integration is over original physical seconds and the fields are
exactly the stored height and velocity polynomials of that receipt. -/
theorem impulse_eq_originalSeconds (c : Trajectory) (x : Horizontal) :
    impulse c x = ∫ t in GraphWindImpulse.startSeconds c..
        (GraphWindImpulse.startSeconds c + wordValue c.receipt.duration.bits.val),
      graphFlux (GraphKinetic.storedVelocity c.receipt c.admitted (t - GraphWindImpulse.startSeconds c))
        (GraphKinetic.storedGraph c.receipt c.admitted (t - GraphWindImpulse.startSeconds c)) x -
        GraphKinetic.storedVelocity c.receipt c.admitted (t - GraphWindImpulse.startSeconds c) 0 x 2 := by
  rw [impulse, GraphWindImpulse.physicalSeconds c (fun θ => rate c θ x)]
  simp only [rate, c.velocity_stored, c.graph_stored]

/-- The same independent rational bound certifies positive water depth at
every point of the physical clock interval. -/
theorem wet_on_originalSeconds (c : Trajectory)
    (checked : 2 * GraphWindImpulse.heightCap c ^ 2 < c.parametersQ.depth ^ 2)
    {t : ℝ} (inside : t ∈ Set.Icc (GraphWindImpulse.startSeconds c)
      (GraphWindImpulse.startSeconds c + wordValue c.receipt.duration.bits.val)) (x : Horizontal) :
    -c.parameters.physical.1.depth <
      GraphKinetic.storedGraph c.receipt c.admitted (t - GraphWindImpulse.startSeconds c) x := by
  rw [← c.graph_stored]
  apply GraphWindImpulse.wet_of_heightCap c checked _ x
  refine ⟨div_nonneg (sub_nonneg.mpr inside.1) c.duration_pos.le, (div_le_one c.duration_pos).2 ?_⟩
  rw [c.duration_word]
  linarith only [inside.2]

private abbrev DepthPoint := (ℝ × Horizontal) × ℝ

private theorem amplitude_continuous (c : Trajectory) (k : Projection.BasisIndex) :
    Continuous (fun q : DepthPoint => Trajectory.powerValue q.1.1 (c.powerCoefficient k)) := by
  unfold Trajectory.powerValue
  exact continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_fst.comp continuous_fst).pow j.val)

private theorem position_continuous : Continuous (fun q : DepthPoint => Transport.position q.2 q.1.2) := by
  unfold Transport.position
  fun_prop

private theorem velocity_continuous (c : Trajectory) (i : Fin 3) :
    Continuous (fun q : DepthPoint => c.velocity q.1.1 q.2 q.1.2 i) := by
  simp_rw [c.velocity_sum]
  apply continuous_finsetSum
  intro k _
  have hb := (Projection.indexedBasis_smooth c.parameters k i).continuous.comp position_continuous
  simp only [Function.comp_def, Transport.packed_position] at hb
  exact (amplitude_continuous c k).mul hb

private theorem horizontalGradient_sum (c : Trajectory) (θ z : ℝ) (x : Horizontal) (i : Fin 3) (j : Fin 2) :
    Stretching.cartesianGradient (c.velocity θ) z x i j.castSucc =
      ∑ k : Projection.BasisIndex, Trajectory.powerValue θ (c.powerCoefficient k) *
        Transport.derivative (fun z' x' => Projection.indexedBasis c.parameters k z' x' i) j.castSucc z x := by
  simp only [Stretching.cartesianGradient, Fin.lastCases_castSucc, horizontalPartial]
  simp_rw [c.velocity_sum]
  exact (HasDerivAt.fun_sum fun k _ =>
    (GraphKinetic.derivative_horizontal_hasDerivAt
      ((Projection.indexedBasis_smooth c.parameters k i).differentiable (by simp)) z x j).const_mul
        (Trajectory.powerValue θ (c.powerCoefficient k))).deriv

private theorem horizontalGradient_continuous (c : Trajectory) (i : Fin 3) (j : Fin 2) :
    Continuous (fun q : DepthPoint => Stretching.cartesianGradient (c.velocity q.1.1) q.2 q.1.2 i j.castSucc) := by
  simp_rw [horizontalGradient_sum]
  apply continuous_finsetSum
  intro k _
  have hb := (GraphKinetic.derivative_smooth (Projection.indexedBasis_smooth c.parameters k i) j.castSucc).continuous.comp
    position_continuous
  simp only [Function.comp_def, Transport.packed_position] at hb
  exact (amplitude_continuous c k).mul hb

private def column (c : Trajectory) (moving : Bool) (θ : ℝ) (x : Horizontal) (j : Fin 2) : ℝ :=
  GraphFlux.columnFlux c.parameters (c.velocity θ) (GraphWindImpulse.surfaceDepth c moving θ) x j

private def columnSlope (c : Trajectory) (moving : Bool) (θ : ℝ) (x : Horizontal) (j : Fin 2) : ℝ :=
  let η := GraphWindImpulse.surfaceDepth c moving θ
  (∫ z in (-c.parameters.physical.1.depth)..η x,
    Stretching.cartesianGradient (c.velocity θ) z x j.castSucc j.castSucc) +
    c.velocity θ (η x) x j.castSucc * horizontalPartial η x j

private theorem column_continuous (c : Trajectory) (moving : Bool) (j : Fin 2) :
    Continuous (fun q : ℝ × Horizontal => column c moving q.1 q.2 j) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (velocity_continuous c j.castSucc) (GraphWindImpulse.depth_continuous c moving)

private theorem columnSlope_continuous (c : Trajectory) (moving : Bool) (j : Fin 2) :
    Continuous (fun q : ℝ × Horizontal => columnSlope c moving q.1 q.2 j) := by
  apply Continuous.add (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (horizontalGradient_continuous c j.castSucc j) (GraphWindImpulse.depth_continuous c moving))
  apply (GraphWindImpulse.power_on_surface_continuous c moving j.castSucc).mul
  cases moving
  · simpa only [GraphWindImpulse.surfaceDepth, Bool.false_eq_true, if_false, horizontalPartial, Pi.zero_apply,
      deriv_const] using (continuous_const : Continuous (fun _ : ℝ × Horizontal => (0 : ℝ)))
  · exact GraphWindImpulse.slope_continuous c j

private theorem column_hasDerivAt (c : Trajectory) (moving : Bool) (θ : ℝ) (x : Horizontal) (j : Fin 2) :
    HasDerivAt (fun s : ℝ => column c moving θ (x + s • Pi.single j 1) j) (columnSlope c moving θ x j) 0 := by
  have smooth : Differentiable ℝ (GraphWindImpulse.surfaceDepth c moving θ) := by
    cases moving
    · exact differentiable_const _
    · exact (graph_smooth c θ).differentiable (by simp)
  unfold column columnSlope
  rw [velocity_eq]
  exact GraphFlux.columnFlux_hasDerivAt c.parameters (profile c θ .poloidal) (profile c θ .transverse)
    (GraphWindImpulse.surfaceDepth c moving θ) smooth x j

private theorem rate_eq_columnSlope (c : Trajectory) (θ : ℝ) (x : Horizontal) :
    rate c θ x = -∑ j : Fin 2, (columnSlope c true θ x j - columnSlope c false θ x j) := by
  have full := GraphFlux.graphFlux_eq_neg_columnDivergence c.parameters (profile c θ .poloidal)
    (profile c θ .transverse) (c.graph θ) ((graph_smooth c θ).differentiable (by simp)) (bed c θ) x
  have lid := GraphFlux.graphFlux_eq_neg_columnDivergence c.parameters (profile c θ .poloidal)
    (profile c θ .transverse) 0 (differentiable_const _) (bed c θ) x
  rw [← velocity_eq] at full lid
  simp only [graphFlux_flat] at lid
  unfold rate
  rw [full, lid]
  change (-∑ j, horizontalPartial (fun y => column c true θ y j) x j) -
    (-∑ j, horizontalPartial (fun y => column c false θ y j) x j) = _
  have derivative (moving : Bool) (j : Fin 2) :
      horizontalPartial (fun y => column c moving θ y j) x j = columnSlope c moving θ x j :=
    (column_hasDerivAt c moving θ x j).deriv
  simp only [derivative, Finset.sum_sub_distrib]
  ring

/-- Excess horizontal discharge through the moving graph, in square metres
per second for a column of unit width. -/
def excessColumn (c : Trajectory) (θ : ℝ) (x : Horizontal) (j : Fin 2) : ℝ :=
  column c true θ x j - column c false θ x j

/-- The common bed-to-lid discharge cancels, leaving the oriented integral
from the lid to the original graph at each point. -/
theorem excessColumn_eq_integral (c : Trajectory) (θ : ℝ) (x : Horizontal) (j : Fin 2) :
    excessColumn c θ x j = ∫ z in (0 : ℝ)..c.graph θ x, c.velocity θ z x j.castSucc := by
  have line : Continuous (fun z : ℝ => ((θ, x), z)) :=
    continuous_const.prodMk continuous_id
  have continuous := (velocity_continuous c j.castSucc).comp line
  change Continuous (fun z : ℝ => c.velocity θ z x j.castSucc) at continuous
  have add := intervalIntegral.integral_add_adjacent_intervals (a := -c.parameters.physical.1.depth)
    (b := 0) (c := c.graph θ x) (μ := volume) (continuous.intervalIntegrable _ _)
    (continuous.intervalIntegrable _ _)
  change (∫ z in -c.parameters.physical.1.depth..c.graph θ x, c.velocity θ z x j.castSucc) -
    (∫ z in -c.parameters.physical.1.depth..0, c.velocity θ z x j.castSucc) = _
  linarith only [add]

/-- The same instantaneous graph rate equals the conservative excess
column divergence for every normalized time. -/
theorem rate_eq_neg_divergence (c : Trajectory) (θ : ℝ) (x : Horizontal) :
    rate c θ x = -∑ j : Fin 2, horizontalPartial (fun y => excessColumn c θ y j) x j := by
  rw [rate_eq_columnSlope]
  apply congrArg Neg.neg
  exact Finset.sum_congr rfl fun j _ => ((column_hasDerivAt c true θ x j).sub
    (column_hasDerivAt c false θ x j)).deriv.symm

theorem rate_eq_originalSeconds (c : Trajectory) (t : ℝ) (x : Horizontal) :
    rate c ((t - GraphWindImpulse.startSeconds c) / c.duration) x =
      graphFlux (GraphKinetic.storedVelocity c.receipt c.admitted (t - GraphWindImpulse.startSeconds c))
        (GraphKinetic.storedGraph c.receipt c.admitted (t - GraphWindImpulse.startSeconds c)) x -
      GraphKinetic.storedVelocity c.receipt c.admitted (t - GraphWindImpulse.startSeconds c) 0 x 2 := by
  simp only [rate, c.velocity_stored, c.graph_stored]

/-- Depth-integrated graph discharge minus the lid discharge, integrated in
physical seconds. This has units of square metres. -/
def integratedExcessColumn (c : Trajectory) (x : Horizontal) (j : Fin 2) : ℝ :=
  (c.duration : ℝ) * ∫ θ in (0 : ℝ)..1, excessColumn c θ x j

/-- The integration scales both discharge components by the original clock
duration before taking divergence in physical horizontal coordinates. -/
theorem integratedExcessColumn_eq_originalSeconds (c : Trajectory) (x : Horizontal) (j : Fin 2) :
    integratedExcessColumn c x j =
      ∫ t in GraphWindImpulse.startSeconds c..
        (GraphWindImpulse.startSeconds c + wordValue c.receipt.duration.bits.val),
        ∫ z in (0 : ℝ)..GraphKinetic.storedGraph c.receipt c.admitted (t - GraphWindImpulse.startSeconds c) x,
          GraphKinetic.storedVelocity c.receipt c.admitted (t - GraphWindImpulse.startSeconds c) z x j.castSucc := by
  rw [integratedExcessColumn, GraphWindImpulse.physicalSeconds c (fun θ => excessColumn c θ x j)]
  simp only [excessColumn_eq_integral, c.velocity_stored, c.graph_stored]

private theorem integrated_hasDerivAt {f df : ℝ → Horizontal → ℝ} (j : Fin 2)
    (cf : Continuous (Function.uncurry f)) (cdf : Continuous (Function.uncurry df))
    (fd : ∀ θ x, HasDerivAt (fun s : ℝ => f θ (x + s • Pi.single j 1)) (df θ x) 0) :
    ∀ (x : Horizontal),
      HasDerivAt (fun s : ℝ => ∫ θ in (0 : ℝ)..1, f θ (x + s • Pi.single j 1))
        (∫ θ in (0 : ℝ)..1, df θ x) 0 := by
  intro x
  let shift (s : ℝ) := x + s • Pi.single j (1 : ℝ)
  have chart : Continuous (fun q : ℝ × ℝ => (q.2, shift q.1)) := by unfold shift; fun_prop
  have alongLine (s θ : ℝ) : HasDerivAt (fun t => f θ (shift t)) (df θ (shift s)) s := by
    have localDerivative := fd θ (shift s)
    have centered := localDerivative.comp_of_eq s ((hasDerivAt_id' s).sub_const s) (sub_self s).symm
    have translate (t : ℝ) : shift s + (t - s) • Pi.single j (1 : ℝ) = shift t := by
      unfold shift
      rw [add_assoc, ← add_smul, show s + (t - s) = t by ring]
    simpa only [Function.comp_def, translate, mul_one] using centered
  have integrated := GraphKinetic.movingInterval_hasDerivAt (a := (0 : ℝ))
    (f := fun s θ => f θ (shift s)) (ft := fun s θ => df θ (shift s))
    (top := fun _ => 1) (cf.comp chart) (cdf.comp chart) alongLine continuous_const (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  simpa only [shift, zero_smul, add_zero, mul_zero] using integrated

private theorem integratedColumn_partial (c : Trajectory) (x : Horizontal) (j : Fin 2) :
    horizontalPartial (fun y => integratedExcessColumn c y j) x j =
      (c.duration : ℝ) * ∫ θ in (0 : ℝ)..1, columnSlope c true θ x j - columnSlope c false θ x j := by
  have deriv := integrated_hasDerivAt
    (f := fun θ y => column c true θ y j - column c false θ y j)
    (df := fun θ y => columnSlope c true θ y j - columnSlope c false θ y j) j
    ((column_continuous c true j).sub (column_continuous c false j))
    ((columnSlope_continuous c true j).sub (columnSlope_continuous c false j))
    (fun θ y => (column_hasDerivAt c true θ y j).sub (column_hasDerivAt c false θ y j)) x
  exact (deriv.const_mul (c.duration : ℝ)).deriv

/-- The full-cell correction is the negative horizontal divergence of the
time integral of the excess bed-to-graph discharge. -/
theorem impulse_eq_neg_divergence (c : Trajectory) (x : Horizontal) :
    impulse c x = -∑ j : Fin 2, horizontalPartial (fun y => integratedExcessColumn c y j) x j := by
  simp only [impulse, rate_eq_columnSlope, integratedColumn_partial, intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_finsetSum]
  · rw [mul_neg, Finset.mul_sum]
  · intro j _
    exact (((columnSlope_continuous c true j).sub (columnSlope_continuous c false j)).comp
      (show Continuous (fun θ : ℝ => (θ, x)) by fun_prop)).intervalIntegrable _ _

end
end Navier.FreeSurfaceResponseCurl.GraphHeightUpdate
