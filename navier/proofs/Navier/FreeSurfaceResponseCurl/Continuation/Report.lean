import Navier.FreeSurfaceResponseCurl.Continuation.Enstrophy
import Navier.FreeSurfaceResponseCurl.Continuation.ObservableHeight
import Navier.FreeSurfaceResponseCurl.Continuation.QuadraticBounds

/-! Physical quantities and signed enclosures at the second split endpoint. -/

namespace Navier.FreeSurfaceResponseCurl.Continuation

open Navier.FreeSurfaceResponse Projection Transport
open NavierFreeSurfaceResponseSource.free_surface.response (Method)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

structure EndpointReport where
  heightMeanSquare : ℚ
  enstrophyDelta : Quadratic

def StagePair.endpointReport (pair : StagePair) (method : Method)
    (h k₀ : ℚ) (order : Order) (dt : ℚ) (g : KickRates) : EndpointReport :=
  let a := pair.reset (lastStage method)
  let b := pair.radical (lastStage method)
  ⟨nativeHeightMse b,
    (carriedEnstrophy h k₀ order dt a.velocity b.velocity g).sub
      (resetEnstrophy h k₀ order dt a.velocity g.atRational)⟩

def EndpointReport.heightWords (report : EndpointReport) : ℤ × ℤ :=
  outwardQ96 report.heightMeanSquare report.heightMeanSquare

def graphMse (p : Parameters) (a b : StageState) : ℝ :=
  normalizedMean p (fun x => (carriedGraph p a b x - resetGraph p a x) ^ 2)

def physicalEnstrophyDelta (p : Parameters) (order : Order) (dt : ℚ) (a b : StageState) (g : KickRates) : ℝ :=
  meanEnstrophy p (secondKickVelocity p order dt a.velocity b.velocity g) -
    meanEnstrophy p (resetKickVelocity p order dt a.velocity g.atRational)

structure EndpointReport.Correct (report : EndpointReport) (p : Parameters)
    (order : Order) (dt : ℚ) (a b : StageState) (g : KickRates) : Prop where
  carryProjection : ∀ test : RealRate,
    kineticPair p (activeVelocity p order test) (g.acceleration p order) =
      kineticPair p (activeVelocity p order test) (convectiveAcceleration (phaseVelocity p order a.velocity b.velocity))
  resetProjection : ∀ test : RealRate,
    kineticPair p (activeVelocity p order test) (projectedAcceleration p order g.atRational) =
      kineticPair p (activeVelocity p order test) (convectiveAcceleration (rationalVelocity p order a.velocity))
  carryUpdate : secondKickVelocity p order dt a.velocity b.velocity g = fun z x i =>
    phaseVelocity p order a.velocity b.velocity z x i + (dt : ℝ) * g.acceleration p order z x i
  resetUpdate : resetKickVelocity p order dt a.velocity g.atRational = fun z x i =>
    rationalVelocity p order a.velocity z x i + (dt : ℝ) * projectedAcceleration p order g.atRational z x i
  carryGraph :
    carriedGraph p (a.kick dt g.rational) (b.kick dt g.radical) = carriedGraph p a b
  heightValue : (report.heightMeanSquare : ℝ) = graphMse p a b
  heightSign : compare report.heightMeanSquare 0 = compare (graphMse p a b) 0
  heightBounds : decodeQ96 report.heightWords.1 ≤ graphMse p a b ∧ graphMse p a b ≤ decodeQ96 report.heightWords.2
  enstrophyValue : report.enstrophyDelta.denote = physicalEnstrophyDelta p order dt a b g
  enstrophySign : report.enstrophyDelta.sign = compare (physicalEnstrophyDelta p order dt a b g) 0
  enstrophyBounds : decodeQ96 report.enstrophyDelta.q96.1 ≤ physicalEnstrophyDelta p order dt a b g ∧
    physicalEnstrophyDelta p order dt a b g ≤ decodeQ96 report.enstrophyDelta.q96.2

private theorem compare_rat_cast (q : ℚ) : compare q 0 = compare (q : ℝ) 0 := by
  symm
  cases h : compare q 0 with
  | lt => exact compare_lt_iff_lt.mpr (by exact_mod_cast compare_lt_iff_lt.mp h)
  | eq => exact compare_eq_iff_eq.mpr (by exact_mod_cast compare_eq_iff_eq.mp h)
  | gt => exact compare_gt_iff_gt.mpr (by exact_mod_cast compare_gt_iff_gt.mp h)

/-- The last-stage native report measures the physical snapshots after
their respective weak Galerkin updates. -/
theorem StagePair.endpointReport_correct (pair : StagePair) (method : Method)
    (p : Parameters) (h k₀ : ℚ) (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (order : Order) (dt : ℚ) (g : KickRates)
    (fit : g.Fits h k₀ order (pair.reset (lastStage method)).velocity (pair.radical (lastStage method)).velocity) :
    (pair.endpointReport method h k₀ order dt g).Correct p order dt
      (pair.reset (lastStage method)) (pair.radical (lastStage method)) g := by
  let a := pair.reset (lastStage method)
  let b := pair.radical (lastStage method)
  let report := pair.endpointReport method h k₀ order dt g
  have heightValue : (report.heightMeanSquare : ℝ) = graphMse p a b := nativeHeightMse_eq p a b
  have enstrophyValue : report.enstrophyDelta.denote = physicalEnstrophyDelta p order dt a b g := by
    change ((carriedEnstrophy h k₀ order dt a.velocity b.velocity g).sub
      (resetEnstrophy h k₀ order dt a.velocity g.atRational)).denote = _
    rw [Quadratic.denote_sub, carriedEnstrophy_eq p h k₀ hh hk, resetEnstrophy_eq p h k₀ hh hk]
    rfl
  refine {
    carryProjection := secondKick_kineticProjection p h k₀ hh hk order a.velocity b.velocity g fit
    resetProjection := kineticProjection_of_fitsRate p h k₀ hh hk order a.velocity g.atRational fit.rational
    carryUpdate := secondKickVelocity_eq p order dt a.velocity b.velocity g
    resetUpdate := resetKickVelocity_eq p order dt a.velocity g.atRational
    carryGraph := carriedGraph_kick p a b dt g.rational g.radical
    heightValue := heightValue
    heightSign := ?_
    heightBounds := ?_
    enstrophyValue := enstrophyValue
    enstrophySign := ?_
    enstrophyBounds := ?_ }
  · rw [← heightValue, compare_rat_cast]
  · rw [← heightValue]
    exact outwardQ96_correct _ _ _ le_rfl le_rfl
  · rw [← enstrophyValue, Quadratic.sign_eq_compare]
  · rw [← enstrophyValue]
    exact report.enstrophyDelta.q96_correct

end
end Navier.FreeSurfaceResponseCurl.Continuation
