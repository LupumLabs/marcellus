import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.Stages
import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.Physical
import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Footprint

/-! Physical interpretation of both measured defects and of point and
quarter-period footprint observers on the common finite band. -/

namespace Navier.FreeSurfaceResponseCurl.ReciprocalGraph

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open scoped ContDiff RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

noncomputable section

variable {ι : Type} [Fintype ι]

abbrev PhaseIndex (ι : Type) := ι × Fin 2
abbrev HeightEnergy (ι : Type) [Fintype ι] := EuclideanSpace ℝ (PhaseIndex ι)

def heightCoordinates (p : Parameters) (band : Band ι) (a : Heights ι) : HeightEnergy ι :=
  WithLp.toLp 2 (fun i : PhaseIndex ι => Real.sqrt (stiffness p (band.frequency i.1)) * a i.1 i.2)

private theorem heightCoordinates_pair (p : Parameters) (band : Band ι) (a b : Heights ι) :
    inner ℝ (heightCoordinates p band b) (heightCoordinates p band a) =
      potentialPair p band a b := by
  simp only [heightCoordinates, potentialPair, PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ph _ => ?_
  have c : 0 ≤ stiffness p (band.frequency m) := (p.restoring_pos _).le
  change (Real.sqrt _ * a m ph) * (Real.sqrt _ * b m ph) = _
  rw [show Real.sqrt (stiffness p (band.frequency m)) * a m ph *
      (Real.sqrt (stiffness p (band.frequency m)) * b m ph) =
      (Real.sqrt (stiffness p (band.frequency m))) ^ 2 * a m ph * b m ph by ring,
    Real.sq_sqrt c]

private theorem heightCoordinates_sub (p : Parameters) (band : Band ι) (a b : Heights ι) :
    heightCoordinates p band (a - b) = heightCoordinates p band a - heightCoordinates p band b := by
  apply PiLp.ext
  intro i
  change Real.sqrt _ * (a i.1 i.2 - b i.1 i.2) =
    Real.sqrt _ * a i.1 i.2 - Real.sqrt _ * b i.1 i.2
  exact mul_sub _ _ _

/-- For Galerkin velocity synthesis in mass coordinates, the adjoint defect
is the difference of the two exact graph normal works. The same original
height coefficients enter both pressure evaluations. -/
theorem geometry_defect_physical {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (p : Parameters) (band : Band ι)
    (velocity : V → Transport.SlabVelocity) (smoothV : ∀ v, Transport.SmoothVelocity (velocity v))
    {ζf ζt : Horizontal → ℝ} (smoothF : ContDiff ℝ ∞ ζf) (smoothT : ContDiff ℝ ∞ ζt)
    (full filtered : V →L[ℝ] HeightEnergy ι)
    (contactF : ∀ v, full v = heightCoordinates p band (projectedFlux p band ζf (velocity v)))
    (contactT : ∀ v, filtered v = heightCoordinates p band (projectedFlux p band ζt (velocity v)))
    (v w : V) (η : Heights ι) :
    let defect := geometryDefect full filtered (WithLp.toLp 2 (v, heightCoordinates p band η))
    inner ℝ w defect.fst =
        restoringWork p band ζf η (velocity w) - restoringWork p band ζt η (velocity w) ∧
      defect.snd = heightCoordinates p band
        (projectedFlux p band ζf (velocity v) - projectedFlux p band ζt (velocity v)) := by
  constructor
  · change inner ℝ w (-(full.adjoint (heightCoordinates p band η) -
        filtered.adjoint (heightCoordinates p band η))) = _
    rw [inner_neg_right, inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, contactF, contactT, heightCoordinates_pair, heightCoordinates_pair,
      restoringWork_eq_negative_transpose p band smoothF η (smoothV w),
      restoringWork_eq_negative_transpose p band smoothT η (smoothV w)]
    ring
  · change full v - filtered v = _
    rw [contactF, contactT, heightCoordinates_sub]

/-- The energy-Riesz vector of an observer with physical phase weights ℓ.
Its norm squared is exactly ℓᵀ C⁻¹ ℓ. -/
def observerDual (p : Parameters) (band : Band ι) (weights : PhaseIndex ι → ℝ) : HeightEnergy ι :=
  WithLp.toLp 2 (fun i => weights i / Real.sqrt (stiffness p (band.frequency i.1)))

theorem observer_normalization (p : Parameters) (band : Band ι) (weights : PhaseIndex ι → ℝ)
    (a : Heights ι) :
    inner ℝ (observerDual p band weights) (heightCoordinates p band a) =
        ∑ i : PhaseIndex ι, weights i * a i.1 i.2 ∧
      ‖observerDual p band weights‖ ^ 2 =
        ∑ i : PhaseIndex ι, weights i ^ 2 / stiffness p (band.frequency i.1) := by
  constructor
  · simp only [observerDual, heightCoordinates, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have positive : 0 < stiffness p (band.frequency i.1) := p.restoring_pos _
    have c := (Real.sqrt_pos.mpr positive).ne'
    change Real.sqrt _ * a i.1 i.2 * (weights i / Real.sqrt _) = _
    field_simp [c]
  · rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖weights i / Real.sqrt (stiffness p (band.frequency i.1))‖ ^ 2 = _
    have nonnegative : 0 ≤ stiffness p (band.frequency i.1) := (p.restoring_pos _).le
    rw [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt nonnegative]

def pointWeights (p : Parameters) (band : Band ι) (x : Horizontal) (i : PhaseIndex ι) : ℝ :=
  phaseField p band i.1 i.2 x

def quarterWeights (band : Band ι) (i : PhaseIndex ι) : ℝ :=
  if i.2 = 0 then Real.sqrt 2 * GraphHeightUpdate.quarterMultiplier (band.frequency i.1).wavevector else 0

theorem pointObserver_denotes (p : Parameters) (band : Band ι) (a : Heights ι) (x : Horizontal) :
    inner ℝ (observerDual p band (pointWeights p band x)) (heightCoordinates p band a) =
      surface p band a x := by
  rw [(observer_normalization p band _ a).1, surface_eq_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ph _ => mul_comm _ _

theorem quarterObserver_denotes (p : Parameters) (band : Band ι) (a : Heights ι) :
    inner ℝ (observerDual p band (quarterWeights band)) (heightCoordinates p band a) =
      (GraphHeightUpdate.quarterFootprintMetres p).mean (surface p band a) := by
  rw [(observer_normalization p band _ a).1, Fintype.sum_prod_type]
  unfold surface
  rw [GraphHeightUpdate.quarterFootprintMetres_bandHeight]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [GraphHeightUpdate.height_origin]
  simp [quarterWeights]
  ring

/-- A physical height observer may use the filtered geometry when the
displayed error budget fits its squared tolerance in metres. -/
theorem phase_observer_error_bound {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (p : Parameters) (band : Band ι) (K : V →L[ℝ] V)
    (viscosity : ∀ v, 0 ≤ inner ℝ v (K v)) (full filtered : V →L[ℝ] HeightEnergy ι)
    (D : ℝ) (duration : 0 ≤ D) (old : EnergyState V (HeightEnergy ι))
    (wind f t : Fin 2 → EnergyState V (HeightEnergy ι))
    (hf : Stages K full D old wind f) (ht : Stages K filtered D old wind t)
    (aF aT : Heights ι)
    (endF : (f 1).snd = heightCoordinates p band aF) (endT : (t 1).snd = heightCoordinates p band aT)
    (weights : PhaseIndex ι → ℝ) :
    (∑ i : PhaseIndex ι, weights i * (aF i.1 i.2 - aT i.1 i.2)) ^ 2 ≤
      4 * (∑ i : PhaseIndex ι, weights i ^ 2 / stiffness p (band.frequency i.1)) *
        (D ^ 2 * ((3 / 4 : ℝ) * rateDefectSquare full filtered (t 0) +
          (1 / 4 : ℝ) * rateDefectSquare full filtered (t 1))) := by
  have budget := (radau_geometry_error_bound K viscosity full filtered D duration old wind f t hf ht
    (observerDual p band weights)).2
  have difference : (f 1 - t 1).snd = heightCoordinates p band (aF - aT) := by
    rw [WithLp.sub_snd, endF, endT, heightCoordinates_sub]
  rw [difference, (observer_normalization p band weights (aF - aT)).1,
    (observer_normalization p band weights (aF - aT)).2] at budget
  exact budget

end
end Navier.FreeSurfaceResponseCurl.ReciprocalGraph
