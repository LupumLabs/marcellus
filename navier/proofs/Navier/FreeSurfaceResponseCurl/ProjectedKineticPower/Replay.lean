import Navier.FreeSurfaceResponseCurl.ProjectedKineticPower.WeakLoad
import Navier.FreeSurfaceResponseCurl.WetVolume.Ldl
import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.Certificate

/-! Prescribed advective loads, mass-dual norms, and the residual after
recomputing convection on the corrected stored stages. -/

namespace Navier.FreeSurfaceResponseCurl.ProjectedKineticPower

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open Navier.FreeSurfaceResponse.ResidualWords (rationalWord rationalWord_cast)
open NavierReciprocalGraphDecisionSource (weight weight_words)
open ReciprocalGraph
open ResidualPolynomial (RationalParameters)
open GraphFlux (ExactSpectrum)
open GraphFlux.ExactSpectrum (value)
open Transport (SlabVelocity)
open WetVolume
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section

variable {ν κ : Type}

/-- The exact weak load's rational and radical limbs are enclosed before
being subtracted from the wind operands of the audit. -/
def loadBounds (p : RationalParameters) (r : ExactSpectrum) (basis : CartesianBasis ν)
    (A : VelocityProfiles) (rootTwo : Bounds) (n : ν) : Bounds :=
  Interval.embed rootTwo (weakLoadWord p r basis A n)

theorem loadBounds_contains (p : RationalParameters) (r : ExactSpectrum) (basis : CartesianBasis ν)
    (A : VelocityProfiles) (rootTwo : Bounds) (root : rootTwo.Contains (Real.sqrt 2)) (n : ν) :
    (loadBounds p r basis A rootTwo n).Contains (weakLoad p r basis A n) :=
  Interval.embed_contains rootTwo root _

section Finite

variable [Fintype ν] [Fintype κ]

local notation "V" => Coordinates ν
local notation "H" => Coordinates κ
local notation "Z" => EnergyState V H

def storedVelocity (words : StateWords ν κ) : ν → ℚ :=
  fun n => rationalWord (words.velocity n).val

omit [Fintype ν] [Fintype κ] in
theorem storedVelocity_decode (words : StateWords ν κ) :
    velocityWords (storedVelocity words) = words.decode.fst := by
  apply PiLp.ext
  intro n
  exact rationalWord_cast (words.velocity n).val

def storedStageForce (p : RationalParameters) (r : ExactSpectrum) (basis : CartesianBasis ν)
    (words : StateWords ν κ) : V :=
  stageWeakLoad p r basis (storedVelocity words)

omit [Fintype κ] in
/-- The same stored velocity supplies both the test contraction and the
advecting field. The theorem applies to either set of stage words. -/
theorem storedStageForce_own_power (p : RationalParameters) (r : ExactSpectrum) (eta : Horizontal → ℝ)
    (top : ∀ x, value (p.parameters.fundamental • x) r = (depthCoordinate p.parameters (eta x) : ℂ))
    (basis : CartesianBasis ν) (words : StateWords ν κ) :
    inner ℝ words.decode.fst (storedStageForce p r basis words) = GraphKinetic.advectiveBulk
      p.parameters (WetVolume.velocity (basis.field p.parameters) words.decode.fst) eta := by
  simpa only [storedStageForce, storedVelocity_decode] using
    stageWeakLoad_own_power p r eta top basis (storedVelocity words)

/-- Both the prescribed replay and the recomputed residual use the same
weak momentum sign, with the two different stage-load evaluations. -/
def effectiveWind (wind force : Fin 2 → V) : Fin 2 → V := fun j => wind j - force j

theorem replay_residual_update (s : Metric V H) (K : V →L[ℝ] V) (B : V →L[ℝ] H) (D : ℝ)
    (old : Z) (wind originalForce correctedForce : Fin 2 → V) (corrected : Fin 2 → Z) (j : Fin 2) :
    let prescribed := s.rawResidual K B D old (effectiveWind wind originalForce) corrected j
    let nonlinear := s.rawResidual K B D old (effectiveWind wind correctedForce) corrected j
    nonlinear.fst - prescribed.fst = D • (correctedForce j - originalForce j) ∧
      nonlinear.snd = prescribed.snd := by
  dsimp only [Metric.rawResidual, WithLp.toLp_fst, WithLp.toLp_snd, effectiveWind]
  constructor
  · module
  · rfl

/-- Recompute the weak load on each stored corrected velocity before
auditing the nonlinear rows at those same stage words. -/
theorem stored_replay_residual_update (p : RationalParameters) (r : ExactSpectrum) (basis : CartesianBasis ν)
    (s : Metric V H) (K : V →L[ℝ] V) (B : V →L[ℝ] H) (D : ℝ) (old : StateWords ν κ)
    (wind : Fin 2 → V) (original corrected : Fin 2 → StateWords ν κ) (j : Fin 2) :
    let originalForce := fun k => storedStageForce p r basis (original k)
    let correctedForce := fun k => storedStageForce p r basis (corrected k)
    let correctedState := fun k => (corrected k).decode
    let prescribed := s.rawResidual K B D old.decode (effectiveWind wind originalForce) correctedState j
    let nonlinear := s.rawResidual K B D old.decode (effectiveWind wind correctedForce) correctedState j
    nonlinear.fst - prescribed.fst = D • (correctedForce j - originalForce j) ∧
      nonlinear.snd = prescribed.snd :=
  replay_residual_update s K B D old.decode wind _ _ _ j

/-- The native outward momentum arithmetic on one corrected stage row.
The mass, strain, and reciprocal pressure operands retain their original form. -/
def forcedMomentumBounds (mass strain pressure duration wind force : Bounds) : Bounds :=
  Interval.add mass (Interval.mul duration ((Interval.add strain pressure).sub (wind.sub force)))

theorem forcedMomentumBounds_contains (s : Metric V H) (K : V →L[ℝ] V) (B : V →L[ℝ] H) (D : ℝ)
    (old : Z) (wind force : Fin 2 → V) (corrected : Fin 2 → Z) (j : Fin 2) (i : ν)
    (mass strain pressure duration windWord forceWord : Bounds)
    (massBound : mass.Contains (s.mass (inverseTableau (fun k => corrected k - old) j).fst i))
    (strainBound : strain.Contains (K (corrected j).fst i))
    (pressureBound : pressure.Contains (B.adjoint (s.stiffness (corrected j).snd) i))
    (durationBound : duration.Contains D) (windBound : windWord.Contains (wind j i))
    (forceBound : forceWord.Contains (force j i)) :
    (forcedMomentumBounds mass strain pressure duration windWord forceWord).Contains
      ((s.rawResidual K B D old (effectiveWind wind force) corrected j).fst i) :=
  Interval.add_contains massBound (Interval.mul_contains durationBound (Bounds.sub_contains
    (Interval.add_contains strainBound pressureBound) (Bounds.sub_contains windBound forceBound)))

section MassFactor

variable [LinearOrder ν] [WellFoundedLT ν] {M : Matrix ν ν ℝ}

/-- The mass-dual weak force norm divided by the mass per projected area.
The square root is the wet velocity-space projection's RMS acceleration. -/
def advectiveRmsBounds (factor : Ldl M) (massPerArea : Bounds) (forward : ν → Bounds) : Bounds :=
  Interval.sqrt (Interval.dividePositive (factor.dualSquare forward) massPerArea)

theorem advectiveRmsBounds_massPair (p : Parameters) (eta : Horizontal → ℝ) (factor : Ldl M)
    (c : κ → ℝ) (cp : ∀ i, 0 < c i) (u : V → SlabVelocity)
    (mass : ∀ a b, inner ℝ a (rowMap M b) = WetVolume.massPair p eta (u a) (u b))
    (G : V) (massPerArea : Bounds) (massBound : massPerArea.Contains (p.physical.1.density * p.physical.1.depth))
    (massPositive : 0 < massPerArea.lower) (rhs forward : ν → Bounds)
    (load : ∀ i, (rhs i).Contains (G i)) (checked : factor.forward rhs forward) :
    let a := (factor.metric c cp).massInverse G
    (advectiveRmsBounds factor massPerArea forward).Contains
      (Real.sqrt (WetVolume.massPair p eta (u a) (u a) / (p.physical.1.density * p.physical.1.depth))) := by
  dsimp only
  rw [← mass, factor.inverse_mass_apply, real_inner_comm]
  exact Interval.sqrt_contains (Interval.dividePositive_contains
    (factor.dualQuadratic_contains c cp G rhs forward load checked) massBound massPositive)

/-- The weighted outward sum used for either residual, with the same
kinematic operands and different enclosed effective-wind operands. -/
def replayBudgetBounds (factor : Ldl M) (c : κ → ℝ)
    (forward : Fin 2 → ν → Bounds) (kinematics : Fin 2 → κ → Bounds) : Bounds :=
  Bounds.sum Finset.univ fun j =>
    let height := Bounds.sum Finset.univ (fun h =>
      Interval.mul (Interval.exact (c h)) (Interval.square (kinematics j h)))
    Interval.mul (Interval.exact (weight j)) (Interval.add (factor.dualSquare (forward j)) height)

theorem replayBudgetBounds_contains (factor : Ldl M) (c : κ → ℝ) (cp : ∀ i, 0 < c i)
    (K : V →L[ℝ] V) (B : V →L[ℝ] H) (D : ℝ) (old : Z)
    (wind force : Fin 2 → V) (corrected : Fin 2 → Z)
    (momentum forward : Fin 2 → ν → Bounds) (kinematics : Fin 2 → κ → Bounds)
    (rows : ∀ j i, (momentum j i).Contains
      (((factor.metric c cp).rawResidual K B D old (effectiveWind wind force) corrected j).fst i))
    (heightRows : ∀ j h, (kinematics j h).Contains
      (((factor.metric c cp).rawResidual K B D old (effectiveWind wind force) corrected j).snd h))
    (checked : ∀ j, factor.forward (momentum j) (forward j)) :
    (replayBudgetBounds factor c forward kinematics).Contains
      ((factor.metric c cp).budget K B D old (effectiveWind wind force) corrected) := by
  let s := factor.metric c cp
  let residual j := s.rawResidual K B D old (effectiveWind wind force) corrected j
  have row (j : Fin 2) :
      (Interval.add (factor.dualSquare (forward j)) (Bounds.sum Finset.univ (fun h =>
        Interval.mul (Interval.exact (c h)) (Interval.square (kinematics j h))))).Contains
        (s.normSquare (residual j)) := by
    rw [← Metric.riesz_norm_square, WithLp.prod_norm_sq_eq_of_L2]
    change Bounds.Contains _ (‖s.dual (residual j).fst‖ ^ 2 + ‖s.height (residual j).snd‖ ^ 2)
    rw [show ‖s.height (residual j).snd‖ ^ 2 = _ from finiteMetric_primal factor.upper factor.pivot c
      factor.pivot_pos cp (residual j).snd]
    exact Interval.add_contains
      (factor.dualSquare_contains c cp (residual j).fst (momentum j) (forward j) (rows j) (checked j))
      (Bounds.sum_contains fun h _ => Interval.mul_contains (Interval.exact_contains (c h))
        (Interval.square_contains (heightRows j h)))
  have sum := Bounds.sum_contains (is := (Finset.univ : Finset (Fin 2))) fun j _ =>
    Interval.mul_contains (Interval.exact_contains (weight j)) (row j)
  simpa only [replayBudgetBounds, Metric.budget, Fin.sum_univ_two, residual] using sum

end MassFactor

/-- The upper endpoint of the same outward square root used for a
prescribed-load Radau endpoint error. -/
def replayEndpointRadius (residual : Bounds) : ℝ :=
  (Interval.sqrt (Interval.exact (residual.upper / weight 1))).upper

theorem replayEndpointRadius_sound (residual : Bounds) {q : ℝ} (nonnegative : 0 ≤ q)
    (contained : residual.Contains q) :
    0 ≤ replayEndpointRadius residual ∧ 4 * q ≤ (replayEndpointRadius residual) ^ 2 := by
  have factor : residual.upper / weight 1 = 4 * residual.upper := by
    rw [weight_words.2]
    ring
  have squareNonnegative : 0 ≤ 4 * residual.upper :=
    mul_nonneg (by norm_num) (nonnegative.trans contained.2)
  have root : Real.sqrt (4 * residual.upper) ≤ replayEndpointRadius residual := by
    unfold replayEndpointRadius
    rw [factor]
    exact (Interval.sqrt_contains (Interval.exact_contains _)).2
  have squared := pow_le_pow_left₀ (Real.sqrt_nonneg (4 * residual.upper)) root 2
  rw [Real.sq_sqrt squareNonnegative] at squared
  exact ⟨(Real.sqrt_nonneg _).trans root, (mul_le_mul_of_nonneg_left contained.2 (by norm_num)).trans squared⟩

private theorem endpoint_observer_of_budget (s : Metric V H) (K : V →L[ℝ] V)
    (viscosity : ∀ v, 0 ≤ inner ℝ v (K v)) (B : V →L[ℝ] H) (D : ℝ) (duration : 0 ≤ D)
    (old : Z) (wind : Fin 2 → V) (stored exactStage : Fin 2 → Z)
    (solves : Stages (s.viscous K) (s.flux B) D (s.state old)
      (fun j => WithLp.toLp 2 (s.dual (wind j), 0)) exactStage)
    (observer : H) (radius : ℝ) (radiusPositive : 0 ≤ radius)
    (budget : 4 * s.budget K B D old wind stored ≤ radius ^ 2) :
    |inner ℝ observer (s.state (stored 1)).snd - inner ℝ observer (exactStage 1).snd| ≤
      radius * ‖observer‖ := by
  have error := s.observer_error K viscosity B D duration old wind stored exactStage solves observer
  rw [inner_sub_right] at error
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg radiusPositive (norm_nonneg _))).1
  rw [sq_abs, mul_pow]
  exact error.trans (mul_le_mul_of_nonneg_right budget (sq_nonneg _))

/-- The paired observer uses the baseline budget and the prescribed-load
budget in the common wet metric. The recomputed residual is a separate
quantity at the stored corrected stages. -/
theorem prescribed_observer_change (s : Metric V H) (K : V →L[ℝ] V)
    (viscosity : ∀ v, 0 ≤ inner ℝ v (K v)) (B : V →L[ℝ] H) (D : ℝ) (duration : 0 ≤ D)
    (old : Z) (wind originalForce : Fin 2 → V)
    (original corrected originalExact prescribedExact : Fin 2 → Z)
    (solvesOriginal : Stages (s.viscous K) (s.flux B) D (s.state old)
      (fun j => WithLp.toLp 2 (s.dual (wind j), 0)) originalExact)
    (solvesPrescribed : Stages (s.viscous K) (s.flux B) D (s.state old)
      (fun j => WithLp.toLp 2 (s.dual (effectiveWind wind originalForce j), 0)) prescribedExact)
    (observer : H) (originalRadius prescribedRadius : ℝ)
    (originalPos : 0 ≤ originalRadius) (prescribedPos : 0 ≤ prescribedRadius)
    (originalBudget : 4 * s.budget K B D old wind original ≤ originalRadius ^ 2)
    (prescribedBudget : 4 * s.budget K B D old (effectiveWind wind originalForce) corrected ≤ prescribedRadius ^ 2) :
    |inner ℝ observer ((s.state (corrected 1)).snd - (s.state (original 1)).snd) -
      inner ℝ observer ((prescribedExact 1).snd - (originalExact 1).snd)| ≤
      (prescribedRadius + originalRadius) * ‖observer‖ := by
  have baseline := endpoint_observer_of_budget s K viscosity B D duration old wind original
    originalExact solvesOriginal observer originalRadius originalPos originalBudget
  have prescribed := endpoint_observer_of_budget s K viscosity B D duration old (effectiveWind wind originalForce)
    corrected prescribedExact solvesPrescribed observer prescribedRadius prescribedPos prescribedBudget
  simp only [inner_sub_right]
  rw [show (inner ℝ observer (s.state (corrected 1)).snd - inner ℝ observer (s.state (original 1)).snd) -
      (inner ℝ observer (prescribedExact 1).snd - inner ℝ observer (originalExact 1).snd) =
    (inner ℝ observer (s.state (corrected 1)).snd - inner ℝ observer (prescribedExact 1).snd) -
      (inner ℝ observer (s.state (original 1)).snd - inner ℝ observer (originalExact 1).snd) by ring,
    add_mul]
  exact (abs_sub _ _).trans (add_le_add prescribed baseline)

end Finite
end
end Navier.FreeSurfaceResponseCurl.ProjectedKineticPower
