import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.Decision
import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.ObserverIntervals
import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.ResidualIntervals

/-! A checked report on a common dyadic B5 source and complete height band. -/

namespace Navier.FreeSurfaceResponseCurl.ReciprocalGraph

open Aeneas Aeneas.Std Result
open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open NavierReciprocalGraphDecisionSource
open scoped RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

noncomputable section

/-- Exact binary64 samples for the joined source and each approximate stage. -/
structure StateWords (ν κ : Type) where
  velocity : ν → Std.U64
  height : κ → Std.U64
  finiteVelocity : ∀ i, (velocity i).val / 2 ^ 52 % 2048 ≠ 2047
  finiteHeight : ∀ i, (height i).val / 2 ^ 52 % 2048 ≠ 2047

def StateWords.decode {ν κ : Type} (words : StateWords ν κ) :
    EnergyState (Coordinates ν) (Coordinates κ) :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun i => wordValue (words.velocity i).val),
    WithLp.toLp 2 (fun i => wordValue (words.height i).val))

variable {ν ι : Type} [Fintype ν] [Fintype ι] [LinearOrder ν] [WellFoundedLT ν] [DecidableEq ι]

local notation "V" => Coordinates ν
local notation "H" => HeightEnergy ι
local notation "Z" => EnergyState V H

/-- The accepted mass and viscous factors correspond to the original fixed
reference-slab rows. The exact matrix identity is a numeric operand match. -/
structure SlabCheck (ν : Type) [Fintype ν] [LinearOrder ν] where
  mass : Matrix ν ν ℝ
  viscosity : Matrix ν ν ℝ
  massLower : Matrix ν ν ℝ
  massUpper : Coordinates ν ≃L[ℝ] Coordinates ν
  massPivots : ν → ℝ
  lowerMatch : massUpper.toContinuousLinearMap.adjoint = rowMap massLower
  lowerUnit : ∀ i, massLower i i = 1
  lowerTriangular : ∀ i j, i < j → massLower i j = 0
  massPivotsPos : ∀ i, 0 < massPivots i
  massMatch : ∀ x y, inner ℝ y (rowMap mass x) = ∑ i, massPivots i * (massUpper x i) * (massUpper y i)
  viscousUpper : Coordinates ν →L[ℝ] Coordinates ν
  viscousPivots : ν → ℝ
  viscousPivotsNonneg : ∀ i, 0 ≤ viscousPivots i
  viscousMatch : ∀ x, rowMap viscosity x =
    viscousUpper.adjoint (WithLp.toLp 2 (fun i => viscousPivots i * viscousUpper x i))

def SlabCheck.metric (slab : SlabCheck ν) (p : Parameters) (band : Band ι) : Metric V H :=
  finiteMetric slab.massUpper slab.massPivots (phaseStiffness p band)
    slab.massPivotsPos (phaseStiffness_pos p band)

omit [WellFoundedLT ν] [DecidableEq ι] in
theorem SlabCheck.mass_eq (slab : SlabCheck ν) (p : Parameters) (band : Band ι) :
    (slab.metric p band).mass = rowMap slab.mass := by
  ext1 x
  apply ext_inner_left ℝ
  intro y
  rw [SlabCheck.metric, finiteMetric_mass, slab.massMatch]

/-- The row enclosure is shared by the flux and full restoring transpose.
Only the graph that supplies this row enclosure is changed in the second branch. -/
structure Candidate (ν ι : Type) where
  trace : Trace ν (PhaseIndex ι)
  stages : Fin 2 → StateWords ν (PhaseIndex ι)
  forward : Fin 2 → ν → Bounds
  radius : ℝ

def Candidate.observerBounds (candidate : Candidate ν ι) (slab : SlabCheck ν)
    (p : Parameters) (band : Band ι) (D : ℝ) (source : StateWords ν (PhaseIndex ι))
    (weights : PhaseIndex ι → Bounds) : BranchBounds :=
  let stages := fun j => (candidate.stages j).decode
  { center := observerCenter weights (stages 1).snd
    budgetUpper := budgetUpper (phaseStiffness p band) slab.massPivots candidate.forward
      (heightIntervals candidate.trace D source.decode stages)
    dualUpper := observerDualUpper p band weights
    radius := candidate.radius }

def Candidate.ForwardChecked (candidate : Candidate ν ι) (slab : SlabCheck ν)
    (p : Parameters) (band : Band ι) (D : ℝ) (source : StateWords ν (PhaseIndex ι))
    (wind : Fin 2 → V) : Prop :=
  ∀ j i, candidate.forward j i = forwardInterval slab.massLower
    (momentumIntervals (slab.metric p band) (rowMap slab.viscosity) candidate.trace D source.decode
      wind (fun j => (candidate.stages j).decode) j) (candidate.forward j) i

theorem Candidate.budget_checked (candidate : Candidate ν ι) (slab : SlabCheck ν)
    (p : Parameters) (band : Band ι) (D : ℝ) (source : StateWords ν (PhaseIndex ι))
    (wind : Fin 2 → V) (weights : PhaseIndex ι → Bounds)
    (checked : candidate.ForwardChecked slab p band D source wind) :
    (slab.metric p band).budget (rowMap slab.viscosity) (rowMap candidate.trace.matrix) D source.decode
      wind (fun j => (candidate.stages j).decode) ≤
      (candidate.observerBounds slab p band D source weights).budgetUpper :=
  residual_budget_enclosed slab.massUpper slab.massPivots (phaseStiffness p band) slab.massPivotsPos
    (phaseStiffness_pos p band) slab.massLower slab.lowerUnit slab.lowerTriangular slab.lowerMatch
    (rowMap slab.viscosity) candidate.trace D source.decode wind _ candidate.forward checked

def RadiusChecked (check : BranchBounds) : Prop :=
  0 ≤ check.radius ∧ 4 * check.budgetUpper * check.dualUpper ≤ check.radius ^ 2

theorem radius_checked_of_sqrtGrid (check : BranchBounds) (q : ℚ) (nonnegative : 0 ≤ q)
    (square : (q : ℝ) = 4 * check.budgetUpper * check.dualUpper)
    (rounded : check.radius = (Bounds.sqrtGrid q).upper) :
    RadiusChecked check := by
  unfold RadiusChecked
  rw [← square, rounded]
  exact Real.sqrt_le_iff.mp (Bounds.sqrtGrid_contains q nonnegative).2

/-- The extracted classifier certifies the signed difference between two
exact reciprocal endpoints. The centers and dual observers are derived
from the checked signed phase weights, and each radius is checked against
its own native raw stage data. -/
theorem finite_observer_decision (slab : SlabCheck ν) (p : Parameters) (band : Band ι)
    (D : ℝ) (duration : 0 ≤ D) (source : StateWords ν (PhaseIndex ι)) (wind : Fin 2 → V)
    (full filtered : Candidate ν ι)
    (fullChecks : full.ForwardChecked slab p band D source wind)
    (filteredChecks : filtered.ForwardChecked slab p band D source wind)
    (obs : HeightObserver) (rootTwo : Bounds) (root : rootTwo.Contains (Real.sqrt 2))
    (waves : WaveWords ι) (waveMatch : ∀ i j, (waves i j).val = (band.frequency i).wavevector j)
    (lower upper : Std.I64) (answer : GraphHeightToleranceDecision) :
    let weights := obs.weightBounds rootTwo waves
    let f := full.observerBounds slab p band D source weights
    let t := filtered.observerBounds slab p band D source weights
    RadiusChecked f → RadiusChecked t →
    lower.val = ⌊(f.interval.sub t.interval).lower * 1000000000000000⌋ →
    upper.val = ⌈(f.interval.sub t.interval).upper * 1000000000000000⌉ →
    classify lower upper HEIGHT_TOLERANCE_FM = ok answer →
    let s := slab.metric p band
    let rhs := fun j => WithLp.toLp 2 (s.dual (wind j), (0 : H))
    ∃ exactFull exactFiltered,
      Stages (s.viscous (rowMap slab.viscosity)) (s.flux (rowMap full.trace.matrix))
        D (s.state source.decode) rhs exactFull ∧
      Stages (s.viscous (rowMap slab.viscosity)) (s.flux (rowMap filtered.trace.matrix))
        D (s.state source.decode) rhs exactFiltered ∧
      let value := fun (z : Z) => obs.measure p band (heightPhases (s.height.symm z.snd))
      let difference := value (exactFull 1) - value (exactFiltered 1)
      (Bounds.mk (metres lower) (metres upper)).Contains difference ∧ DecisionSound answer difference := by
  intro weights f t radF radT floor ceil called
  let s := slab.metric p band
  let observer := observerDual p band (obs.weights band)
  have enclosed := obs.weights_enclosed band rootTwo root waves waveMatch
  have heightScale (x : H) : s.height x = heightCoordinates p band (heightPhases x) := by
    apply heightCoordinates_phase x s p band
    intro z i
    exact finiteMetric_height slab.massUpper slab.massPivots (phaseStiffness p band)
      slab.massPivotsPos (phaseStiffness_pos p band) z i
  have centers (candidate : Candidate ν ι) :
      (candidate.observerBounds slab p band D source weights).center.Contains
        (inner ℝ observer (s.state ((candidate.stages 1).decode)).snd) := by
    change (observerCenter weights (candidate.stages 1).decode.snd).Contains
      (inner ℝ observer (s.height (candidate.stages 1).decode.snd))
    rw [heightScale]
    exact observer_center_encloses p band _ _ enclosed _
  have dual := observer_dual_enclosed p band _ _ enclosed
  have viscosity := viscous_factor_nonnegative slab.viscousUpper (rowMap slab.viscosity)
    slab.viscousPivots slab.viscousPivotsNonneg slab.viscousMatch
  obtain ⟨exactFull, exactFiltered, solvesF, solvesT, encloses, sound⟩ :=
    checked_two_branch_decision s (rowMap slab.viscosity) viscosity (rowMap full.trace.matrix)
      (rowMap filtered.trace.matrix) D duration source.decode wind
      (fun j => (full.stages j).decode) (fun j => (filtered.stages j).decode)
      observer f t (centers full) (centers filtered)
      (full.budget_checked slab p band D source wind weights fullChecks)
      (filtered.budget_checked slab p band D source wind weights filteredChecks)
      dual dual radF.2 radF.1 radT.2 radT.1 lower upper floor ceil answer called
  have value (z : Z) : inner ℝ observer z.snd = obs.measure p band (heightPhases (s.height.symm z.snd)) := by
    rw [← obs.observe p band, ← heightScale, ContinuousLinearEquiv.apply_symm_apply]
  rw [inner_sub_right, value, value] at encloses sound
  exact ⟨exactFull, exactFiltered, solvesF, solvesT, encloses, sound⟩

end
end Navier.FreeSurfaceResponseCurl.ReciprocalGraph
