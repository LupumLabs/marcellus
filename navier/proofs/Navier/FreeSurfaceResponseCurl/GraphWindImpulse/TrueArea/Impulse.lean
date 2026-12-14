import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.Observation
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.RealWake

/-! A real impulse on the original endpoint and its propagated displacement error. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea

open Continuation Projection
open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponse.ResidualPolynomial (RationalParameters)
open Navier.Semantics.FreeSurfaceHorizontalRealization
open Wake
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

/-- The impulse has only the two velocity sectors. -/
def impulseState (u : RealRate) : RealState := fun m r ph =>
  if hp : r.val < 8 then u .poloidal m ph ⟨r.val, hp⟩
  else if ht : r.val < 16 then u .transverse m ph ⟨r.val - 8, by omega⟩
  else 0

@[simp] theorem impulseState_poloidal (u : RealRate) (m : Fin 3) (i : Fin 8) (ph : Fin 2) :
    impulseState u m (poloidalRow i) ph = u .poloidal m ph i := by
  simp [impulseState, poloidalRow, i.isLt]

@[simp] theorem impulseState_transverse (u : RealRate) (m : Fin 3) (i : Fin 8) (ph : Fin 2) :
    impulseState u m (transverseRow i) ph = u .transverse m ph i := by
  simp [impulseState, transverseRow, show ¬ 8 + i.val < 8 by omega, show 8 + i.val < 16 by omega]

@[simp] theorem impulseState_height (u : RealRate) (m : Fin 3) (ph : Fin 2) :
    impulseState u m heightRow ph = 0 := rfl

@[simp] theorem coefficientRate_impulseState (u : RealRate) : coefficientRate (impulseState u) = u := by
  funext s m ph i
  cases s <;> simp [coefficientRate]

theorem coefficientRate_add (a b : RealState) :
    coefficientRate (a + b) = coefficientRate a + coefficientRate b := by
  funext s m ph i
  cases s <;> rfl

theorem coefficientRate_sub (a b : RealState) :
    coefficientRate (a - b) = coefficientRate a - coefficientRate b := by
  funext s m ph i
  cases s <;> rfl

def trueSourceState (c : Trajectory) (u : RealRate) : RealState :=
  (sourceBase c.receipt).coefficients + impulseState u

def trueSourceVelocity (c : Trajectory) (u : RealRate) : Transport.SlabVelocity :=
  activeVelocity c.parameters c.order (coefficientRate (trueSourceState c u))

theorem sourceBase_coefficientRate (c : Trajectory) :
    coefficientRate (sourceBase c.receipt).coefficients =
      realRate (rationalRate (sourceEndpointRate c)) := by
  rw [realRate_rationalRate]
  funext s m ph i
  cases s <;> simp [coefficientRate, sourceEndpointRate, StageState.coefficients]

theorem trueSource_height (c : Trajectory) (u : RealRate) :
    coefficientSurface c.parameters (trueSourceState c u) = c.graph 1 := by
  rw [← sourceSplitHeight_eq c 0 0]
  unfold coefficientSurface sourceSplitHeight
  congr 1
  funext m
  apply PiLp.ext
  intro ph
  change ((sourceBase c.receipt).coefficients m heightRow ph + impulseState u m heightRow ph) = _
  rw [impulseState_height, add_zero]
  rfl

abbrev TrueSolve (c : Trajectory) (u : RealRate) : Prop :=
  FitsImpulse c.parametersQ.density c.parametersQ.depth c.parametersQ.fundamental c.order (trueImpulse c) u

theorem trueSource_solved (c : Trajectory) (inverse : CheckedInverse c.parametersQ c.order) :
    TrueSolve c (inverse.solve (trueImpulse c)) :=
  inverse.solves (trueImpulse c)

theorem trueSource_weak_jump (c : Trajectory) (u : RealRate) (solved : TrueSolve c u)
    (k : BasisIndex) (active : c.active k) :
    massPair c.parameters (indexedBasis c.parameters k) (trueSourceVelocity c u) -
      massPair c.parameters (indexedBasis c.parameters k) (c.velocity 1) = trueImpulse c k := by
  rw [trueSourceVelocity, trueSourceState, coefficientRate_add, coefficientRate_impulseState,
    sourceBase_coefficientRate, c.velocity_endpoint, ← sourceEndpointRate, ← realRate_rationalRate]
  exact weak_basis_endpoint_jump c.parameters _ _ _ rfl rfl rfl c.order _ _ _ solved k active

theorem realEnergy_physical (p : RationalParameters) (order : Order) (x : RealState) :
    realEnergy (responseSlab p order) x =
      slabKineticEnergy p.parameters (activeVelocity p.parameters order (coefficientRate x)) +
        coefficientSurfaceEnergy p.parameters x :=
  coefficient_energy_physical p order x

theorem sourceError_energy_le {c : Trajectory} (inverse : CheckedInverse c.parametersQ c.order)
    (native : NativeSamples c) (a b : Rate) (checked : native.Matches) (solved : native.Solved a b)
    (u : RealRate) (trueSolved : TrueSolve c u) :
    2 * realEnergy (responseSlab c.parametersQ c.order) (impulseState u - (seed a b).coefficients) ≤
      (massAllowance inverse (rowCap c) : ℝ) := by
  have fit : FitsImpulse c.parametersQ.density c.parametersQ.depth c.parametersQ.fundamental c.order
      (rowError c) (u - realRate (toRadicalRate a b)) :=
    fitsImpulse_sub c.parametersQ c.order _ _ _ _ trueSolved (solved.fitsImpulse checked)
  have cap := impulse_mass_le inverse (rowError c) (rowCap c) _ fit (fun _ hk => rowError_le c hk)
  have potential : coefficientSurfaceEnergy c.parametersQ.parameters (impulseState u - (seed a b).coefficients) = 0 := by
    simp [coefficientSurfaceEnergy, seed_elevation_zero]
  rw [realEnergy_physical, potential, add_zero, slabKineticEnergy, coefficientRate_sub,
    coefficientRate_impulseState, coefficientRate_split]
  rw [show physicalRate (seed a b) = realRate (toRadicalRate a b) from rfl]
  linarith only [cap]

theorem elevationAllowanceSquared_nonneg (c : Trajectory) (inverse : CheckedInverse c.parametersQ c.order) :
    0 ≤ elevationAllowanceSquared c inverse := by
  unfold elevationAllowanceSquared
  exact mul_nonneg (by exact_mod_cast elevationFactor_nonneg c.parametersQ)
    (massAllowance_nonneg inverse (rowCap c) (rowCap_nonneg c))

def trueWakeSurface (c : Trajectory) (u : RealRate) {cells : List CheckedCell} (path : RealPath cells)
    (elapsed : ℕ) : Horizontal → ℝ :=
  coefficientSurface c.parameters (realFinalState (impulseState u) (path.take elapsed))

/-- Every real true-Jacobian impulse solution carried along the same receipt
suffix stays within the checked displacement radius of the cubic wake. -/
theorem source_wake_error_le {c : Trajectory} (inverse : CheckedInverse c.parametersQ c.order)
    (native : NativeSamples c) (a b : Rate) (checked : native.Matches) (solved : native.Solved a b)
    (u : RealRate) (trueSolved : TrueSolve c u) {cells : List CheckedCell} {path : RealPath cells}
    (cubic : CheckedWake c.receipt (seed a b) cells) (trueFits : RealWake (impulseState u) path)
    (elapsed : ℕ) (x : Horizontal) :
    |trueWakeSurface c u path elapsed x - surface c.parameters (finalState (seed a b) (cells.take elapsed)) x| ≤
      Real.sqrt (elevationAllowanceSquared c inverse : ℝ) := by
  let δ := realFinalState (impulseState u) (path.take elapsed) -
    (finalState (seed a b) (cells.take elapsed)).coefficients
  have contract := realWake_error_le cubic trueFits c.admitted elapsed
  change realEnergy (responseSlab c.parametersQ c.order) δ ≤ _ at contract
  have energy := (mul_le_mul_of_nonneg_left contract (by norm_num : (0 : ℝ) ≤ 2)).trans
    (sourceError_energy_le inverse native a b checked solved u trueSolved)
  have potential : 2 * coefficientSurfaceEnergy c.parametersQ.parameters δ ≤
      2 * realEnergy (responseSlab c.parametersQ c.order) δ := by
    rw [realEnergy_physical]
    linarith only [slabKineticEnergy_nonneg c.parametersQ.parameters
      (activeVelocity c.parametersQ.parameters c.order (coefficientRate δ))]
  change |coefficientSurface c.parameters (realFinalState (impulseState u) (path.take elapsed)) x -
    coefficientSurface c.parameters (finalState (seed a b) (cells.take elapsed)).coefficients x| ≤ _
  rw [← coefficientSurface_sub, ← Real.sqrt_sq_eq_abs, elevationAllowanceSquared, Rat.cast_mul]
  exact Real.sqrt_le_sqrt ((coefficientSurface_sq_le c.parametersQ δ x).trans
    (mul_le_mul_of_nonneg_left (potential.trans energy) (elevationFactor_nonneg c.parametersQ)))

theorem trueWakeSurface_at_source (c : Trajectory) (u : RealRate) {cells : List CheckedCell}
    (path : RealPath cells) (elapsed : ℕ) (source : cells.take elapsed = []) (x : Horizontal) :
    trueWakeSurface c u path elapsed x = 0 := by
  have initial {sampled : List CheckedCell} (steps : RealPath sampled) (empty : sampled = []) :
      realFinalState (impulseState u) steps = impulseState u := by
    subst sampled
    cases steps
    rfl
  rw [trueWakeSurface, initial _ source]
  simp [coefficientSurface, FreeSurfaceResponse.physicalHeight, bandHeight, height_apply]

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea
