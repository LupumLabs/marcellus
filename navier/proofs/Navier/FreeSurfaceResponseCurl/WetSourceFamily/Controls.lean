import Navier.FreeSurfaceResponseCurl.WetSourceFamily.Rows
import Navier.FreeSurfaceResponseCurl.MovingWetStage.Controls

/-! Exact no-slip shear controls for the two errors in source sensitivity. -/

namespace Navier.FreeSurfaceResponseCurl.MovingWetStage

open ReciprocalGraph (EnergyState inverseTableau)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private def shearAtRest : System ℝ ℝ where
  duration := 1
  source := 0
  wind := 0
  stiffness := ContinuousLinearMap.id ℝ ℝ
  mass := shearMass
  strain := fun _ => 0
  trace := fun _ => 0
  convection := fun _ => 0

private def chartPath (h : ℝ) (j : Fin 2) : EnergyState ℝ ℝ :=
  if j = 0 then WithLp.toLp 2 (0, h) else 0

private def incomingVelocity (epsilon : ℝ) : EnergyState ℝ ℝ :=
  WithLp.toLp 2 (epsilon, 0)

private def shearSourceRow (epsilon h : ℝ) : ℝ :=
  (((shearAtRest.shiftSource (incomingVelocity epsilon)).rawRow (chartPath h) 0) -
    shearAtRest.rawRow (chartPath h) 0).1

private theorem shearSourceRow_eq (epsilon h : ℝ) :
    shearSourceRow epsilon h = (-2) * (((1 + h) ^ 3 / 3) * epsilon) := by
  unfold shearSourceRow
  rw [System.rawRow_shiftSource]
  norm_num [shearAtRest, shearMass, chartPath, incomingVelocity]

/-- The exact no-slip shear has a mixed derivative proportional to
the square of the depth above the bed. -/
theorem shear_mixed_source_hasDerivAt (epsilon h : ℝ) :
    HasDerivAt (shearSourceRow epsilon) ((-2) * (1 + h) ^ 2 * epsilon) h := by
  rw [show shearSourceRow epsilon = fun y => (-2) * (((1 + y) ^ 3 / 3) * epsilon)
    from funext (shearSourceRow_eq epsilon)]
  have shape := (((((hasDerivAt_id' h).const_add 1).fun_pow 3).div_const 3).mul_const epsilon).const_mul (-2)
  change HasDerivAt (fun y : ℝ => (-2) * (((1 + y) ^ 3 / 3) * epsilon)) _ h at shape
  norm_num at shape
  simpa only [neg_mul, mul_assoc] using shape

/-- Even the flat rest solution acquires a nonzero mixed derivative for
every nonzero incoming velocity perturbation, however small. -/
theorem shear_at_rest_nonzero_mixed_source (epsilon : ℝ) (nonzero : epsilon ≠ 0) :
    (∀ j, shearAtRest.rawRow (chartPath 0) j = 0) ∧
      HasDerivAt (shearSourceRow epsilon) ((-2) * epsilon) 0 ∧
      ¬ HasDerivAt (shearSourceRow epsilon) 0 0 := by
  have path : chartPath 0 = 0 := by
    funext j
    by_cases first : j = 0 <;> simp [chartPath, first]
  have derivative : HasDerivAt (shearSourceRow epsilon) ((-2) * epsilon) 0 := by
    simpa using shear_mixed_source_hasDerivAt epsilon 0
  refine ⟨?_, derivative, fun bad => mul_ne_zero (by norm_num) nonzero (derivative.unique bad)⟩
  intro j
  simp [path, shearAtRest, System.rawRow, inverseTableau]

/-- At a positive wet depth the mixed derivative stays nonzero, including
positive depths arbitrarily close to the bed at -1. -/
theorem shear_wet_nonzero_mixed_source (epsilon h : ℝ) (nonzero : epsilon ≠ 0) (wet : -1 < h) :
    ¬ HasDerivAt (shearSourceRow epsilon) 0 h := by
  have depth : 0 < 1 + h := by linarith
  have value : (-2) * (1 + h) ^ 2 * epsilon ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ depth.ne')) nonzero
  exact fun bad => value ((shear_mixed_source_hasDerivAt epsilon h).unique bad)

/-- The stale chart solves both rows with the new incoming state at unit
wind. Reassembling the mass on the perturbed wet chart gives a nonzero
momentum residual at those stages. Both column depths are positive. -/
theorem stale_incoming_chart_wrong :
    let s := { shearAtRest with wind := fun _ => 1 }
    let d : EnergyState ℝ ℝ := WithLp.toLp 2 (0, 1)
    let z : Fin 2 → EnergyState ℝ ℝ := fun j => WithLp.toLp 2 (if j = 0 then 1 else 3, 1)
    let t := s.shiftSource d
    (∀ j, (t.freezeAt 0).rawRow z j = 0) ∧ (t.freezeIncoming.rawRow z 0).1 = 7 := by
  intro s d z t
  constructor
  · intro j
    fin_cases j <;> norm_num [t, s, z, d, shearAtRest, System.shiftSource, System.freezeAt,
      System.rawRow, shearMass, inverseTableau]
  · norm_num [t, s, z, d, shearAtRest, System.shiftSource, System.freezeAt, System.freezeIncoming,
      System.rawRow, shearMass, inverseTableau]

end
end Navier.FreeSurfaceResponseCurl.MovingWetStage
