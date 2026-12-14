import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.Energy
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.NativeKinetic

/-! The exact carried coefficients use the same Cartesian reference-slab
kinetic energy and linear gravity/capillary energy as the physical modal norm. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake

open Continuation Projection
open GraphFlux (Radical)
open GraphFlux.ExactSpectrum (realRadical realRadical_apply)
open Navier.FreeSurfaceResponse Reconstruction
open Navier.FreeSurfaceResponse.ResidualPolynomial (RationalParameters)
open Navier.Semantics FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceHorizontalRealization
open Navier.FreeSurfaceResponseDetail (Sector)
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

def responseSlab (p : RationalParameters) (order : Order) : Slab :=
  ⟨p, order, responseBand.frequency⟩

def physicalRate (x : SplitState) : RealRate :=
  realRate (toRadicalRate x.rational.velocity x.inverseRootTwo.velocity)

def exactElevation (x : SplitState) (m : Fin 3) (ph : Fin 2) : Radical :=
  ⟨x.rational.height m ph, x.inverseRootTwo.height m ph / 2⟩

private theorem inverseRootTwo_eq : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
  rw [← one_div, div_eq_div_iff (Real.sqrt_pos.2 (by norm_num)).ne' (by norm_num),
    ← pow_two, Real.sq_sqrt (by norm_num), one_mul]

@[simp] theorem exactElevation_denotes (x : SplitState) (m : Fin 3) (ph : Fin 2) :
    realRadical (exactElevation x m ph) = x.coefficients m heightRow ph := by
  simp only [exactElevation, realRadical_apply, Rat.cast_div, Rat.cast_ofNat, SplitState.coefficients,
    carryCoefficients, StageState.coefficients, StageState.coordinate_height,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, inverseRootTwo_eq]
  ring

def coefficientSurface (p : Parameters) (x : Fin 3 → Coefficients) : Horizontal → ℝ :=
  physicalHeight p (fun m => WithLp.toLp 2 (x m heightRow))

def surface (p : Parameters) (x : SplitState) : Horizontal → ℝ :=
  physicalHeight p (fun m => WithLp.toLp 2 (x.coefficients m heightRow))

theorem coefficientSurface_sub (p : Parameters) (a b : Fin 3 → Coefficients) (x : Horizontal) :
    coefficientSurface p (a - b) x = coefficientSurface p a x - coefficientSurface p b x := by
  simp only [coefficientSurface, FreeSurfaceResponse.physicalHeight, bandHeight, height_apply,
    Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem surface_sub (p : Parameters) (a b : SplitState) (x : Horizontal) :
    surface p (a.sub b) x = surface p a x - surface p b x := by
  simp only [surface, FreeSurfaceResponse.physicalHeight, bandHeight, height_apply, SplitState.coefficients_sub,
    Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem surface_add (p : Parameters) (a b : SplitState) (x : Horizontal) :
    surface p (a.add b) x = surface p a x + surface p b x := by
  simp only [surface, FreeSurfaceResponse.physicalHeight, bandHeight, height_apply, SplitState.coefficients_add,
    Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem physicalRate_poloidal (x : SplitState) (m : Fin 3) (i : Fin 8) (ph : Fin 2) :
    x.coefficients m (poloidalRow i) ph = physicalRate x .poloidal m ph i := by
  rw [physicalRate, realRate_toRadicalRate]
  simp [SplitState.coefficients, carryCoefficients, StageState.coefficients, Quadratic.denote, inverseRootTwo]

private theorem physicalRate_transverse (x : SplitState) (m : Fin 3) (i : Fin 8) (ph : Fin 2) :
    x.coefficients m (transverseRow i) ph = physicalRate x .transverse m ph i := by
  rw [physicalRate, realRate_toRadicalRate]
  simp [SplitState.coefficients, carryCoefficients, StageState.coefficients, Quadratic.denote, inverseRootTwo]

def coefficientRate (x : Fin 3 → Coefficients) : RealRate
  | .poloidal, m, ph, i => x m (poloidalRow i) ph
  | .transverse, m, ph, i => x m (transverseRow i) ph

theorem coefficientRate_split (x : SplitState) : coefficientRate x.coefficients = physicalRate x := by
  funext s m ph i
  cases s
  · exact physicalRate_poloidal x m i ph
  · exact physicalRate_transverse x m i ph

def coefficientSurfaceEnergy (p : Parameters) (x : Fin 3 → Coefficients) : ℝ :=
  (∑ m, p.restoring (responseBand.frequency m) * ∑ ph, (x m heightRow ph)^2) / 2

def surfaceEnergy (p : Parameters) (x : SplitState) : ℝ :=
  (∑ m, p.restoring (responseBand.frequency m) * ∑ ph, (x.coefficients m heightRow ph)^2) / 2

theorem surfaceEnergy_physical (p : Parameters) (state : SplitState) :
    let a := fun m => WithLp.toLp 2 (state.coefficients m heightRow)
    surfaceEnergy p state = (p.physical.1.density * p.physical.1.gravity *
        normalizedMean p (fun x => surface p state x ^ 2) + p.physical.1.surfaceTension *
        (normalizedMean p (fun x => physicalSlope p a ![1, 0] x ^ 2) +
         normalizedMean p (fun x => physicalSlope p a ![0, 1] x ^ 2))) / 2 := by
  simp only [surfaceEnergy, surface, physicalHeight_mean_square, physicalSlope_mean_square,
    PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Parameters.restoring,
    Parameters.waveSquare, FreeSurfaceModeFamily.waveSquare, directionFactor, angle,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by simp; ring

private theorem sum_rows (f : Fin 17 → ℝ) :
    (∑ row, f row) = (∑ i, f (poloidalRow i)) + (∑ i, f (transverseRow i)) + f heightRow := by
  rw [Fin.sum_univ_add (a := 8) (b := 9) f,
    Fin.sum_univ_castSucc (fun i : Fin 9 => f (Fin.natAdd 8 i)), add_assoc]
  rfl

private theorem active_p (order : Order) (i : Fin 8) :
    active (order .poloidal) (order .transverse) (poloidalRow i) = if i.val < order .poloidal then 1 else 0 := by
  simp [active, poloidalRow, i.isLt]

private theorem active_t (order : Order) (i : Fin 8) :
    active (order .poloidal) (order .transverse) (transverseRow i) =
      if i.val < order .transverse then 1 else 0 := by
  simp [active, transverseRow, show ¬ 8 + i.val < 8 by omega, show 8 + i.val < 16 by omega]

private def coefficientRowPair (s : Slab) (x : Coefficients) (m : Fin 3) (entries : Fin 17 → Fin 17 → ℚ) : ℝ :=
  ∑ r : Fin 17, ∑ ph : Fin 2,
      active (s.order .poloidal) (s.order .transverse) r * x r ph *
        (rowScale s.parameters.parameters (s.frequency m) r * ∑ j : Fin 17,
          active (s.order .poloidal) (s.order .transverse) j *
            ((entries j r : ℝ) * x j ph))

def rowPair (s : Slab) (x : SplitState) (m : Fin 3) (entries : Fin 17 → Fin 17 → ℚ) : ℝ :=
  coefficientRowPair s (x.coefficients m) m entries

private theorem formPair_rows (s : Slab) (x : Coefficients) (m : Fin 3)
    (L : W s.parameters.parameters.semanticPoint (s.frequency m) →L[ℝ]
      StrongDual ℝ (W s.parameters.parameters.semanticPoint (s.frequency m)))
    (entries : Fin 17 → Fin 17 → ℚ)
    (basis : ∀ (j r : Fin 17) (a ph : Fin 2),
      L (basisForm s.parameters.parameters (s.frequency m) j a)
        (basisForm s.parameters.parameters (s.frequency m) r ph) =
          if a = ph then rowScale s.parameters.parameters (s.frequency m) r * (entries j r : ℝ) else 0) :
    let v := value s.parameters.parameters (s.frequency m) (s.order .poloidal) (s.order .transverse) x
    L v v = coefficientRowPair s x m entries := by
  dsimp only
  rw [residual_work]
  unfold rowWork coefficientRowPair
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ph _ => ?_
  have row := evaluate_matrix s.parameters.parameters (s.frequency m) s.order L entries basis x r ph
  simp only [activeQ_cast] at row
  exact congrArg (fun a => active (s.order .poloidal) (s.order .transverse) r * x r ph * a) row

private theorem massPair_rows (s : Slab) (x : Coefficients) (m : Fin 3) :
    let p := s.parameters.parameters
    let k := s.frequency m
    let v := value p k (s.order .poloidal) (s.order .transverse) x
    ‖stateInclusion p.semanticPoint k v‖ ^ 2 = coefficientRowPair s x m (massQ s.parameters k) := by
  dsimp only
  rw [← real_inner_self_eq_norm_sq, ← pivot_apply]
  let p := s.parameters.parameters
  let k := s.frequency m
  let M := (pivot p.semanticPoint k).comp (stateInclusion p.semanticPoint k)
  exact formPair_rows s x m M _ (nativeMass_basis s.parameters k)

/-- The restoring and kinematic terms cancel when the spatial rows are tested
against the same state. The remaining contraction is the viscous power. -/
theorem viscous_rows (s : Slab) (x : SplitState) (m : Fin 3) :
    rowPair s x m (spatialQ s.parameters (s.frequency m)) =
      ‖formVelocity s.parameters.parameters.semanticPoint (s.frequency m) (s.form m x)‖ ^ 2 := by
  rw [← coupledForm_self]
  exact (formPair_rows s (x.coefficients m) m _ _ (nativeSpatial_basis s.parameters (s.frequency m))).symm

private theorem gramMass (p : RationalParameters) (m : Fin 3) (s : Sector) (j i : Fin 8) :
    (match s with
     | .poloidal => poloidalMassQ p (responseBand.frequency m) j i
     | .transverse => transverseMassQ p (responseBand.frequency m) j i) =
      p.density * p.depth * gramEntry p.depth p.fundamental s m i j := by
  have wave : p.lambda (responseBand.frequency m) = squareQ p.fundamental m := by
    unfold RationalParameters.lambda squareQ Projection.waveQ integerWave
    rw [catalogue_words]
    ring
  cases s
  · change poloidalMassQ p (responseBand.frequency m) j i = _
    simp only [poloidalMassQ, gramEntry, Stretching.shapeQ, wave]
    rw [mul_comm (poloidal j).polynomial (poloidal i).polynomial,
      mul_comm (poloidal j).polynomial.derivative (poloidal i).polynomial.derivative]
  · change transverseMassQ p (responseBand.frequency m) j i = _
    simp only [transverseMassQ, gramEntry, Stretching.shapeQ, wave]
    rw [mul_comm (transversePotential j).polynomial.derivative (transversePotential i).polynomial.derivative]
    ring

private theorem massPair_mode (p : RationalParameters) (order : Order) (x : Fin 3 → Coefficients) (m : Fin 3) :
    let k := responseBand.frequency m
    ‖stateInclusion p.parameters.semanticPoint k
      (value p.parameters k (order .poloidal) (order .transverse) (x m))‖ ^ 2 =
      (∑ ph, ∑ i : Fin 8, basisWeight order (coefficientRate x) (0, m, ph, i) *
        rowMass p.density p.depth p.fundamental order (coefficientRate x) (0, m, ph, i)) +
      (∑ ph, ∑ i : Fin 8, basisWeight order (coefficientRate x) (1, m, ph, i) *
        rowMass p.density p.depth p.fundamental order (coefficientRate x) (1, m, ph, i)) +
      p.parameters.restoring (responseBand.frequency m) * ∑ ph, (x m heightRow ph)^2 := by
  dsimp only
  have rows : ‖stateInclusion p.parameters.semanticPoint (responseBand.frequency m)
    (value p.parameters (responseBand.frequency m) (order .poloidal) (order .transverse) (x m))‖ ^ 2 = _ :=
    massPair_rows (responseSlab p order) (x m) m
  rw [rows, coefficientRowPair, sum_rows]
  simp_rw [sum_rows]
  simp only [responseSlab, massQ, rowKind_poloidal, rowKind_transverse, rowKind_height,
    active_p, active_t, Rat.cast_zero, Rat.cast_one, zero_mul, mul_zero, one_mul,
    Finset.sum_const_zero, add_zero, zero_add]
  congr 1
  · congr 1
    · have h (i : Fin 8) : rowScale p.parameters (responseBand.frequency m) (poloidalRow i) = 1 := by
        simp [rowScale, poloidalRow, show i.val ≠ 16 by omega]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ph _ => Finset.sum_congr rfl fun i _ => ?_
      have mass (j : Fin 8) := gramMass p m .poloidal j i
      simp only [h, one_mul, coefficientRate, basisWeight, rowMass,
        show basisSector (0 : Fin 2) = .poloidal by rfl] at *
      simp only [mass, Rat.cast_mul, Finset.mul_sum]
      by_cases hi : i.val < order .poloidal <;> simp only [hi, if_true, if_false, one_mul, zero_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.val < order .poloidal
      · simp only [if_pos hj, one_mul]
        ring
      · simp only [if_neg hj, zero_mul, mul_zero]
    · have h (i : Fin 8) : rowScale p.parameters (responseBand.frequency m) (transverseRow i) = 1 := by
        simp [rowScale, transverseRow, show 8 + i.val ≠ 16 by omega]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ph _ => Finset.sum_congr rfl fun i _ => ?_
      have mass (j : Fin 8) := gramMass p m .transverse j i
      simp only [h, one_mul, coefficientRate, basisWeight, rowMass,
        show basisSector (1 : Fin 2) = .transverse by rfl] at *
      simp only [mass, Rat.cast_mul, Finset.mul_sum]
      by_cases hi : i.val < order .transverse <;> simp only [hi, if_true, if_false, one_mul, zero_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.val < order .transverse
      · simp only [if_pos hj, one_mul]
        ring
      · simp only [if_neg hj, zero_mul, mul_zero]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ph _ => by simp [active, rowScale, heightRow]; ring

theorem coefficient_energy_physical (p : RationalParameters) (order : Order) (x : Fin 3 → Coefficients) :
    (∑ m : Fin 3, let k := responseBand.frequency m
      FreeSurfaceResponse.Temporal.energy (stateInclusion p.parameters.semanticPoint k
        (value p.parameters k (order .poloidal) (order .transverse) (x m)))) =
      slabKineticEnergy p.parameters (activeVelocity p.parameters order (coefficientRate x)) +
        coefficientSurfaceEnergy p.parameters x := by
  simp only [FreeSurfaceResponse.Temporal.energy, slabKineticEnergy, coefficientSurfaceEnergy]
  rw [← Finset.sum_div, massPair_active p.parameters p.density p.depth p.fundamental rfl rfl rfl, ← add_div]
  congr 1
  simp only [impulseAction, BasisIndex, Fintype.sum_prod_type]
  rw [Fin.sum_univ_two, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => massPair_mode p order x m

theorem energy_physical (p : RationalParameters) (order : Order) (x : SplitState) :
    (responseSlab p order).energy x =
      slabKineticEnergy p.parameters (activeVelocity p.parameters order (physicalRate x)) +
        surfaceEnergy p.parameters x := by
  have h := coefficient_energy_physical p order x.coefficients
  rw [coefficientRate_split] at h
  exact h

def nativeEnergy (p : RationalParameters) (order : Order) (x : SplitState) : Radical :=
  nativeReferenceKinetic p.density p.depth p.fundamental order x.rational.velocity x.inverseRootTwo.velocity +
    ∑ m, ∑ ph, algebraMap ℚ Radical (p.restoring (responseBand.frequency m) / 2) * exactElevation x m ph ^ 2

theorem nativeEnergy_denotes (p : RationalParameters) (order : Order) (x : SplitState) :
    realRadical (nativeEnergy p order x) = (responseSlab p order).energy x := by
  rw [energy_physical]
  simp only [nativeEnergy, map_add, nativeReferenceKinetic_denotes p.parameters _ _ _ rfl rfl rfl,
    physicalRate, map_sum, map_mul, map_pow, AlgHom.commutes,
    exactElevation_denotes, surfaceEnergy, Finset.sum_div, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ph _ => ?_
  change ((p.restoring (responseBand.frequency m) / 2 : ℚ) : ℝ) * _ = _
  rw [Rat.cast_div, Rat.cast_ofNat, p.restoring_cast]
  ring

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake
