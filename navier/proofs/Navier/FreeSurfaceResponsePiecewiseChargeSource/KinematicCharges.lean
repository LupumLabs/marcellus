import Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCalls

/-! Exact scalar charges from the actual successful phase tail. KinematicInputs
are local graph invariants built by source chart/phase composition, never a
runtime certificate or a final producer assumption. -/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCharges

open WordMeaning ReconstructionInterface FieldCalls KinematicCalls FluxInterface
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurface.PiecewiseCharge
open free_surface.response.piecewise_flow.charge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

structure KinematicInputs (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData)
    (chart : kernel.Chart) (data : kernel.ModeData) (block : kernel.BlockValues)
    (rawS rawT : Fin 2 → ℚ) : Prop where
  valid : c.Valid
  mode_meaning : ModeMeaning c mode data
  block_meaning : BlockMeaning c mode b chart.fractional block rawS rawT
  totals : ShapeReconstruction.TotalsMeaning b chart.fractional block.totals
  p : (natDenote chart.p : ℚ)=c.P
  duration_numerator : rational (entry chart.«parameters» (6 : Fin 7))=c.a 6
  norm : (natDenote chart.norm : ℚ)=ChartMoments.normDenominator

theorem duration_numerator (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData)
    (chart : kernel.Chart) (data : kernel.ModeData) (block : kernel.BlockValues) (rawS rawT : Fin 2 → ℚ)
    (inputs : KinematicInputs c mode b chart data block rawS rawT) : c.a 6=c.P*b.duration := by
  rw [inputs.block_meaning.duration,ChartAlgebra.Chart.duration]
  field_simp [ne_of_gt inputs.valid.1]

theorem theta_rate_meaning (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData)
    (chart : kernel.Chart) (data : kernel.ModeData) (block : kernel.BlockValues) (rawS rawT : Fin 2 → ℚ)
    (inputs : KinematicInputs c mode b chart data block rawS rawT) (time : Fin 3) :
    thetaRate block.eta time=shapeDenominator chart.fractional*b.duration*
      scalarRatePowers b.duration (scalarPowers b.eta) time := by
  have nonzero : b.duration≠0 := by
    rw [inputs.block_meaning.duration]
    exact ne_of_gt (ChartAlgebra.Chart.duration_pos c inputs.valid)
  fin_cases time <;>
    norm_num [thetaRate,scalarRatePowers,inputs.block_meaning.eta,scalarPowers,TensorCell.interpolate,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] <;>
    field_simp [nonzero]

theorem kinematic_polynomial_successful (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData)
    (chart : kernel.Chart) (data : kernel.ModeData) (block : kernel.BlockValues) (rawS rawT : Fin 2 → ℚ)
    (inputs : KinematicInputs c mode b chart data block rawS rawT)
    (ctx : Context) (output : TimeValues) (next : Context)
    (actual : kernel.kinematic_polynomial ctx chart block=ok (.Ok output,next)) :
    ∀ time,timeRational output time=shapeDenominator chart.fractional*c.a 6*b.kappa time := by
  intro time
  rw [KinematicCalls.kinematic_polynomial_successful ctx chart block output next actual time,kinematicCoefficient,
    (inputs.totals time).1,ShapeReconstruction.cumulative_full _ 9 (by decide),
    inputs.duration_numerator,inputs.p,theta_rate_meaning c mode b chart data block rawS rawT inputs time,
    duration_numerator c mode b chart data block rawS rawT inputs]
  unfold BlockData.kappa
  ring

theorem kinematic_polynomial_original_duration (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData)
    (chart : kernel.Chart) (data : kernel.ModeData) (block : kernel.BlockValues) (rawS rawT : Fin 2 → ℚ)
    (inputs : KinematicInputs c mode b chart data block rawS rawT)
    (ctx : Context) (output : TimeValues) (next : Context)
    (actual : kernel.kinematic_polynomial ctx chart block=ok (.Ok output,next)) :
    ∀ time,timeRational output time=shapeDenominator chart.fractional*c.P*c.duration*b.kappa time := by
  intro time
  rw [kinematic_polynomial_successful c mode b chart data block rawS rawT inputs ctx output next actual time,
    duration_numerator c mode b chart data block rawS rawT inputs,inputs.block_meaning.duration]
  ring

theorem scalar_time_moment_scaled (factor : ℚ) (a : Fin 3 → ℚ) :
    scalarTimeMoment (fun time => factor*a time)=factor^2*scalarTimeMoment a := by
  unfold scalarTimeMoment
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem kinematic_time_square_successful (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData)
    (chart : kernel.Chart) (data : kernel.ModeData) (block : kernel.BlockValues) (rawS rawT : Fin 2 → ℚ)
    (inputs : KinematicInputs c mode b chart data block rawS rawT)
    (ctx : Context) (values : TimeValues) (middle : Context) (output : Register 160#usize) (next : Context)
    (actual : kernel.kinematic_polynomial ctx chart block=ok (.Ok values,middle))
    (square : polynomial.time_square middle values=ok (.Ok output,next)) :
    (natDenote output : ℚ)=540*(shapeDenominator chart.fractional)^2*(c.a 6)^2*scalarTimeMoment b.kappa := by
  have coefficients := kinematic_polynomial_successful c mode b chart data block rawS rawT inputs ctx values middle actual
  have coefficientFunction : timeRational values=(fun time => (shapeDenominator chart.fractional*c.a 6)*b.kappa time) := funext coefficients
  have moment := MomentResults.time_square_normalized middle values output next square
  calc
    _ = 540*scalarTimeMoment (timeRational values) := by linarith [moment]
    _ = _ := by rw [coefficientFunction,scalar_time_moment_scaled]; ring

structure ScalarStep (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData)
    (fractional : U32) (before after : kernel.Accumulated) : Prop where
  kinematic : (natDenote after.kinematic : ℚ)=(natDenote before.kinematic : ℚ)+
    ChartAlgebra.Rnum c mode*(540*(shapeDenominator fractional)^2*(c.a 6)^2*scalarTimeMoment b.kappa)
  kinematic_charge : ((natDenote after.kinematic : ℚ)-(natDenote before.kinematic : ℚ))/
    ChartAlgebra.kDenominator c (shapeDenominator fractional)=b.K
  energy : (natDenote after.energy : ℚ)=(natDenote before.energy : ℚ)+
    (shapeDenominator fractional)^2*ChartMoments.normDenominator*ChartAlgebra.energyWeight c mode 3*
      (∑ time,scalarPowers b.eta time)^2
  surface_energy : ((natDenote after.energy : ℚ)-(natDenote before.energy : ℚ))/
    ChartAlgebra.eDenominator c (shapeDenominator fractional) ChartMoments.normDenominator=
      (b.physical.R/2)*(∑ time,scalarPowers b.eta time)^2
  momentum : after.momentum=before.momentum

/-- The actual scalar-tail call graph determines both accumulator increments.
No caller supplies a square/moment, an endpoint value, or a charge identity. -/
theorem scalar_tail_successful (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData)
    (chart : kernel.Chart) (data : kernel.ModeData) (block : kernel.BlockValues) (rawS rawT : Fin 2 → ℚ)
    (inputs : KinematicInputs c mode b chart data block rawS rawT)
    (ctx : Context) (initial output : kernel.Accumulated) (next : Context)
    (calls : ScalarTailCalls ctx chart data block initial output next) :
    ScalarStep c mode b chart.fractional initial output := by
  have squareValue := kinematic_time_square_successful c mode b chart data block rawS rawT inputs
    ctx calls.values calls.c1 calls.moment calls.c2 calls.kinematic calls.square
  have restoringValue : (natDenote calls.restored : ℚ)=(natDenote calls.moment : ℚ)*ChartAlgebra.Rnum c mode := by
    have meaning := ArithmeticFacts.verified.mul_nat 160#usize calls.c2 calls.moment data.restoring calls.restored calls.c3 calls.restoring
    have cast : (natDenote calls.restored : ℚ)=(natDenote calls.moment : ℚ)*(natDenote data.restoring : ℚ) := by exact_mod_cast meaning
    simpa only [inputs.mode_meaning.restoring] using cast
  have kinematicAdded : (natDenote output.kinematic : ℚ)=(natDenote initial.kinematic : ℚ)+
      ChartAlgebra.Rnum c mode*(natDenote calls.moment : ℚ) := by
    have outputValue : output.kinematic=calls.kinematicSum := congrArg (fun state => state.kinematic) calls.outcome
    rw [outputValue]
    have meaning := FluxCalls.add_positive_successful calls.c3 initial.kinematic calls.restored calls.kinematicSum calls.c4 calls.kinematic_add
    have cast : (natDenote calls.kinematicSum : ℚ)=(natDenote initial.kinematic : ℚ)+(natDenote calls.restored : ℚ) := by exact_mod_cast meaning
    rw [cast,restoringValue]
    ring
  have eta01Meaning := add_rational ArithmeticFacts.verified calls.c4 _ _ calls.eta01 calls.c5 calls.eta01_add
  have etaEndMeaning := add_rational ArithmeticFacts.verified calls.c5 _ _ calls.etaEnd calls.c6 calls.eta_end_add
  have etaEndpoint : rational calls.etaEnd=shapeDenominator chart.fractional*∑ time,scalarPowers b.eta time := by
    rw [etaEndMeaning,eta01Meaning]
    change timeRational block.eta 0+timeRational block.eta 1+timeRational block.eta 2=_
    simp only [inputs.block_meaning.eta]
    norm_num [scalarPowers,TensorCell.interpolate,Fin.sum_univ_succ,Fin.succ,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    ring
  have squareMagnitude : (natDenote calls.etaSquare : ℚ)=(rational calls.etaEnd)^2 := by
    have product := ArithmeticFacts.verified.mul_nat 160#usize calls.c6 calls.etaEnd.magnitude calls.etaEnd.magnitude calls.etaSquare calls.c7 calls.eta_square
    have magnitude := MomentCalls.magnitude_square calls.etaEnd
    have same : (natDenote calls.etaSquare : ℤ)=(intDenote calls.etaEnd)^2 := by
      rw [product,Nat.cast_mul,←pow_two]
      exact magnitude
    change (natDenote calls.etaSquare : ℚ)=(intDenote calls.etaEnd : ℚ)^2
    exact_mod_cast same
  have normValue : (natDenote calls.etaNorm : ℚ)=(natDenote calls.etaSquare : ℚ)*ChartMoments.normDenominator := by
    have product := ArithmeticFacts.verified.mul_nat 160#usize calls.c7 calls.etaSquare chart.norm calls.etaNorm calls.c8 calls.norm_square
    have cast : (natDenote calls.etaNorm : ℚ)=(natDenote calls.etaSquare : ℚ)*(natDenote chart.norm : ℚ) := by exact_mod_cast product
    simpa only [inputs.norm] using cast
  have energyValue : (natDenote calls.etaEnergy : ℚ)=(shapeDenominator chart.fractional)^2*
      ChartMoments.normDenominator*ChartAlgebra.energyWeight c mode 3*(∑ time,scalarPowers b.eta time)^2 := by
    have product := ArithmeticFacts.verified.mul_nat 160#usize calls.c8 calls.etaNorm (entry data.energy_weights (3 : Fin 4)) calls.etaEnergy calls.c9 calls.energy_weight
    have cast : (natDenote calls.etaEnergy : ℚ)=(natDenote calls.etaNorm : ℚ)*(natDenote (entry data.energy_weights (3 : Fin 4)) : ℚ) := by exact_mod_cast product
    rw [cast,inputs.mode_meaning.energy,normValue,squareMagnitude,etaEndpoint]
    ring
  have energyAdded : (natDenote output.energy : ℚ)=(natDenote initial.energy : ℚ)+
      (shapeDenominator chart.fractional)^2*ChartMoments.normDenominator*ChartAlgebra.energyWeight c mode 3*
        (∑ time,scalarPowers b.eta time)^2 := by
    rw [calls.outcome]
    have meaning := FluxCalls.add_positive_successful calls.c9 initial.energy calls.etaEnergy calls.energySum next calls.energy_add
    have cast : (natDenote calls.energySum : ℚ)=(natDenote initial.energy : ℚ)+(natDenote calls.etaEnergy : ℚ) := by exact_mod_cast meaning
    dsimp only
    rw [cast,energyValue]
  have Cnonzero : shapeDenominator chart.fractional≠0 := ne_of_gt (shapeDenominator_positive _)
  have normalizedSquare : (natDenote calls.moment : ℚ)/
      ((shapeDenominator chart.fractional)^2*(c.a 6)^2*540)=scalarTimeMoment b.kappa := by
    rw [squareValue]
    field_simp [Cnonzero,ne_of_gt (inputs.valid.2 6)]
  have Nnonzero : ChartMoments.normDenominator≠0 := by
    norm_num [ChartMoments.normDenominator,ChartMoments.spatialNorm,ChartMoments.oddScale]
  refine {
    kinematic := by rw [kinematicAdded,squareValue]
    kinematic_charge := ?_
    energy := energyAdded
    surface_energy := ?_
    momentum := by rw [calls.outcome]
  }
  · rw [kinematicAdded,add_sub_cancel_left]
    exact ChartAlgebra.kinematic_block c inputs.valid _ Cnonzero mode b
      inputs.block_meaning.physical inputs.block_meaning.duration _ normalizedSquare
  · rw [energyAdded,add_sub_cancel_left]
    have ratio : ChartAlgebra.energyWeight c mode (3 : Fin 4)/ChartAlgebra.Eden c=(c.physical mode).R/2 := by
      simpa only [ChartAlgebra.energyMeaning,ChartAlgebra.row4] using
        ChartAlgebra.energy_weight_ratio c inputs.valid mode (3 : Fin 4)
    rw [inputs.block_meaning.physical,←ratio,ChartAlgebra.eDenominator]
    field_simp [Cnonzero,Nnonzero,ne_of_gt (ChartAlgebra.Eden_pos c inputs.valid)]

/-- Only the actual emitted phase return is assumed here. The source composer
constructs KinematicInputs for the actual extracted block and chart, then uses
the scalar result after the actual returned element accumulator. -/
theorem evaluate_phase_scalar (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (data : kernel.ModeData) (initial : kernel.Accumulated) (phase : Usize)
    (output : kernel.Accumulated) (next : Context)
    (actual : kernel.evaluate_phase ctx packet dual chart data initial phase=ok (.Ok (),next,output)) :
    ∃ calls : PhaseCalls ctx packet dual chart data initial phase output next,
      ∀ (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData) (rawS rawT : Fin 2 → ℚ),
        KinematicInputs c mode b chart data calls.block rawS rawT →
          ScalarStep c mode b chart.fractional calls.elements output := by
  obtain ⟨calls⟩ := evaluate_phase_calls ctx packet dual chart data initial phase output next actual
  refine ⟨calls,?_⟩
  intro c mode b rawS rawT inputs
  exact scalar_tail_successful c mode b chart data calls.block rawS rawT inputs
    {calls.c6 with stage := .Combine} calls.elements output next calls.scalar

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCharges

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCharges.kinematic_polynomial_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCharges.kinematic_polynomial_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCharges.kinematic_polynomial_original_duration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCharges.kinematic_polynomial_original_duration

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCharges.kinematic_time_square_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCharges.kinematic_time_square_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCharges.scalar_tail_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCharges.scalar_tail_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCharges.evaluate_phase_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCharges.evaluate_phase_scalar
