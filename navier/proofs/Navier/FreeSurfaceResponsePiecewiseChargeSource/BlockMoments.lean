import Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementMoments

/-! Whole-mesh weighted accounts and physical I/endpoint-energy normalizers.
The scalar surface contribution is included algebraically here; its actual
emitted return is proved by the phase/scalar source owner. -/
open Aeneas Aeneas.Std
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.BlockMoments
open ReconstructionInterface FluxInterface ElementCharges
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

theorem block_momentum_account (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData) (fractional : U32) :
    momentumElements c mode b fractional=momentumScale c fractional*
      ∑ component,ChartAlgebra.weight c mode component*ChartAlgebra.blockMoments b component := by
  unfold momentumElements momentumElement
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro component _
  rw [←Finset.mul_sum,ElementMoments.block_flux_moment]
  ring

theorem block_energy_account (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData) (fractional : U32) :
    energyElements c mode b fractional=energyScale fractional*
      ∑ component : Fin 3,ChartAlgebra.energyWeight c mode ⟨component.val,by omega⟩*
        ChartAlgebra.endpointMoments (b.v 2) (b.B 2) (b.eta 2) ⟨component.val,by omega⟩ := by
  unfold energyElements energyElement
  rw [←Finset.mul_sum,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro component _
  rw [←Finset.mul_sum,ElementMoments.block_endpoint_moment]

theorem scalar_endpoint (values : Fin 3 → ℚ) : (∑ time,scalarPowers values time)=values 2 := by
  norm_num [Fin.sum_univ_succ,scalarPowers,TensorCell.interpolate]
  ring

theorem norm_positive : 0<ChartMoments.normDenominator := by
  unfold ChartMoments.normDenominator ChartMoments.spatialNorm ChartMoments.oddScale
  positivity

theorem momentum_scale_positive (c : ChartAlgebra.Chart) (valid : c.Valid) (fractional : U32) :
    0<momentumScale c fractional := by
  have := shapeDenominator_positive fractional
  have := ChartAlgebra.A_pos c valid
  have := norm_positive
  unfold momentumScale
  positivity

theorem energy_scale_positive (fractional : U32) : 0<energyScale fractional := by
  have := shapeDenominator_positive fractional
  have := norm_positive
  unfold energyScale
  positivity

theorem block_momentum_normalized (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3)
    (b : BlockData) (fractional : U32) (physical : b.physical=c.physical mode) (duration : b.duration=c.duration) :
    c.a 6*momentumElements c mode b fractional/
      ChartAlgebra.iDenominator c (shapeDenominator fractional) ChartMoments.normDenominator=b.I := by
  let C := shapeDenominator fractional
  let N := ChartMoments.normDenominator
  let S := C^2*(ChartAlgebra.A c)^2*N
  let raw : Fin 4 → ℚ := fun component => S*ChartAlgebra.blockMoments b component
  have nonzero : S≠0 := ne_of_gt (momentum_scale_positive c valid fractional)
  have moments : ∀ component,raw component/(C^2*(ChartAlgebra.A c)^2*N)=ChartAlgebra.blockMoments b component := by
    intro component
    change (S*ChartAlgebra.blockMoments b component)/S=ChartAlgebra.blockMoments b component
    apply (div_eq_iff nonzero).2
    ring
  have account : momentumElements c mode b fractional=∑ component,ChartAlgebra.weight c mode component*raw component := by
    rw [block_momentum_account,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro component _
    dsimp only [raw,S,C,N,momentumScale]
    ring
  calc
    _=ChartAlgebra.momentumRatio c C N mode raw := by rw [account]; rfl
    _=b.I := ChartAlgebra.momentum_block c valid C N mode b physical duration raw moments

theorem block_energy_normalized (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3)
    (b : BlockData) (fractional : U32) (physical : b.physical=c.physical mode) :
    (energyElements c mode b fractional+
      (shapeDenominator fractional)^2*ChartMoments.normDenominator*ChartAlgebra.energyWeight c mode 3*
        (∑ time,scalarPowers b.eta time)^2)/
      ChartAlgebra.eDenominator c (shapeDenominator fractional) ChartMoments.normDenominator=
      endpointEnergy b.physical (b.v 2) (b.B 2) (b.eta 2) := by
  let C := shapeDenominator fractional
  let N := ChartMoments.normDenominator
  let S := C^2*N
  let moments := ChartAlgebra.endpointMoments (b.v 2) (b.B 2) (b.eta 2)
  let raw : Fin 4 → ℚ := fun component => S*moments component
  have nonzero : S≠0 := ne_of_gt (energy_scale_positive fractional)
  have normalizedMoments : ∀ component,raw component/(C^2*N)=moments component := by
    intro component
    change (S*moments component)/S=moments component
    apply (div_eq_iff nonzero).2
    ring
  have kinetic : energyElements c mode b fractional=
      ∑ component : Fin 3,ChartAlgebra.energyWeight c mode component.castSucc*raw component.castSucc := by
    rw [block_energy_account,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro component _
    dsimp only [raw,S,C,N,moments,energyScale]
    simp only [show (⟨component.val,by omega⟩ : Fin 4)=component.castSucc from Fin.ext rfl]
    ring
  have surface : C^2*N*ChartAlgebra.energyWeight c mode 3*(∑ time,scalarPowers b.eta time)^2=
      ChartAlgebra.energyWeight c mode (Fin.last 3)*raw (Fin.last 3) := by
    rw [scalar_endpoint]
    change S*ChartAlgebra.energyWeight c mode 3*(b.eta 2)^2=
      ChartAlgebra.energyWeight c mode (Fin.last 3)*(S*(b.eta 2)^2)
    rw [show (Fin.last 3 : Fin 4)=3 by decide]
    ring
  have account : energyElements c mode b fractional+C^2*N*ChartAlgebra.energyWeight c mode 3*
      (∑ time,scalarPowers b.eta time)^2=∑ component,ChartAlgebra.energyWeight c mode component*raw component := by
    rw [kinetic,surface]
    exact (Fin.sum_univ_castSucc (fun component : Fin 4 => ChartAlgebra.energyWeight c mode component*raw component)).symm
  calc
    _=ChartAlgebra.energyRatio c C N mode raw := by rw [account]; rfl
    _=endpointEnergy (c.physical mode) (b.v 2) (b.B 2) (b.eta 2) :=
      ChartAlgebra.energy_block c valid C N mode (b.v 2) (b.B 2) (b.eta 2) raw normalizedMoments
    _=_ := by rw [physical]

theorem original_momentum_account (c : ChartAlgebra.Chart) (mode : Fin 3)
    (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords) (phase : Fin 2) (fractional : U32) :
    let b := originalBlock packet dual mode phase
    momentumElements c mode b fractional=momentumScale c fractional*
      ∑ component,ChartAlgebra.weight c mode component*ChartAlgebra.blockMoments b component :=
  block_momentum_account c mode _ fractional

theorem original_energy_account (c : ChartAlgebra.Chart) (mode : Fin 3)
    (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords) (phase : Fin 2) (fractional : U32) :
    let b := originalBlock packet dual mode phase
    energyElements c mode b fractional=energyScale fractional*
      ∑ component : Fin 3,ChartAlgebra.energyWeight c mode ⟨component.val,by omega⟩*
        ChartAlgebra.endpointMoments (b.v 2) (b.B 2) (b.eta 2) ⟨component.val,by omega⟩ :=
  block_energy_account c mode _ fractional

theorem original_momentum_normalized (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3)
    (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords) (phase : Fin 2) (fractional : U32)
    (physical : (originalBlock packet dual mode phase).physical=c.physical mode)
    (duration : (originalBlock packet dual mode phase).duration=c.duration) :
    let b := originalBlock packet dual mode phase
    c.a 6*momentumElements c mode b fractional/
      ChartAlgebra.iDenominator c (shapeDenominator fractional) ChartMoments.normDenominator=b.I :=
  block_momentum_normalized c valid mode _ fractional physical duration

theorem original_energy_normalized (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3)
    (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords) (phase : Fin 2) (fractional : U32)
    (physical : (originalBlock packet dual mode phase).physical=c.physical mode) :
    let b := originalBlock packet dual mode phase
    (energyElements c mode b fractional+
      (shapeDenominator fractional)^2*ChartMoments.normDenominator*ChartAlgebra.energyWeight c mode 3*
        (∑ time,scalarPowers b.eta time)^2)/
      ChartAlgebra.eDenominator c (shapeDenominator fractional) ChartMoments.normDenominator=
      endpointEnergy b.physical (b.v 2) (b.B 2) (b.eta 2) :=
  block_energy_normalized c valid mode _ fractional physical

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.BlockMoments

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementMoments.original_flux_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementMoments.original_flux_sum

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementMoments.original_flux_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementMoments.original_flux_moment

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementMoments.original_endpoint_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementMoments.original_endpoint_sum

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementMoments.original_endpoint_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementMoments.original_endpoint_moment

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementMoments.original_flux_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementMoments.original_flux_support

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementMoments.original_endpoint_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementMoments.original_endpoint_support

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.BlockMoments.block_momentum_account' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.BlockMoments.block_momentum_account

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.BlockMoments.block_energy_account' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.BlockMoments.block_energy_account

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.BlockMoments.scalar_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.BlockMoments.scalar_endpoint

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.BlockMoments.original_momentum_account' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.BlockMoments.original_momentum_account

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.BlockMoments.original_energy_account' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.BlockMoments.original_energy_account

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.BlockMoments.original_momentum_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.BlockMoments.original_momentum_normalized

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.BlockMoments.original_energy_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.BlockMoments.original_energy_normalized
