import Navier.FreeSurfaceResponseEvolutionSource.Constructor
import Navier.FreeSurfaceResponseEvolutionSource.Allowance
import Navier.FreeSurfaceResponseResidualSource.PhysicalChargeLedgerPhase

/-! The actual constructor and all three readouts expose one source-derived
allowance for the same charge and its original stored duration. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseResidualSource
open Navier.SourceProofs.Arithmetic (denote)

namespace Navier.FreeSurfaceResponseEvolutionSource.Meaning

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response free_surface.response.residual
open Navier.FreeSurfaceResponseResidualSource

abbrev Bound := evolution.EvolutionEnergyBound

def allowanceQ (bound : Bound) : ℚ := Readouts.ratioQ ⟨bound.allowance,bound.denominator⟩

structure Contract (charge : residual.SquaredResidualCharge) (bound : Bound) : Prop where
  same_charge : bound.charge = charge
  charge_call : evolution.EvolutionEnergyBound.impl.charge bound = ok charge
  multiplier_call : evolution.EvolutionEnergyBound.initial_squared_multiplier bound = ok 4#u32
  allowance_call : evolution.EvolutionEnergyBound.residual_allowance bound =
    ok (⟨bound.allowance,bound.denominator⟩ : residual.SquaredRatio)
  denominator_positive : 0 < denote bound.denominator
  original_denominator_positive : 0 < denote charge.denominator
  exact_allowance : allowanceQ bound =
    4*(Readouts.componentQ charge 0+Readouts.componentQ charge 1) +
    8*Navier.FreeSurfaceResponse.ResidualWords.rationalWord charge.receipt.duration.bits.val*
      Readouts.componentQ charge 2

theorem successful (charge : residual.SquaredResidualCharge) (budget after : Budget) (bound : Bound)
    (called : evolution.SquaredResidualCharge.evolution_energy_bound charge budget = ok (.Ok bound,after)) :
    Contract charge bound := by
  obtain ⟨same,_,arithmetic⟩ := Constructor.successful charge budget after bound called
  obtain ⟨positive,original_positive,equation⟩ := Allowance.successful charge bound.allowance bound.denominator arithmetic
  exact ⟨same,by rw [Constructor.charge_readout_call,same],Constructor.initial_multiplier_call bound,
    Constructor.allowance_readout_call bound,positive,original_positive,equation⟩

/-- The actual readouts preserve the same charge, multiplier and exact
positive-denominator allowance derived from constructor success. -/
theorem successful_readouts (charge : residual.SquaredResidualCharge) (budget after : Budget) (bound : Bound)
    (called : evolution.SquaredResidualCharge.evolution_energy_bound charge budget = ok (.Ok bound,after))
    (borrowed : residual.SquaredResidualCharge) (multiplier : U32) (ratio : residual.SquaredRatio)
    (charge_read : evolution.EvolutionEnergyBound.impl.charge bound = ok borrowed)
    (multiplier_read : evolution.EvolutionEnergyBound.initial_squared_multiplier bound = ok multiplier)
    (allowance_read : evolution.EvolutionEnergyBound.residual_allowance bound = ok ratio) :
    borrowed = charge ∧ multiplier = 4#u32 ∧ 0 < denote ratio.denominator ∧
      Readouts.ratioQ ratio =
        4*(Readouts.componentQ charge 0+Readouts.componentQ charge 1) +
        8*Navier.FreeSurfaceResponse.ResidualWords.rationalWord charge.receipt.duration.bits.val*
          Readouts.componentQ charge 2 := by
  have meaning := successful charge budget after bound called
  rw [meaning.charge_call] at charge_read
  rw [meaning.multiplier_call] at multiplier_read
  rw [meaning.allowance_call] at allowance_read
  cases charge_read
  cases multiplier_read
  cases allowance_read
  exact ⟨rfl,rfl,meaning.denominator_positive,meaning.exact_allowance⟩

theorem allowance_real (charge : residual.SquaredResidualCharge) (bound : Bound)
    (meaning : Contract charge bound) :
    (allowanceQ bound : ℝ) =
      4*((Readouts.componentQ charge 0 : ℝ)+(Readouts.componentQ charge 1 : ℝ)) +
      8*PhysicalChargeLedgerPhase.originalDuration charge.receipt*(Readouts.componentQ charge 2 : ℝ) := by
  have converted := congrArg (fun value : ℚ => (value : ℝ)) meaning.exact_allowance
  push_cast at converted
  simpa only [Navier.FreeSurfaceResponse.ResidualWords.rationalWord_cast,
    PhysicalChargeLedgerPhase.originalDuration] using converted

end Navier.FreeSurfaceResponseEvolutionSource.Meaning
