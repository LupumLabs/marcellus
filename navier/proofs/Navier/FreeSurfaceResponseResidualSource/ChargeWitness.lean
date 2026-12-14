import Navier.FreeSurfaceResponseResidualSource.ResidualTraversal
import Navier.FreeSurfaceResponseResidualSource.MomentCanonical
import Navier.FreeSurfaceResponseResidualSource.ChargeNormalization

/-! Immutable source witnesses for one Setup and each subsequent visit. A visit
captures its actual completed storage; it does not accept residual columns or
give an arbitrary witness list completed-owner authority. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.ChargeWitness

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual TraversalContext
open Navier.SourceProofs.Arithmetic (denote)

noncomputable section

structure SetupWitness (receipt : Receipt) where
  admitted : State
  prepared : State
  history : AdmissionPrefix.History receipt 352 admitted
  called : step receipt admitted = ok (.Ok (), prepared)

def SetupWitness.capture (receipt : Receipt) (admitted prepared : State)
    (history : AdmissionPrefix.History receipt 352 admitted)
    (called : step receipt admitted = ok (.Ok (), prepared)) : SetupWitness receipt :=
  ⟨admitted, prepared, history, called⟩

def SetupWitness.inputs {receipt : Receipt} (setup : SetupWitness receipt) : assembly.Inputs :=
  setup.prepared.workspace.inputs

def SetupWitness.denominator {receipt : Receipt} (setup : SetupWitness receipt) : reference.Register 160#usize :=
  setup.prepared.workspace.denominator

theorem SetupWitness.context {receipt : Receipt} (setup : SetupWitness receipt) :
    SetupContext receipt setup.inputs :=
  SetupContext.of_setup receipt setup.admitted setup.prepared setup.history setup.called

theorem SetupWitness.denominator_call {receipt : Receipt} (setup : SetupWitness receipt) :
    assembly.denominator setup.inputs = ok (.Ok setup.denominator) := by
  obtain ⟨bits, inputs, denominator, _, _, _, _, called, installed_inputs, installed_denominator, _⟩ :=
    SetupInputs.setup_successful receipt setup.admitted setup.prepared setup.history setup.called
  change assembly.denominator setup.prepared.workspace.inputs = ok (.Ok setup.prepared.workspace.denominator)
  rw [installed_inputs, installed_denominator]
  exact called

def channelWord (channel : Fin 3) : Usize := word channel.val (by have := channel.isLt; omega)

@[simp] theorem channelWord_val (channel : Fin 3) : (channelWord channel).val = channel.val := rfl

theorem channelWord_source (channel : Usize) (bound : channel.val < 3) :
    channelWord ⟨channel.val, bound⟩ = channel := word_source channel (by omega)

structure VisitWitness {receipt : Receipt} (setup : SetupWitness receipt) (visit : Nat) where
  bound : visit < 6
  base : Workspace
  entry : State
  context : ResidualPrefix.Context receipt setup.inputs ⟨visit, bound⟩ base
  same_data : ResidualPrefix.SameData base entry.workspace
  denominator : entry.workspace.denominator = setup.denominator
  columns : ∀ kind : Fin 3,
    ResidualPrefix.Completed receipt setup.inputs ⟨visit, bound⟩ base entry.workspace kind
  moments : MomentCanonical.Completed entry
  mode_phase : entry.mode_phase.val = visit

def VisitWitness.capture {receipt : Receipt} (setup : SetupWitness receipt) (visit : Fin 6)
    (base : Workspace) (entry : State)
    (context : ResidualPrefix.Context receipt setup.inputs visit base)
    (same : ResidualPrefix.SameData base entry.workspace)
    (denominator : entry.workspace.denominator = setup.denominator)
    (columns : ∀ kind : Fin 3, ResidualPrefix.Completed receipt setup.inputs visit base entry.workspace kind)
    (moments : MomentCanonical.Completed entry) (mode_phase : entry.mode_phase.val = visit.val) :
    VisitWitness setup visit.val :=
  ⟨visit.isLt, base, entry, context, same, denominator, columns, moments, mode_phase⟩

theorem VisitWitness.inputs {receipt : Receipt} {setup : SetupWitness receipt} {visit : Nat}
    (witness : VisitWitness setup visit) : witness.entry.workspace.inputs = setup.inputs :=
  witness.same_data.inputs.trans witness.context.installed_inputs

theorem VisitWitness.denominator_call {receipt : Receipt} {setup : SetupWitness receipt} {visit : Nat}
    (witness : VisitWitness setup visit) :
    assembly.denominator witness.entry.workspace.inputs = ok (.Ok witness.entry.workspace.denominator) := by
  rw [witness.inputs, witness.denominator]
  exact setup.denominator_call

theorem VisitWitness.factors {receipt : Receipt} {setup : SetupWitness receipt} {visit : Nat}
    (witness : VisitWitness setup visit) :
    FactorAssembly.FactorsMeaning witness.entry.workspace.inputs
      (ResidualPrefix.catalogueWord ⟨visit, witness.bound⟩) witness.entry.workspace.factors := by
  rw [witness.inputs, witness.same_data.factors]
  exact witness.context.factors

theorem VisitWitness.exact_moments {receipt : Receipt} {setup : SetupWitness receipt} {visit : Nat}
    (witness : VisitWitness setup visit) : ChargeNormalization.MomentsExact witness.entry.workspace :=
  ChargeNormalization.completed_exact witness.entry witness.moments.traversal

def contribution {receipt : Receipt} {setup : SetupWitness receipt} {visit : Nat}
    (witness : VisitWitness setup visit) (channel : Fin 3) : ℤ :=
  SignedArithmetic.denote (ScaleAssembly.moment witness.entry.workspace (channelWord channel) channel.isLt) *
    (ScaleAssembly.factorValue witness.entry.workspace (channelWord channel) : ℤ)

theorem contribution_nonnegative {receipt : Receipt} {setup : SetupWitness receipt} {visit : Nat}
    (witness : VisitWitness setup visit) (channel : Fin 3) : 0 ≤ contribution witness channel := by
  unfold contribution
  exact mul_nonneg (ScaleAssembly.false_sign_nonnegative _
    (witness.moments.sign_bits (channelWord channel) channel.isLt)) (Int.natCast_nonneg _)

theorem contribution_cast {receipt : Receipt} {setup : SetupWitness receipt} {visit : Nat}
    (witness : VisitWitness setup visit) (channel : Fin 3) :
    (contribution witness channel : ℚ) =
      ChargeNormalization.componentNumerator witness.entry.workspace (channelWord channel) channel.isLt := by
  simp only [contribution, ChargeNormalization.componentNumerator, Int.cast_mul, Int.cast_natCast]

end
end Navier.FreeSurfaceResponseResidualSource.ChargeWitness
