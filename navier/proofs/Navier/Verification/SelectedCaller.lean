import Navier.Selection.Checked
import Navier.Verification.ObservedCaller

/-! A checked selector retains the public caller's complete indexed return and history. -/

namespace Navier.Verification.SelectedCaller

open Aeneas Aeneas.Std Result
open Navier.SourceProofs Navier.SourceProofs.Selection
open NavierSource.hybrid NavierSource.inventory NavierSource.hybrid.selection

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

theorem observed_return (selector : Selector) (choose : Bool → Bool)
    (selection : ∀ receipt readout, Selector.select selector receipt readout = ok (.Ok (choose readout)))
    (original : Caller.AdmittedPlan) (initial : Caller.Owner) (policy : Policy.AdmittedPolicy)
    (returned : Caller.Returned) :
    Selector.execute selector original.val initial.1 policy.val initial.2 = ok (Routing.embed choose returned) ↔
      ∃ evidence, Navier.Verification.ObservedCaller.run (Routing.admitted choose original) initial policy =
        ok ⟨returned, evidence⟩ := by
  rw [Routing.returned_iff selector choose selection]
  exact (Navier.Verification.ObservedCaller.run_returns (Routing.admitted choose original) initial policy returned)

theorem checked_return (source : Checked) (original : Caller.AdmittedPlan)
    (initial : Caller.Owner) (policy : Policy.AdmittedPolicy) (returned : Caller.Returned) :
    Selector.execute source.native original.val initial.1 policy.val initial.2 =
        ok (Routing.embed source.output returned) ↔
      ∃ evidence, ObservedCaller.run (Routing.admitted source.output original) initial policy =
        ok ⟨returned, evidence⟩ :=
  observed_return source.native source.output (binding_selection source.binding) original initial policy returned

end Navier.Verification.SelectedCaller

/-- info: 'Navier.Verification.SelectedCaller.observed_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.SelectedCaller.observed_return
/-- info: 'Navier.Verification.SelectedCaller.checked_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.SelectedCaller.checked_return
