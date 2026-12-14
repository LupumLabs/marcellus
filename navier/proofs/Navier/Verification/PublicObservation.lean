import Navier.Verification.PublicReturn
import Navier.Verification.CheckedObservation

/-! Readings retain the complete public owner and its checked installation evidence. -/

namespace Navier.Verification.PublicObservation

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory
open MinervaExtract Navier.SourceProofs PublicReturn

variable [PublicTypes]

abbrev Witness (initial : Owner) (policy : Policy.AdmittedPolicy) := Sigma (Installed initial policy)

def projectWitness {initial : Owner} {policy : Policy.AdmittedPolicy}
    (witness : Witness initial policy) : CheckedObservation.Witness (project initial) policy :=
  ⟨(witness.1.1, project witness.1.2), witness.2.checked⟩

abbrev Reading {initial : Owner} {policy : Policy.AdmittedPolicy}
    (selected : observation.DelayObservation) (witness : Witness initial policy) :=
  CheckedObservation.Reading selected (projectWitness witness)

def bind {initial : Owner} {policy : Policy.AdmittedPolicy}
    (selected : observation.DelayObservation) (witness : Witness initial policy) : Reading selected witness :=
  CheckedObservation.bind selected (projectWitness witness)

theorem reading_source {initial : Owner} {policy : Policy.AdmittedPolicy}
    (selected : observation.DelayObservation) (witness : Witness initial policy) (reading : Reading selected witness) :
    observation.DelayObservation.read selected witness.1.1.2 witness.1.2.1.budget witness.1.2.2 = ok reading.val :=
  reading.property

theorem exact_inventory {initial : Owner} {policy : Policy.AdmittedPolicy}
    (witness : Witness initial policy) (reading : Reading .ExactInventory witness) :
    reading.val = true ↔
      ((Adapter.words (Construction.buffer initial.1.state)).val.map Word.magnitude).sum =
        ((Adapter.words (Construction.buffer witness.1.2.1.state)).val.map Word.magnitude).sum :=
  CheckedObservation.exact_inventory (projectWitness witness) reading

theorem checker_credit {initial : Owner} {policy : Policy.AdmittedPolicy}
    (witness : Witness initial policy) (reading : Reading .CheckerCredit witness) :
    reading.val = true ↔ 1 < initial.2.remaining.val :=
  CheckedObservation.checker_credit (projectWitness witness) reading

theorem delay_allowances {initial : Owner} {policy : Policy.AdmittedPolicy}
    (witness : Witness initial policy) (reading : Reading .DelayAllowances witness) :
    reading.val = true ↔ 1 < initial.1.budget.accepted.val ∧ 1 < initial.1.budget.attempts.val :=
  CheckedObservation.delay_allowances (projectWitness witness) reading

abbrev Observed (initial : Owner) (policy : Policy.AdmittedPolicy) (selected : observation.DelayObservation) :=
  Sigma (Reading (initial := initial) (policy := policy) selected)

variable [PublicOperations]

abbrev Computation (initial : Owner) (policy : Policy.AdmittedPolicy) (selected : observation.DelayObservation) :=
  ResultModel.Dependent.Computation (Observed initial policy selected) (Sigma (Refused initial policy))

def decorate {initial : Owner} {policy : Policy.AdmittedPolicy}
    (selected : observation.DelayObservation) (result : PublicReturn.Certified initial policy) :
    Computation initial policy selected :=
  ResultModel.Dependent.chain result (fun witness => ok (.Ok ⟨witness, bind selected witness⟩))

def forget {initial : Owner} {policy : Policy.AdmittedPolicy} {selected : observation.DelayObservation}
    (result : Computation initial policy selected) : PublicReturn.Certified initial policy :=
  ResultModel.Dependent.chain result (fun observed => ok (.Ok observed.1))

omit [PublicOperations] in
theorem forget_decorate {initial : Owner} {policy : Policy.AdmittedPolicy}
    (selected : observation.DelayObservation) (result : PublicReturn.Certified initial policy) :
    forget (decorate selected result) = result := by
  cases result with
  | ok inner => cases inner <;> rfl
  | fail _ => rfl
  | div => rfl

def run (initial : Owner) (target : F64) (policy : Policy.AdmittedPolicy) (selected : observation.DelayObservation) :
    Computation initial policy selected :=
  decorate selected (PublicReturn.certifiedRun initial target policy)

theorem run_erases (initial : Owner) (target : F64) (policy : Policy.AdmittedPolicy)
    (selected : observation.DelayObservation) :
    PublicReturn.erase initial policy (forget (run initial target policy selected)) =
      Simulation.advance_until_checked initial.1 target policy.val initial.2 := by
  rw [run, forget_decorate, PublicReturn.certifiedRun_erases]

omit [PublicOperations] in
theorem continuation_erases {initial : Owner} {policy : Policy.AdmittedPolicy} {B : Type}
    (selected : observation.DelayObservation) (result : PublicReturn.Certified initial policy)
    (next : Observed initial policy selected →
      ResultModel.Dependent.Computation B (Sigma (Refused initial policy)))
    (sourceNext : Witness initial policy → Bool →
      ResultModel.Dependent.Computation B (Sigma (Refused initial policy)))
    (agrees : ∀ observed, next observed = sourceNext observed.1 observed.2.val) :
    ResultModel.Dependent.chain (decorate selected result) next =
      ResultModel.Dependent.chain result (fun witness => sourceNext witness
        (Observation.readout selected witness.1.1.2 witness.1.2.1.budget witness.1.2.2)) := by
  rw [decorate, ResultModel.Dependent.chain_assoc]
  congr 1
  funext witness
  exact agrees ⟨witness, bind selected witness⟩

end Navier.Verification.PublicObservation

/-- info: 'Navier.Verification.PublicObservation.reading_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PublicObservation.reading_source

/-- info: 'Navier.Verification.PublicObservation.exact_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PublicObservation.exact_inventory

/-- info: 'Navier.Verification.PublicObservation.checker_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PublicObservation.checker_credit

/-- info: 'Navier.Verification.PublicObservation.delay_allowances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PublicObservation.delay_allowances

/-- info: 'Navier.Verification.PublicObservation.forget_decorate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PublicObservation.forget_decorate

/-- info: 'Navier.Verification.PublicObservation.run_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PublicObservation.run_erases

/-- info: 'Navier.Verification.PublicObservation.continuation_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PublicObservation.continuation_erases
