import Navier.Verification.CheckedReturn
import Navier.Observation
import Mathlib.CategoryTheory.Functor.Const
import Mathlib.CategoryTheory.Types.Basic

/-! Observations retain the same checked-return witness that determines their label. -/

namespace Navier.Verification.CheckedObservation

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory
open MinervaExtract Navier.SourceProofs CheckedReturn

abbrev Witness (initial : Owner) (policy : Policy.AdmittedPolicy) := Sigma (Installed initial policy)

def label (selected : observation.DelayObservation) (returned : Value × Owner) : Bool :=
  Observation.readout selected returned.1.2 returned.2.2.1 returned.2.2.2

/-- An arbitrary Boolean cannot be paired with a witness without this source equation. -/
abbrev Reading {initial : Owner} {policy : Policy.AdmittedPolicy}
    (selected : observation.DelayObservation) (witness : Witness initial policy) :=
  { observed : Bool // observation.DelayObservation.read selected witness.1.1.2
      witness.1.2.2.1 witness.1.2.2.2 = ok observed }

def bind {initial : Owner} {policy : Policy.AdmittedPolicy}
    (selected : observation.DelayObservation) (witness : Witness initial policy) : Reading selected witness :=
  ⟨label selected witness.1, Observation.read_source _ _ _ _⟩

theorem reading_agrees {initial : Owner} {policy : Policy.AdmittedPolicy}
    (selected : observation.DelayObservation) (witness : Witness initial policy) (reading : Reading selected witness) :
    reading.val = label selected witness.1 := by
  have source := Observation.read_source selected witness.1.1.2 witness.1.2.2.1 witness.1.2.2.2
  exact Result.ok.inj (reading.property.symm.trans source)

theorem exact_inventory {initial : Owner} {policy : Policy.AdmittedPolicy}
    (witness : Witness initial policy) (reading : Reading .ExactInventory witness) :
    reading.val = true ↔
      ((Adapter.words (Construction.buffer initial.1)).val.map Word.magnitude).sum =
        ((Adapter.words (Construction.buffer witness.1.2.1)).val.map Word.magnitude).sum := by
  have accepted := Observation.exact_inventory_accepted _ _ _ _ witness.2.inventory
  have source : InventoryReport.is_exact witness.1.1.2.inventory = ok reading.val := reading.property
  rwa [source, Result.ok.injEq] at accepted

theorem checker_credit {initial : Owner} {policy : Policy.AdmittedPolicy}
    (witness : Witness initial policy) (reading : Reading .CheckerCredit witness) :
    reading.val = true ↔ 1 < initial.2.2.remaining.val := by
  rw [reading_agrees]
  simp only [label, Observation.readout, decide_eq_true_eq]
  have spent := witness.2.checks
  omega

theorem delay_allowances {initial : Owner} {policy : Policy.AdmittedPolicy}
    (witness : Witness initial policy) (reading : Reading .DelayAllowances witness) :
    reading.val = true ↔ 1 < initial.2.1.accepted.val ∧ 1 < initial.2.1.attempts.val := by
  rw [reading_agrees]
  simp only [label, Observation.readout, decide_eq_true_eq]
  have attempts := witness.2.attempts
  have accepted := witness.2.accepted
  omega

abbrev Observed (initial : Owner) (policy : Policy.AdmittedPolicy) (selected : observation.DelayObservation) :=
  Sigma (Reading (initial := initial) (policy := policy) selected)

abbrev Computation (initial : Owner) (cells : Usize) (policy : Policy.AdmittedPolicy)
    (selected : observation.DelayObservation) (E : Type) :=
  ResultModel.Dependent.Computation (Observed initial policy selected) (Sigma (Refused (E := E) initial cells policy))

def decorate {initial : Owner} {cells : Usize} {policy : Policy.AdmittedPolicy} {E : Type}
    (selected : observation.DelayObservation) (result : CheckedReturn.Certified initial cells policy E) :
    Computation initial cells policy selected E :=
  ResultModel.Dependent.chain result (fun witness => ok (.Ok ⟨witness, bind selected witness⟩))

def forget {initial : Owner} {cells : Usize} {policy : Policy.AdmittedPolicy}
    {selected : observation.DelayObservation} {E : Type} (result : Computation initial cells policy selected E) :
    CheckedReturn.Certified initial cells policy E :=
  ResultModel.Dependent.chain result (fun observed => ok (.Ok observed.1))

theorem forget_decorate {initial : Owner} {cells : Usize} {policy : Policy.AdmittedPolicy} {E : Type}
    (selected : observation.DelayObservation) (result : CheckedReturn.Certified initial cells policy E) :
    forget (decorate selected result) = result := by
  cases result with
  | ok inner => cases inner <;> rfl
  | fail _ => rfl
  | div => rfl

theorem continuation_erases {initial : Owner} {cells : Usize} {policy : Policy.AdmittedPolicy} {E B : Type}
    (selected : observation.DelayObservation) (result : CheckedReturn.Certified initial cells policy E)
    (next : Observed initial policy selected →
      ResultModel.Dependent.Computation B (Sigma (Refused (E := E) initial cells policy)))
    (sourceNext : Witness initial policy → Bool →
      ResultModel.Dependent.Computation B (Sigma (Refused (E := E) initial cells policy)))
    (agrees : ∀ observed, next observed = sourceNext observed.1 observed.2.val) :
    ResultModel.Dependent.chain (decorate selected result) next =
      ResultModel.Dependent.chain result (fun witness => sourceNext witness (label selected witness.1)) := by
  rw [decorate, ResultModel.Dependent.chain_assoc]
  congr 1
  funext witness
  exact agrees ⟨witness, bind selected witness⟩

variable {Builder E Preflight Build : Type}
variable (pre : core.ops.function.FnOnce Preflight State (core.result.Result Builder E))
  (num : core.ops.function.FnOnce Build (Builder × State) (core.result.Result (State × Acceptance) E))
  (initial : Owner) (cells : Usize) (policy : Policy.AdmittedPolicy)
  (preflight : Preflight) (build : Build) (selected : observation.DelayObservation)

def run : Computation initial cells policy selected E :=
  decorate selected (CheckedReturn.certifiedRun pre num initial cells policy preflight build)

theorem run_erases :
    CheckedReturn.erase initial cells policy (forget (run pre num initial cells policy preflight build selected)) =
      CheckedReturn.run pre num initial cells policy preflight build := by
  rw [run, forget_decorate]
  exact CheckedReturn.certifiedRun_erases _ _ _ _ _ _ _

open CategoryTheory

/-- World transport preserves a complete historical witness; execution is a separate operation. -/
def snapshotReadout {C : Type} [Category.{0} C] (initial : Owner) (policy : Policy.AdmittedPolicy)
    (selected : observation.DelayObservation) :
    (Functor.const C).obj (Witness initial policy) ⟶ (Functor.const C).obj (ULift Bool) where
  app _ := ↾fun witness => ULift.up (label selected witness.1)

theorem snapshot_source {C : Type} [Category.{0} C] (world : C)
    (initial : Owner) (policy : Policy.AdmittedPolicy) (selected : observation.DelayObservation)
    (witness : Witness initial policy) :
    observation.DelayObservation.read selected witness.1.1.2 witness.1.2.2.1 witness.1.2.2.2 =
      ok ((snapshotReadout initial policy selected).app world witness).down :=
  Observation.read_source _ _ _ _

end Navier.Verification.CheckedObservation

/-- info: 'Navier.Verification.CheckedObservation.reading_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedObservation.reading_agrees

/-- info: 'Navier.Verification.CheckedObservation.exact_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedObservation.exact_inventory

/-- info: 'Navier.Verification.CheckedObservation.checker_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedObservation.checker_credit

/-- info: 'Navier.Verification.CheckedObservation.delay_allowances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedObservation.delay_allowances

/-- info: 'Navier.Verification.CheckedObservation.forget_decorate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedObservation.forget_decorate

/-- info: 'Navier.Verification.CheckedObservation.continuation_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedObservation.continuation_erases

/-- info: 'Navier.Verification.CheckedObservation.run_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedObservation.run_erases

/-- info: 'Navier.Verification.CheckedObservation.snapshotReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedObservation.snapshotReadout

/-- info: 'Navier.Verification.CheckedObservation.snapshot_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedObservation.snapshot_source
