import Navier.FreeSurfaceResponseResidualSource.ChargeTraversal
import Navier.FreeSurfaceResponseResidualSource.PhysicalAssembly

/-! Exact dependent indexing of the ordered visit history. Every lookup retains
its native visit tag, and finite sums retain all six visits and three channels. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseResidualSource
open scoped BigOperators

namespace Navier.FreeSurfaceResponseResidualSource.PhysicalChargeLedgerLookup

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
open TraversalContext ChargeWitness ChargeLedger

def lookup {receipt : Receipt} {setup : SetupWitness receipt} {count : Nat}
    (visits : Visits setup count) : (index : Fin count) → VisitWitness setup index.val :=
  match visits with
  | .nil => fun index => Fin.elim0 index
  | .snoc previous entry => fun index =>
    if inside : index.val < _ then lookup previous ⟨index.val, inside⟩
    else by
      have same : index.val = previous.entries.length := by
        rw [previous.entries_length]
        have := index.isLt
        omega
      rw [previous.entries_length] at same
      exact same.symm ▸ entry

theorem lookup_snoc_castSucc {receipt : Receipt} {setup : SetupWitness receipt} {count : Nat}
    (previous : Visits setup count) (entry : VisitWitness setup count) (index : Fin count) :
    lookup (.snoc previous entry) index.castSucc = lookup previous index := by
  simp [lookup, index.isLt]

theorem lookup_snoc_last {receipt : Receipt} {setup : SetupWitness receipt} {count : Nat}
    (previous : Visits setup count) (entry : VisitWitness setup count) :
    lookup (.snoc previous entry) (Fin.last count) = entry := by
  simp [lookup]

theorem total_eq_sum {receipt : Receipt} {setup : SetupWitness receipt} {count : Nat}
    (visits : Visits setup count) (channel : Fin 3) :
    visits.total channel = ∑ index : Fin count, contribution (lookup visits index) channel := by
  induction visits with
  | nil => simp [Visits.total]
  | snoc previous entry induction =>
    rw [Visits.total, Fin.sum_univ_castSucc]
    apply congrArg₂ (· + ·)
    · rw [induction]
      apply Finset.sum_congr rfl
      intro index _
      exact congrArg (fun witness => contribution witness channel) (lookup_snoc_castSucc previous entry index).symm
    · exact congrArg (fun witness => contribution witness channel) (lookup_snoc_last previous entry).symm

theorem ledgerTotal_eq_sum {receipt : Receipt} {setup : SetupWitness receipt} {count : Nat}
    (visits : Visits setup count) :
    ChargeTraversal.ledgerTotal visits = ∑ index : Fin count, ∑ channel : Fin 3, contribution (lookup visits index) channel := by
  simp only [ChargeTraversal.ledgerTotal, total_eq_sum, Fin.sum_univ_three, Finset.sum_add_distrib]

def visitEquiv : Fin 6 ≃ Fin 3 × Fin 2 where
  toFun index := (ReconstructionPrefix.mode index, ReconstructionPrefix.phase index)
  invFun pair := PhysicalAssemblyFields.visit pair.1 pair.2
  left_inv := PhysicalAssemblyFields.visit_self
  right_inv := by intro pair; simp [PhysicalAssemblyFields.mode_visit, PhysicalAssemblyFields.phase_visit]

theorem sum_visits {R : Type*} [AddCommMonoid R] (term : Fin 6 → R) :
    (∑ index : Fin 6, term index) = ∑ mode : Fin 3, ∑ phase : Fin 2, term (PhysicalAssemblyFields.visit mode phase) := by
  rw [← visitEquiv.symm.sum_comp term]
  exact Fintype.sum_prod_type _

theorem ledgerTotal_eq_catalogue {receipt : Receipt} {setup : SetupWitness receipt}
    (visits : Visits setup 6) :
    ChargeTraversal.ledgerTotal visits = ∑ mode : Fin 3, ∑ phase : Fin 2, ∑ channel : Fin 3,
      contribution (lookup visits (PhysicalAssemblyFields.visit mode phase)) channel := by
  rw [ledgerTotal_eq_sum, sum_visits]

end
end Navier.FreeSurfaceResponseResidualSource.PhysicalChargeLedgerLookup
