import Navier.CompleteWorkSource.Funs

/-! Actual emitted getter observations, separately rooted in the corrected
Charon ordered declaration inventory. These are field equations, not new
assumptions about a caller-created WorkCell or witness. -/
namespace Navier.CompleteWorkWitness.Accessors
open Aeneas Aeneas.Std Result NavierCompleteWorkSource
set_option autoImplicit false

theorem cell_input (self : free_surface.complete_work.WorkCell) :
    free_surface.complete_work.WorkCell.impl.input self=ok self.input := rfl

theorem cell_end_time (self : free_surface.complete_work.WorkCell) :
    free_surface.complete_work.WorkCell.impl.end_time self=ok self.end_time := rfl

theorem cell_rate (self : free_surface.complete_work.WorkCell) :
    free_surface.complete_work.WorkCell.impl.rate self=ok self.rate := rfl

theorem cell_endpoint (self : free_surface.complete_work.WorkCell) :
    free_surface.complete_work.WorkCell.impl.endpoint self=ok self.endpoint := rfl

theorem cell_budget (self : free_surface.complete_work.WorkCell) :
    free_surface.complete_work.WorkCell.impl.budget self=ok self.budget := rfl

theorem cell_accuracy (self : free_surface.complete_work.WorkCell) :
    free_surface.complete_work.WorkCell.impl.accuracy self=ok self.accuracy := rfl

theorem witness_base (self : free_surface.complete_work.paired_witness.PairedWitness) :
    free_surface.complete_work.paired_witness.PairedWitness.impl.base self=ok self.base := rfl

theorem witness_test (self : free_surface.complete_work.paired_witness.PairedWitness) :
    free_surface.complete_work.paired_witness.PairedWitness.impl.test self=ok self.test := rfl

theorem witness_lower (self : free_surface.complete_work.paired_witness.PairedWitness) :
    free_surface.complete_work.paired_witness.PairedWitness.impl.lower self=ok self.lower := rfl

theorem witness_upper (self : free_surface.complete_work.paired_witness.PairedWitness) :
    free_surface.complete_work.paired_witness.PairedWitness.impl.upper self=ok self.upper := rfl

end Navier.CompleteWorkWitness.Accessors
