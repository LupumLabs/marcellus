import Navier.CompleteWorkWitness.EndpointModel
import Navier.CompleteWorkWitness.FixtureArithmetic

/-! Small exact bridges from source-backed views to bounded closed fixtures. -/
namespace Navier.CompleteWorkWitness.Regressions
open Aeneas Aeneas.Std Result NavierCompleteWorkSource Navier.CompleteWork
open Navier.CompleteWork.Representation Navier.Semantics
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
noncomputable section

def zeroSector : free_surface.complete_work.paired_witness.ModeTestQ48 := ⟨⟨0#i64,0#i64⟩,⟨0#i64,0#i64⟩⟩
def zeroTest : SourceInput.SourceTest := ⟨Array.repeat 6#usize zeroSector⟩
def shearTest : SourceInput.SourceTest :=
  ⟨Array.make 6#usize [⟨⟨0#i64,140737488355328#i64⟩,⟨0#i64,0#i64⟩⟩,
    zeroSector,zeroSector,zeroSector,zeroSector,zeroSector]⟩
def poloidalTest : SourceInput.SourceTest :=
  ⟨Array.make 6#usize [zeroSector,zeroSector,zeroSector,zeroSector,zeroSector,
    ⟨⟨0#i64,0#i64⟩,⟨281474976710656#i64,0#i64⟩⟩]⟩

def shearInput : free_surface.complete_work.TriadCellInput :=
  ⟨⟨0#u64,1#u64⟩,⟨1#u64,8#u64⟩,
    Array.make 3#usize [⟨false,1#u64,1#u64⟩,⟨false,0#u64,1#u64⟩,⟨false,0#u64,1#u64⟩],⟨1#u64,1#u64⟩⟩

def nonlinearInput : free_surface.complete_work.TriadCellInput :=
  ⟨⟨0#u64,1#u64⟩,⟨1#u64,10#u64⟩,
    Array.make 3#usize [⟨false,1#u64,10#u64⟩,⟨false,1#u64,10#u64⟩,⟨false,0#u64,1#u64⟩],⟨96#u64,10000#u64⟩⟩

theorem shear_coefficients : CellBudget.coefficients shearInput=FixtureArithmetic.shear := by
  funext i
  fin_cases i <;> rfl

theorem shear_common : CellBudget.common shearInput=1 := by rfl

theorem interacting_coefficients : CellBudget.coefficients nonlinearInput=FixtureArithmetic.interacting := by
  funext i
  fin_cases i <;> rfl

theorem interacting_common : CellBudget.common nonlinearInput=100 := by rfl

end
end Navier.CompleteWorkWitness.Regressions
