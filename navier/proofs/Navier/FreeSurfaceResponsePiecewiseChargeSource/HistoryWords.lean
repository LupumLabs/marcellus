import Navier.FreeSurfaceResponsePiecewiseChargeSource.OriginalWords
import Navier.FreeSurface.PiecewiseCharge.History

/-! Finite original-word histories. Exact frame joins concern state values;
endpoint loads may jump. The analytic extension after the horizon is constant
in state and has duration one, so no later packet or PDE premise is needed. -/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryWords

open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurface.PiecewiseCharge
open free_surface.response.piecewise_flow

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- Only the accepted finite prefix has original packets and duals. All
parameter and predecessor contacts are exact equalities of original words. -/
structure Sequence (N : ℕ) where
  nonempty : 0<N
  packet : Fin N → OriginalWords.CellWords
  dual : Fin N → OriginalWords.DualWords
  common_parameters : ∀ n,(packet n).«parameters»=(packet ⟨0,nonempty⟩).«parameters»
  predecessor : ∀ n (next : n+1<N),
    entry (packet ⟨n,by omega⟩).stages (1 : Fin 2)=(packet ⟨n+1,next⟩).source

variable {N : ℕ}

def Sequence.first (words : Sequence N) : Fin N := ⟨0,words.nonempty⟩

def Sequence.last (words : Sequence N) : Fin N := ⟨N-1,by have := words.nonempty; omega⟩

def Sequence.source (words : Sequence N) : StateValues :=
  OriginalWords.stateValues (words.packet words.first) 0

def Sequence.lastState (words : Sequence N) : StateValues :=
  OriginalWords.stateValues (words.packet words.last) 2

/-- The initial clock is decoded once. Later semantic starts are formed by
adding the original duration values, rather than subtracting rounded clocks. -/
def Sequence.initial (words : Sequence N) : ℚ :=
  OriginalWords.wordRational (words.packet words.first).start

/-- A finite sum has no duration-word demand outside the accepted prefix. -/
def Sequence.originalDuration (words : Sequence N) (n : ℕ) : ℚ :=
  if before : n<N then OriginalWords.wordRational (words.packet ⟨n,before⟩).duration else 0

def Sequence.semanticTime (words : Sequence N) (n : ℕ) : ℚ :=
  words.initial+∑ i ∈ Finset.range n,words.originalDuration i

def Sequence.data (words : Sequence N) : History.Data where
  parameters := fun i => OriginalWords.wordRational (entry (words.packet words.first).«parameters» i)
  duration := fun n =>
    if before : n<N then OriginalWords.wordRational (words.packet ⟨n,before⟩).duration else 1
  states := fun n =>
    if before : n<N then OriginalWords.stateValues (words.packet ⟨n,before⟩) else fun _ => words.lastState
  dual := fun n =>
    if before : n<N then OriginalWords.dualValues (words.dual ⟨n,before⟩)
    else fun _ => ⟨fun _ _ => 0,fun _ _ => 0⟩
  endpointLoad := fun n =>
    if before : n<N then (OriginalWords.cellData (words.packet ⟨n,before⟩) (words.dual ⟨n,before⟩)).endpointLoad
    else 0

theorem cell_before (words : Sequence N) (n : Fin N) :
    words.data.cell n.val=OriginalWords.cellData (words.packet n) (words.dual n) := by
  simp only [Sequence.data,History.Data.cell,dif_pos n.isLt,OriginalWords.cellData]
  rw [words.common_parameters n]
  rfl

theorem duration_before (words : Sequence N) (n : ℕ) (before : n<N) :
    words.data.duration n=OriginalWords.wordRational (words.packet ⟨n,before⟩).duration := by
  simp only [Sequence.data,dif_pos before]

theorem states_before (words : Sequence N) (n : ℕ) (before : n<N) :
    words.data.states n=OriginalWords.stateValues (words.packet ⟨n,before⟩) := by
  simp only [Sequence.data,dif_pos before]

theorem padding (words : Sequence N) (n : ℕ) (after : N≤n) :
    words.data.duration n=1 ∧ words.data.states n=(fun _ => words.lastState) ∧
      words.data.dual n=(fun _ => ⟨fun _ _ => 0,fun _ _ => 0⟩) ∧ words.data.endpointLoad n=0 := by
  simp only [Sequence.data,dif_neg (by omega : ¬n<N),and_self]

theorem valid_of_cells (words : Sequence N)
    (cells : ∀ n,(OriginalWords.cellData (words.packet n) (words.dual n)).Valid) :
    words.data.Valid := by
  refine ⟨(cells words.first).1,?_⟩
  intro n
  by_cases before : n<N
  · rw [duration_before words n before]
    exact (cells ⟨n,before⟩).2
  · simp only [Sequence.data,dif_neg before]
    norm_num

private def frameValues (frame : Array words.PiecewiseModeWords 3#usize) : StateValues where
  poloidal := fun mode phase coordinate =>
    OriginalWords.wordRational (entry (entry (entry frame mode).poloidal coordinate) phase)
  transverse := fun mode phase coordinate =>
    OriginalWords.wordRational (entry (entry (entry frame mode).transverse coordinate) phase)
  height := fun mode phase => OriginalWords.wordRational (entry (entry frame mode).height phase)

theorem state_join (left right : OriginalWords.CellWords)
    (joined : entry left.stages (1 : Fin 2)=right.source) :
    OriginalWords.stateValues left 2=OriginalWords.stateValues right 0 := by
  change frameValues (entry left.stages (1 : Fin 2))=frameValues right.source
  rw [joined]

/-- The last actual cell joins to its padded endpoint without requiring an
additional packet. Interior joins are the exact stored stage/source words. -/
theorem predecessor_join (words : Sequence N) (n : ℕ) (before : n<N) :
    words.data.states n 2=words.data.states (n+1) 0 := by
  rw [states_before words n before]
  by_cases next : n+1<N
  · rw [states_before words (n+1) next]
    exact state_join _ _ (words.predecessor n next)
  · have last : (⟨n,before⟩ : Fin N)=words.last := by
      apply Fin.ext
      dsimp only [Sequence.last]
      omega
    rw [(padding words (n+1) (by omega)).2.1,last]
    rfl

theorem source_join (words : Sequence N) : words.data.states 0 0=words.source := by
  rw [states_before words 0 words.nonempty]
  rfl

theorem semantic_start_original (words : Sequence N) (n : ℕ) (before : n≤N) :
    History.semanticStart words.data words.initial n=words.semanticTime n := by
  unfold History.semanticStart Sequence.semanticTime
  congr 1
  apply Finset.sum_congr rfl
  intro i member
  have inside : i<N := lt_of_lt_of_le (Finset.mem_range.mp member) before
  simp only [duration_before words i inside,Sequence.originalDuration,dif_pos inside]

theorem semantic_start_succ_original (words : Sequence N) (n : ℕ) (before : n<N) :
    History.semanticStart words.data words.initial (n+1)=
      History.semanticStart words.data words.initial n+
        OriginalWords.wordRational (words.packet ⟨n,before⟩).duration := by
  rw [History.semanticStart_succ,duration_before words n before]

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryWords

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryWords.cell_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryWords.cell_before

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryWords.valid_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryWords.valid_of_cells

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryWords.predecessor_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryWords.predecessor_join

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryWords.semantic_start_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryWords.semantic_start_original
