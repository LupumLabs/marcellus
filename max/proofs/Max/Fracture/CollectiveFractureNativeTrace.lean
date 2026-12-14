import Max.Generated.CollectiveFractureSource
import Max.Fracture.CollectiveFractureReplayLogic

/-! Meaning of the table lookups and shape checks in the native checker. -/

namespace Max.CollectiveFracture.NativeTrace

open Aeneas.Std Result
open MaxCollectiveFractureSource
open MaxCollectiveFractureSource.collective_fracture
open ReplayLogic

set_option autoImplicit false

def vertexAt (vertices : Slice Vertex) (i : Nat) : Vertex :=
  vertices.val[i]?.getD ⟨none, none⟩

def nodeAt (trace : Trace) (i : Nat) : NodeTrace :=
  trace.nodes.val[i]?.getD ⟨⟨0#usize, 0#usize⟩, Rational.ZERO, .Root Rational.ZERO⟩

theorem vertex_sound {vertices : Slice Vertex} {i : Usize} {out : Vertex}
    (run : vertices.index_usize i = ok out) : vertexAt vertices i.val = out := by
  simp [vertexAt, read_value run]

theorem node_sound {trace : Trace} {i : Usize} {out : NodeTrace}
    (run : trace.nodes.index_usize i = ok out) : nodeAt trace i.val = out := by
  simp [nodeAt, read_value run]

def candidateAt (trace : Trace) (stage : Stage) (i : Nat) : Polynomial :=
  trace.polynomials.val[stage.candidates.start.val + i]?.getD Polynomial.ZERO

def keptAt (trace : Trace) (stage : Stage) (i : Nat) : Nat :=
  (trace.kept.val[stage.kept.start.val + i]?.getD 0#usize).val

def cellAt (trace : Trace) (stage : Stage) (i : Nat) : Cell :=
  trace.cells.val[stage.cells.start.val + i]?.getD ⟨none, 0#usize⟩

def coverCellAt (trace : Trace) (env : collective_fracture.Envelope) (i : Nat) : Cell :=
  match env with
  | .Zero => ⟨none, 0#usize⟩
  | .Stage stage => cellAt trace stage i
  | .Ordered join => trace.cells.val[join.cells.start.val + i]?.getD ⟨none, 0#usize⟩

def coverCellCount : collective_fracture.Envelope → Nat
  | .Zero => 1
  | .Stage stage => stage.cells.len.val
  | .Ordered join => join.cells.len.val

def branchAt (trace : Trace) (env : collective_fracture.Envelope) (i : Nat) : Polynomial :=
  match env with
  | .Zero => Polynomial.ZERO
  | .Stage stage => candidateAt trace stage (keptAt trace stage i)
  | .Ordered join => trace.polynomials.val[join.branches.start.val + i]?.getD Polynomial.ZERO

def countWord : collective_fracture.Envelope → Usize
  | .Zero => 1#usize
  | .Stage stage => stage.kept.len
  | .Ordered join => join.branches.len

def branchCount (env : collective_fracture.Envelope) : Nat := (countWord env).val

@[simp] theorem count_run (env : collective_fracture.Envelope) :
    branch_count env = ok (countWord env) := by cases env <;> rfl

@[simp] theorem count_zero : branchCount .Zero = 1 := rfl

@[simp] theorem count_stage (stage : Stage) : branchCount (.Stage stage) = stage.kept.len.val := rfl

@[simp] theorem count_ordered (join : OrderedJoin) :
    branchCount (.Ordered join) = join.branches.len.val := rfl

theorem cover_cell_sound {trace : Trace} {env : collective_fracture.Envelope}
    {i : Usize} {out : Cell} (run : ordered.cover_cell trace env i = ok out) :
    coverCellAt trace env i.val = out := by
  cases env with
  | Zero => simpa [ordered.cover_cell, coverCellAt] using run
  | Stage stage =>
    unfold ordered.cover_cell at run
    obtain ⟨position, added, run⟩ := bind_accept run
    have atIndex := read_value run
    rw [add_value added] at atIndex
    simp [coverCellAt, cellAt, atIndex]
  | Ordered join =>
    unfold ordered.cover_cell at run
    obtain ⟨position, added, run⟩ := bind_accept run
    have atIndex := read_value run
    rw [add_value added] at atIndex
    simp [coverCellAt, atIndex]

theorem candidate_sound {trace : Trace} {stage : Stage} {i : Usize} {out : Polynomial}
    (run : candidate trace stage i = ok out) : candidateAt trace stage i.val = out := by
  unfold candidate at run
  obtain ⟨position, added, read⟩ := bind_accept run
  have atIndex := read_value read
  rw [add_value added] at atIndex
  simp [candidateAt, atIndex]

theorem branch_sound {trace : Trace} {env : collective_fracture.Envelope}
    {i : Usize} {out : Polynomial} (run : branch trace env i = ok out) :
    branchAt trace env i.val = out := by
  cases env with
  | Zero => simpa [branch, branchAt] using run
  | Stage stage =>
    unfold branch at run
    obtain ⟨position, added, run⟩ := bind_accept run
    obtain ⟨offset, read, run⟩ := bind_accept run
    have atIndex := read_value read
    rw [add_value added] at atIndex
    simpa [branchAt, keptAt, atIndex] using candidate_sound run
  | Ordered join =>
    unfold branch at run
    obtain ⟨position, added, read⟩ := bind_accept run
    have atIndex := read_value read
    rw [add_value added] at atIndex
    simp [branchAt, atIndex]

structure PolyValid (p : Polynomial) : Prop where
  denominator : 0 < p.denominator.val
  quadratic : 0 ≤ p.quadratic.val
  flat : p.quadratic.val = 0 → p.linear.val = 0

theorem zero_valid : PolyValid Polynomial.ZERO :=
  ⟨by simp [Polynomial.ZERO], by simp [Polynomial.ZERO], by simp [Polynomial.ZERO]⟩

theorem poly_valid_sound {p : Polynomial} (run : p.valid = ok true) : PolyValid p := by
  have denZero : (0#u64 : U64).val = 0 := rfl
  have coefficientZero : (0#i64 : I64).val = 0 := rfl
  unfold Polynomial.valid at run
  simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, IScalar.eq_equiv, IScalar.lt_equiv,
    denZero, coefficientZero] at run
  split at run
  next den =>
    split at run
    next pos => exact ⟨by omega, by omega, by omega⟩
    next notPos =>
      split at run
      next eq =>
        have linear : p.linear.val = 0 := by simpa using run
        exact ⟨by omega, by omega, fun _ => linear⟩
      next => cases run
  next => cases run

theorem require_sound {test : Option Bool} {fault : Fault}
    (run : require test fault = ok (.Ok ())) : test = some true := by
  cases test with
  | none => simp [require] at run
  | some b => cases b <;> simp_all [require]

structure StageShape (trace : Trace) (stage : Stage) : Prop where
  candidates_nonempty : 0 < stage.candidates.len.val
  kept_nonempty : 0 < stage.kept.len.val
  cells_nonempty : 0 < stage.cells.len.val
  candidates_fit : stage.candidates.start.val + stage.candidates.len.val ≤ trace.polynomials.length
  kept_fit : stage.kept.start.val + stage.kept.len.val ≤ trace.kept.length
  cells_fit : stage.cells.start.val + stage.cells.len.val ≤ trace.cells.length

theorem fits_sound {span : Span} {length : Usize} (run : span.fits length = ok true) :
    span.start.val + span.len.val ≤ length.val := by
  unfold Span.fits at run
  split at run
  next =>
    obtain ⟨remaining, subtracted, run⟩ := bind_accept run
    have le : span.len.val ≤ remaining.val := by simpa [UScalar.le_equiv] using run
    have eq := (sub_values subtracted).2
    omega
  next => cases run

theorem admit_stage_sound {trace : Trace} {stage : Stage} {initial remaining : Usize}
    (run : admit_stage trace stage initial = ok (.Ok remaining)) : StageShape trace stage := by
  unfold admit_stage at run
  split at run
  next => cases run
  next candidates =>
    split at run
    next => cases run
    next kept =>
      split at run
      next => cases run
      next cells =>
        obtain ⟨candidateFits, cRun, run⟩ := bind_accept run
        cases candidateFits
        · simp at run
        obtain ⟨keptFits, kRun, run⟩ := bind_accept run
        cases keptFits
        · simp at run
        obtain ⟨cellsFit, sRun, run⟩ := bind_accept run
        cases cellsFit
        · simp at run
        have lengthZero : (0#usize : Usize).val = 0 := rfl
        simp only [UScalar.eq_equiv, lengthZero] at candidates kept cells
        exact ⟨by omega, by omega, by omega, fits_sound cRun, fits_sound kRun, fits_sound sRun⟩

end Max.CollectiveFracture.NativeTrace
