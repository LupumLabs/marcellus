import Navier.StaggeredCapture.BinaryGhost
import Navier.StaggeredCapture.RoundedFold

/-! Two nested sums for a held wall. Row boundaries matter to the rounded word. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture
open Navier.ExactRoundCapture (Op)
open Navier.ExactSumCapture (realValue)
open Navier.ExactSumCapture.Worker (negated negated_spec)
open Navier.SourceProofs.Word (exponent)

set_option autoImplicit false
noncomputable section

namespace HeldRow

def neg : core.ops.arith.Neg U64 U64 := ⟨fun x => ok (negated x)⟩

def start := Rounded.input (negated 0#u64)

theorem start_target : start.target = 0 := by
  change realValue (negated 0#u64) = 0
  rw [(negated_spec _).2, show realValue 0#u64 = 0 from Rounded.zero_target, neg_zero]

variable (wall : U64) (xs : Slice U64)

def gap (i : ℕ) := (Rounded.input wall).sub (.input xs.val[i]!)

def row := Rounded.fold start (gap wall xs) xs.val.length

def call (prior : U64) :=
  stencil.held_row BinaryGradient.cp BinaryDivergence.byte neg (DivergenceRow.plus Op.add.word)
    BinaryGradient.sub prior wall xs

theorem captured (prior : Rounded) :
    call wall xs prior.bits = ok (prior.add (row wall xs)).bits := by
  let f := fun i => (gap wall xs i).bits
  let body := stencil.held_row_loop.body (DivergenceRow.plus Op.add.word) BinaryGradient.sub wall xs
  have steps := DivergenceRow.accumulate Op.add.word start.bits xs.len f body
  have result : stencil.held_row_loop (DivergenceRow.plus Op.add.word) BinaryGradient.sub
      ⟨0#usize, xs.len⟩ wall xs start.bits ⦃ v =>
        v = DivergenceRow.partialSum Op.add.word start.bits f xs.val.length ⦄ := by
    unfold stencil.held_row_loop
    apply steps
    · intro it next sum step inside
      simp! only [body, stencil.held_row_loop.body, step, bind_tc_ok, RowUpdate.read xs _ inside,
        BinaryGradient.sub, GradientRow.minus, DivergenceRow.plus]
      rfl
    · intro it next sum stop
      simp! only [body, stencil.held_row_loop.body, stop, bind_tc_ok]
  obtain ⟨v, run, rfl⟩ := spec_imp_exists result
  rw [Rounded.fold_bits start (gap wall xs) (fun _ _ => rfl)] at run
  simp only [call, stencil.held_row, BinaryDivergence.init, neg, bind_tc_ok,
    show negated 0#u64 = start.bits from rfl, run]
  rfl

theorem row_target :
    (row wall xs).target = (xs.val.map fun x => realValue wall - realValue x).sum := by
  have expand : (List.range xs.val.length).map (fun i => xs.val[i]!) = xs.val := by
    apply List.ext_getElem
    · simp
    · intro i _ inside
      rw [List.getElem_map, List.getElem_range, getElem!_pos xs.val i inside]
  rw [row, Rounded.fold_target, start_target, zero_add, ← List.toFinset_range,
    List.sum_toFinset _ List.nodup_range]
  conv => rhs; rw [← expand, List.map_map]
  rfl

def scan (prior : U64) : List (Slice U64) → Result U64
  | [] => ok prior
  | line :: rest => do
    let next ← call wall line prior
    scan next rest

def gaps (prior : Rounded) (rows : List (Slice U64)) :=
  rows.foldl (fun x line => x.add (row wall line)) prior

variable (prior : Rounded) (rows : List (Slice U64))

theorem scan_bits : scan wall prior.bits rows = ok (gaps wall prior rows).bits := by
  induction rows generalizing prior with
  | nil => rfl
  | cons line rest ih =>
    rw [scan, captured, bind_tc_ok, ih]
    rfl

/-- Only the real target can be flattened into one sum. -/
theorem scan_target :
    (gaps wall prior rows).target =
      prior.target + ((rows.flatMap fun line => line.val).map fun x => realValue wall - realValue x).sum := by
  induction rows generalizing prior with
  | nil => simp [gaps]
  | cons line rest ih =>
    rw [gaps, List.foldl_cons, ← gaps, ih, List.flatMap_cons, List.map_append,
      List.sum_append, ← add_assoc, ← row_target]
    rfl

end HeldRow

/-- info: 'Navier.StaggeredCapture.HeldRow.captured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HeldRow.captured

/-- info: 'Navier.StaggeredCapture.HeldRow.scan_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HeldRow.scan_bits

/-- info: 'Navier.StaggeredCapture.HeldRow.scan_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HeldRow.scan_target

end
end Navier.StaggeredCapture
