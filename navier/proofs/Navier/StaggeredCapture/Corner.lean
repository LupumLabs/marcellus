import Navier.StaggeredCapture.Links
import Navier.ExactSumCapture.Partition

/-! A sourced scalar row has two distinct end fluxes and one shared
slot per axis. Each slot holds a finite, already evaluated stencil rate.
An absent or inactive wall supplies zero. -/

namespace Navier.StaggeredCapture.Corner

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture Navier.ExactSumCapture
open Navier.SourceProofs.Word (exponent)
set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

structure Axis where
  index : Usize
  last : Usize
  lower : U64
  upper : U64
  inBounds : index.val ≤ last.val
  distinct : 0 < last.val
  loFinite : exponent lower < 2047
  hiFinite : exponent upper < 2047

namespace Axis

variable (a : Axis)

/-- Sum the rates of all walls incident at this coordinate. -/
def incident : ℝ :=
  (if a.index.val = 0 then realValue a.lower else 0) +
  (if a.index.val = a.last.val then realValue a.upper else 0)

def selected : U64 :=
  if a.index = 0#usize then a.lower else if a.index = a.last then a.upper else 0#u64

theorem finite : exponent a.selected < 2047 := by
  unfold selected
  split
  · exact a.loFinite
  split
  · exact a.hiFinite
  · decide

private theorem val_zero : realValue 0#u64 = 0 := by
  rw [← units_real, show units 0#u64 = 0 by decide, Int.cast_zero, zero_div]

theorem value : realValue a.selected = a.incident := by
  have zero : a.index = 0#usize ↔ a.index.val = 0 := by scalar_tac
  have last : a.index = a.last ↔ a.index.val = a.last.val := by scalar_tac
  simp only [selected, incident, zero, last]
  by_cases h : a.index.val = 0
  · simp [h, Nat.ne_of_lt a.distinct]
  · simp only [if_neg h, zero_add]
    split
    · rfl
    · exact val_zero

/-- The captured code constructs only the zero byte. -/
def zeroByte : core.convert.From U64 U8 :=
  ⟨fun byte => if byte = 0#u8 then ok 0#u64 else fail .panic⟩

theorem row_end :
    stencil.end_flux zeroByte a.index a.last a.lower a.upper = ok a.selected := by
  unfold stencil.end_flux selected
  split_ifs <;> rfl

/-- Process lower then upper wall, as in the loop over `scalar.sides`.
A nonempty slice on a fixed axis charges the whole row. -/
def shared (width : Usize) : Result U64 := do
  let lo ← stencil.at_wall (some a.index) width 0#usize
  let hi ← stencil.at_wall (some a.index) width a.last
  let first := if lo.start.val < lo.end.val then a.lower else 0#u64
  if hi.start.val < hi.end.val then ok a.upper else ok first

theorem fixed (width : Usize) (nonempty : 0 < width.val) :
    a.shared width = ok a.selected := by
  unfold shared selected
  simp only [stencil.at_wall]
  have different : a.last ≠ 0#usize := by have := a.distinct; scalar_tac
  by_cases lo : a.index = 0#usize
  · simp [lo, Ne.symm different, nonempty]
  · by_cases hi : a.index = a.last
    · simp [hi, different, nonempty]
    · simp [hi, lo]

end Axis

/-- The last-axis shared slot is always zero. Its two rates are stored
in the separate pair read by `end_flux`. -/
def common (width : Usize) : List Axis → Result (List U64)
  | [] => ok [0#u64]
  | a :: rest => do
    let term ← a.shared width
    let tail ← common width rest
    ok (term :: tail)

theorem common_spec (width : Usize) (positive : 0 < width.val) (axes : List Axis) :
    common width axes = ok (axes.map Axis.selected ++ [0#u64]) := by
  induction axes with
  | nil => rfl
  | cons a xs ih =>
    simp only [common, Axis.fixed a width positive, ih, bind_tc_ok, List.map_cons, List.cons_append]

def operands (cell source : U64) (last : Axis) (width : Usize) (axes : List Axis) :
    Result (List U64) := do
  let side ← stencil.end_flux Axis.zeroByte last.index last.last last.lower last.upper
  let shared ← common width axes
  ok ([cell, source, side] ++ shared)

/-- Both signs of each rounded wall rate are allowed. The two adds
of `inject` share one exact accumulator, even when all walls meet. -/
theorem exact_corner (cell source : U64) (hc : exponent cell < 2047)
    (hs : exponent source < 2047) (last : Axis) (width : Usize)
    (size : width.val = last.last.val + 1) (axes : List Axis) (dim : axes.length ≤ 2) :
    ∃ terms window a, operands cell source last width axes = ok terms ∧
      (serial terms).run = ok (window, a) ∧ Valid a window ∧
      (stored a window : ℝ) / 2^4352 =
        realValue cell + realValue source + last.incident + (axes.map Axis.incident).sum := by
  let terms := [cell, source, last.selected] ++ (axes.map Axis.selected ++ [0#u64])
  have build : operands cell source last width axes = ok terms := by
    simp only [operands, last.row_end, common_spec width (by omega), bind_tc_ok, terms]
  have finite : FiniteInputs terms := by
    intro x hx
    simp only [terms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl) | hx | rfl
    · exact hc
    · exact hs
    · exact last.finite
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      exact a.finite
    · decide
  have count : terms.length < 2^192 := by
    simp only [terms, List.length_append, List.length_cons, List.length_nil, List.length_map]
    omega
  obtain ⟨window, a, run, valid, exactSum⟩ :=
    serial_exact _ finite (finite_capacity _ finite count)
  refine ⟨terms, window, a, build, run, valid, ?_⟩
  rw [exactSum]
  have eq : realValue ∘ Axis.selected = Axis.incident := funext Axis.value
  simp only [terms, List.map_append, List.sum_append, List.map_map, eq,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, last.value, Axis.val_zero]
  ring

/-- info: 'Navier.StaggeredCapture.Corner.Axis.row_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Axis.row_end

/-- info: 'Navier.StaggeredCapture.Corner.Axis.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Axis.fixed

/-- info: 'Navier.StaggeredCapture.Corner.exact_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_corner

end
end Navier.StaggeredCapture.Corner
