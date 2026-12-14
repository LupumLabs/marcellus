import Navier.Endpoint.JointGuard.BenchmarkReplay.Types
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Integer replay of the registered alternating finite-volume meshes. -/

namespace Navier.Endpoint.JointGuard.DirectionalBenchmark.Replay

private def add (x y : Affine) : Affine :=
  ⟨x.constant + y.constant, x.a + y.a, x.b + y.b⟩

private def scaleBy (m : ℤ) (x : Affine) : Affine :=
  ⟨m * x.constant, m * x.a, m * x.b⟩

private def zero : Affine := ⟨0, 0, 0⟩

/-- The integer face indices are in units of the reciprocal of `3 * N`. -/
structure RegisteredCell where
  left : ℕ
  right : ℕ
  sourceNumerator : ℤ
  gapNumerator : ℤ

private def face (N : ℕ) (shifted : Bool) (i : ℕ) : ℕ :=
  3 * i + if shifted && 0 < i && i < N then 1 else 0

private def chiPrimitive (unit x : ℤ) : ℤ :=
  2 * x ^ 3 - 3 * x ^ 2 * unit + x * unit ^ 2

/-- One time step is exactly `1/N` times the cell average of the prescribed source.
Its numerator uses scale `2 * E^2`. The signed gap weight is the integral of
`-chi/16` and has scale `16 * E^3`, where `E = 3 * N`. -/
private def cells (N : ℕ) (shifted : Bool) : List RegisteredCell :=
  (List.range N).map fun i =>
    let left := face N shifted i
    let right := face N shifted (i + 1)
    let unit : ℤ := (3 * N : ℕ)
    ⟨left, right, 3 * ((left : ℤ) + right - unit),
      chiPrimitive unit left - chiPrimitive unit right⟩

private def overlapNumerator (old target : RegisteredCell) : ℤ :=
  let width := target.right - target.left
  let overlap := min old.right target.right - max old.left target.left
  ((12 / width) * overlap : ℕ)

private def adjacent {A : Type} (oldShifted : Bool) (padding : A) (xs : List A) : List (A × A) :=
  xs.zip (if oldShifted then padding :: xs else xs.drop 1 ++ [padding])

/-- The only candidates with positive intersection are the old cell of the same index and
its next neighbor for uniform to shifted, or its previous neighbor for shifted to uniform.
Padding denotes an empty intersection. Target widths are 2, 3, or 4 registered units. -/
private def rows (old target : List RegisteredCell) (oldShifted : Bool) : List (ℤ × ℤ) :=
  List.zipWith (fun dst (src, neighbor) =>
    (overlapNumerator src dst, overlapNumerator neighbor dst))
    target (adjacent oldShifted ⟨0, 0, 0, 0⟩ old)

private theorem cells_length (N : ℕ) (shifted : Bool) : (cells N shifted).length = N := by
  simp [cells]

private theorem adjacent_length {A : Type} (shifted : Bool) (padding : A) (xs : List A) :
    (adjacent shifted padding xs).length = xs.length := by
  cases shifted with
  | false => cases xs <;> simp [adjacent]
  | true =>
    change (xs.zip (padding :: xs)).length = xs.length
    rw [List.length_zip, List.length_cons, Nat.min_eq_left (Nat.le_succ _)]

private theorem rows_length (old target : List RegisteredCell) (shifted : Bool) :
    (rows old target shifted).length = min target.length old.length := by
  simp [rows, adjacent_length]

structure RegisteredGrid (N : ℕ) where
  private mk ::
  unit : ℕ
  uniform : List RegisteredCell
  shifted : List RegisteredCell
  toShifted : List (ℤ × ℤ)
  toUniform : List (ℤ × ℤ)
  initialScale : ℕ
  gapBaseScale : ℕ
  gapBaseScale_pos : 0 < gapBaseScale
  uniformCount : uniform.length = N
  shiftedCount : shifted.length = N
  toShiftedCount : toShifted.length = N
  toUniformCount : toUniform.length = N

def register (N : ℕ) (positive : 0 < N) : RegisteredGrid N :=
  let unit := 3 * N
  let uniform := cells N false
  let shifted := cells N true
  let initialScale := 2 * unit ^ 2
  let weightScale := 16 * unit ^ 3
  { unit, uniform, shifted, initialScale
    toShifted := rows uniform shifted false
    toUniform := rows shifted uniform true
    gapBaseScale := weightScale * initialScale
    gapBaseScale_pos := by
      have unitPositive : 0 < unit := Nat.mul_pos (by decide) positive
      exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos unitPositive))
        (Nat.mul_pos (by decide) (Nat.pow_pos unitPositive))
    uniformCount := cells_length N false
    shiftedCount := cells_length N true
    toShiftedCount := by simp only [rows_length, uniform, shifted, cells_length, min_self]
    toUniformCount := by simp only [rows_length, uniform, shifted, cells_length, min_self] }

private theorem mesh_length {N : ℕ} (grid : RegisteredGrid N) (shifted : Bool) :
    (if shifted then grid.shifted else grid.uniform).length = N := by
  cases shifted
  · exact grid.uniformCount
  · exact grid.shiftedCount

private theorem stencil_length {N : ℕ} (grid : RegisteredGrid N) (shifted : Bool) :
    (if shifted then grid.toUniform else grid.toShifted).length = N := by
  cases shifted
  · exact grid.toShiftedCount
  · exact grid.toUniformCount

/-- A cell value is present for every index of the registered mesh. -/
abbrev CellValues (N : ℕ) := {values : List Affine // values.length = N}

/-- All three coefficient columns share the denominator
`initialScale * scaleMultiplier` of the current window. -/
structure ReplayState (N : ℕ) where
  shifted : Bool
  scaleMultiplier : ℕ
  scaleMultiplier_pos : 0 < scaleMultiplier
  values : List Affine
  valueCount : values.length = N
  deriving Repr, DecidableEq

def ReplayState.cellValues {N : ℕ} (state : ReplayState N) : CellValues N :=
  ⟨state.values, state.valueCount⟩

def initial {N : ℕ} (grid : RegisteredGrid N) : ReplayState N :=
  let unit : ℤ := grid.unit
  let base : ℤ := grid.initialScale
  { shifted := false
    scaleMultiplier := 1
    scaleMultiplier_pos := by decide
    values := grid.uniform.map fun c =>
      let left : ℤ := c.left
      let right : ℤ := c.right
      ⟨base, 2 * unit * (left + right - unit),
        4 * (left ^ 2 + left * right + right ^ 2) - 6 * unit * (left + right) + base⟩
    valueCount := by simp only [List.length_map, grid.uniformCount] }

private def observe (mesh : List RegisteredCell) (state : List Affine) (scale : ℕ) : Affine :=
  let dot := (mesh.zip state).foldl (fun acc (c, v) => add acc (scaleBy c.gapNumerator v)) zero
  add (scaleBy 100 dot) ⟨scale, 0, 0⟩

/-- Retain the observed gap before and after exact source evolution on the current mesh.
The common observation scale includes the denominator of the threshold offset `1/100`. -/
def advance {N : ℕ} (grid : RegisteredGrid N) (state : ReplayState N) : GapWindow × CellValues N :=
  let mesh := if state.shifted then grid.shifted else grid.uniform
  let finish := List.zipWith (fun c v =>
    { v with constant := v.constant + (state.scaleMultiplier : ℤ) * c.sourceNumerator })
    mesh state.values
  let scale := grid.gapBaseScale * state.scaleMultiplier
  (⟨observe mesh state.values scale, observe mesh finish scale, 100 * scale,
    Nat.mul_pos (by decide) (Nat.mul_pos grid.gapBaseScale_pos state.scaleMultiplier_pos)⟩,
    ⟨finish, by
      have count : mesh.length = N := mesh_length grid state.shifted
      simp only [finish, List.length_zipWith, count, state.valueCount, min_self]⟩)

/-- Apply the exact overlap weights with common denominator 12 to all three columns. -/
def transfer {N : ℕ} (grid : RegisteredGrid N) (state : ReplayState N)
    (finish : CellValues N) : ReplayState N :=
  let weights := if state.shifted then grid.toUniform else grid.toShifted
  { shifted := !state.shifted
    scaleMultiplier := state.scaleMultiplier * 12
    scaleMultiplier_pos := Nat.mul_pos state.scaleMultiplier_pos (by decide)
    values := List.zipWith (fun (w, wNeighbor) (v, vNeighbor) =>
      add (scaleBy w v) (scaleBy wNeighbor vNeighbor))
      weights (adjacent state.shifted zero finish.val)
    valueCount := by
      have count : weights.length = N := stencil_length grid state.shifted
      simp only [List.length_zipWith, count, adjacent_length, finish.property, min_self] }

def run {N : ℕ} (grid : RegisteredGrid N) : ℕ → ReplayState N → List GapWindow
  | 0, _ => []
  | remaining + 1, state =>
    let output := advance grid state
    output.1 :: if remaining = 0 then [] else run grid remaining (transfer grid state output.2)

/-- There are exactly `N` windows, two observations per window, and no terminal remap. -/
def windows (N : ℕ) (positive : 0 < N) : List GapWindow :=
  let grid := register N positive
  run grid N (initial grid)

theorem run_length {N : ℕ} (grid : RegisteredGrid N) (remaining : ℕ) (state : ReplayState N) :
    (run grid remaining state).length = remaining := by
  induction remaining generalizing state with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [run]
      simp only [Nat.succ_ne_zero, if_false, List.length_cons, ih]

theorem windows_length (N : ℕ) (positive : 0 < N) : (windows N positive).length = N :=
  run_length (register N positive) N (initial (register N positive))

theorem initial_values_length (N : ℕ) (positive : 0 < N) :
    (initial (register N positive)).values.length = N :=
  (initial (register N positive)).valueCount

theorem advance_values_length (N : ℕ) (positive : 0 < N) (state : ReplayState N) :
    (advance (register N positive) state).2.val.length = N :=
  (advance (register N positive) state).2.property

theorem transfer_values_length (N : ℕ) (positive : 0 < N) (state : ReplayState N)
    (finish : CellValues N) : (transfer (register N positive) state finish).values.length = N :=
  (transfer (register N positive) state finish).valueCount

/-- An empty list cannot be supplied as the state of the registered 80-cell replay. -/
theorem rejects_empty_state_80 : ¬ ∃ state : ReplayState 80, state.values = [] := by
  rintro ⟨state, empty⟩
  simpa [empty] using state.valueCount

/-- A list with the wrong number of cells cannot be transferred in the 80-cell replay. -/
theorem rejects_wrong_finish_80 (values : List Affine) (wrongCount : values.length ≠ 80) :
    ¬ ∃ finish : CellValues 80, finish.val = values := by
  rintro ⟨finish, rfl⟩
  exact wrongCount finish.property

private theorem face_bounds (N : ℕ) (shifted : Bool) (i : ℕ) :
    3 * i ≤ face N shifted i ∧ face N shifted i ≤ 3 * i + 1 := by
  unfold face
  split <;> omega

/-- The integer division in a remap row represents the exact reciprocal of its target width. -/
theorem width_dvd_twelve (N : ℕ) (positive : 0 < N) (shifted : Bool) {c : RegisteredCell}
    (member : c ∈ if shifted then (register N positive).shifted else (register N positive).uniform) :
    0 < c.right - c.left ∧ (c.right - c.left) ∣ 12 := by
  have registered : c ∈ cells N shifted := by cases shifted <;> exact member
  unfold cells at registered
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp registered
  let width := face N shifted (i + 1) - face N shifted i
  change 0 < width ∧ width ∣ 12
  have lo := face_bounds N shifted i
  have hi := face_bounds N shifted (i + 1)
  have cases : width = 2 ∨ width = 3 ∨ width = 4 := by dsimp [width]; omega
  rcases cases with h | h | h <;> rw [h] <;> decide

private theorem cell_at (N : ℕ) (shifted : Bool) (i : ℕ) {c : RegisteredCell}
    (atIndex : (cells N shifted)[i]? = some c) :
    c.left = face N shifted i ∧ c.right = face N shifted (i + 1) := by
  have valid : i < N := by
    obtain ⟨within, _⟩ := List.getElem?_eq_some_iff.mp atIndex
    simpa only [cells, List.length_map, List.length_range] using within
  simp only [cells, List.getElem?_map, List.getElem?_range valid, Option.map_some,
    Option.some.injEq] at atIndex
  subst c
  exact ⟨rfl, rfl⟩

private theorem uniform_face (N i : ℕ) : face N false i = 3 * i := by simp [face]

/-- Every positive overlap is in the sparse stencil used by `rows`. -/
theorem positive_overlap_support (N : ℕ) (positive : 0 < N) (oldShifted : Bool)
    {i j : ℕ} {old target : RegisteredCell}
    (sourceIndex :
      (if oldShifted then (register N positive).shifted else (register N positive).uniform)[i]? =
        some old)
    (targetIndex :
      (if oldShifted then (register N positive).uniform else (register N positive).shifted)[j]? =
        some target)
    (overlap : max old.left target.left < min old.right target.right) :
    i = j ∨ (if oldShifted then i + 1 = j else i = j + 1) := by
  have leftBeforeRight : target.left < old.right :=
    (le_max_right _ _).trans_lt (overlap.trans_le (min_le_left _ _))
  have rightBeforeLeft : old.left < target.right :=
    (le_max_left _ _).trans_lt (overlap.trans_le (min_le_right _ _))
  cases oldShifted with
  | false =>
    obtain ⟨sourceLeft, sourceRight⟩ := cell_at N false i sourceIndex
    obtain ⟨targetLeft, targetRight⟩ := cell_at N true j targetIndex
    simp only [sourceLeft, sourceRight, targetLeft, targetRight,
      uniform_face] at leftBeforeRight rightBeforeLeft
    have lo := (face_bounds N true j).1
    have hi := (face_bounds N true (j + 1)).2
    change i = j ∨ i = j + 1
    omega
  | true =>
    obtain ⟨sourceLeft, sourceRight⟩ := cell_at N true i sourceIndex
    obtain ⟨targetLeft, targetRight⟩ := cell_at N false j targetIndex
    simp only [sourceLeft, sourceRight, targetLeft, targetRight,
      uniform_face] at leftBeforeRight rightBeforeLeft
    have lo := (face_bounds N true i).1
    have hi := (face_bounds N true (i + 1)).2
    change i = j ∨ i + 1 = j
    omega

/-- The face registration used by the executable replay. -/
def registeredFace (N : ℕ) (shifted : Bool) (i : ℕ) : ℕ := face N shifted i

theorem registeredFace_eq (N : ℕ) (shifted : Bool) (i : ℕ) :
    registeredFace N shifted i = 3 * i + if shifted && 0 < i && i < N then 1 else 0 := rfl

theorem registeredFace_bounds (N : ℕ) (shifted : Bool) (i : ℕ) :
    3 * i ≤ registeredFace N shifted i ∧ registeredFace N shifted i ≤ 3 * i + 1 :=
  face_bounds N shifted i

/-- Select the mesh list taken from the executable registration. -/
def registeredCells (N : ℕ) (positive : 0 < N) (shifted : Bool) : List RegisteredCell :=
  if shifted then (register N positive).shifted else (register N positive).uniform

private theorem registeredCells_eq_cells (N : ℕ) (positive : 0 < N) (shifted : Bool) :
    registeredCells N positive shifted = cells N shifted := by
  cases shifted <;> rfl

theorem registeredCells_length (N : ℕ) (positive : 0 < N) (shifted : Bool) :
    (registeredCells N positive shifted).length = N :=
  mesh_length (register N positive) shifted

def registeredCell (N : ℕ) (positive : 0 < N) (shifted : Bool) (i : Fin N) : RegisteredCell :=
  (registeredCells N positive shifted)[i.val]'(by rw [registeredCells_length]; exact i.isLt)

theorem registeredCell_lookup (N : ℕ) (positive : 0 < N) (shifted : Bool) (i : Fin N) :
    (registeredCells N positive shifted)[i.val]? = some (registeredCell N positive shifted i) :=
  List.getElem?_eq_getElem (by rw [registeredCells_length]; exact i.isLt)

theorem registeredCell_endpoints (N : ℕ) (positive : 0 < N) (shifted : Bool) (i : Fin N) :
    (registeredCell N positive shifted i).left = registeredFace N shifted i.val ∧
      (registeredCell N positive shifted i).right = registeredFace N shifted (i.val + 1) := by
  apply cell_at N shifted i.val
  rw [← registeredCells_eq_cells N positive]
  exact registeredCell_lookup N positive shifted i

def overlapUnits (old target : RegisteredCell) : ℕ :=
  min old.right target.right - max old.left target.left

/-- The integer numerator of the registered overlap fraction with denominator 12. -/
def overlapFactor (old target : RegisteredCell) : ℤ := overlapNumerator old target

theorem overlapFactor_eq (old target : RegisteredCell) :
    overlapFactor old target = ((12 / (target.right - target.left)) * overlapUnits old target : ℕ) :=
  rfl

def registeredChiPrimitive (unit x : ℤ) : ℤ := chiPrimitive unit x

theorem registeredChiPrimitive_eq (unit x : ℤ) :
    registeredChiPrimitive unit x = 2 * x ^ 3 - 3 * x ^ 2 * unit + x * unit ^ 2 := rfl

theorem registeredCell_numerators (N : ℕ) (positive : 0 < N) (shifted : Bool) (i : Fin N) :
    let c := registeredCell N positive shifted i
    let unit : ℤ := (3 * N : ℕ)
    c.sourceNumerator = 3 * ((c.left : ℤ) + c.right - unit) ∧
      c.gapNumerator = registeredChiPrimitive unit c.left - registeredChiPrimitive unit c.right := by
  simp [registeredCell, registeredCells_eq_cells, cells, registeredChiPrimitive]

theorem registeredCell_width (N : ℕ) (positive : 0 < N) (shifted : Bool) (i : Fin N) :
    let c := registeredCell N positive shifted i
    0 < c.right - c.left ∧ (c.right - c.left) ∣ 12 :=
  width_dvd_twelve N positive shifted (List.getElem_mem _)

theorem registeredOverlap_support (N : ℕ) (positive : 0 < N) (oldShifted : Bool) (i j : Fin N)
    (overlap : 0 < overlapUnits (registeredCell N positive oldShifted i)
      (registeredCell N positive (!oldShifted) j)) :
    i.val = j.val ∨ (if oldShifted then i.val + 1 = j.val else i.val = j.val + 1) := by
  refine positive_overlap_support N positive oldShifted
    (target := registeredCell N positive (!oldShifted) j)
    (registeredCell_lookup N positive oldShifted i) ?_ (Nat.sub_pos_iff_lt.mp overlap)
  cases oldShifted
  · exact registeredCell_lookup N positive true j
  · exact registeredCell_lookup N positive false j

/-- Read the stored numerator at a registered index. -/
def valueAt {N : ℕ} (values : CellValues N) (i : Fin N) : Affine :=
  values.val[i.val]'(values.property.symm ▸ i.isLt)

theorem valueAt_lookup {N : ℕ} (values : CellValues N) (i : Fin N) :
    values.val[i.val]? = some (valueAt values i) :=
  List.getElem?_eq_getElem (values.property.symm ▸ i.isLt)

private theorem valueAt_eq_getD {N : ℕ} (values : CellValues N) (i : Fin N) :
    valueAt values i = (values.val[i.val]?).getD zero := by
  rw [valueAt_lookup]
  rfl

private theorem getD_lookup {A : Type} {N : ℕ} {xs : List A} (size : xs.length = N)
    (i : Fin N) (padding : A) : xs[i.val]? = some ((xs[i.val]?).getD padding) := by
  rw [List.getElem?_eq_getElem (size.symm ▸ i.isLt)]
  rfl

/-- The previous shifted cell, or the next uniform cell, when it exists. -/
def neighborIndex {N : ℕ} : Bool → Fin N → Option (Fin N)
  | false, j => if h : j.val + 1 < N then some ⟨j.val + 1, h⟩ else none
  | true, j => if h : 0 < j.val then some ⟨j.val - 1, by have := j.isLt; omega⟩ else none

theorem neighborIndex_some_iff {N : ℕ} (oldShifted : Bool) (j i : Fin N) :
    neighborIndex oldShifted j = some i ↔
      (if oldShifted then i.val + 1 = j.val else i.val = j.val + 1) := by
  cases oldShifted with
  | false =>
    have bound := i.isLt
    by_cases h : j.val + 1 < N
    · simp [neighborIndex, h, Fin.ext_iff, eq_comm]
    · simp [neighborIndex, h]
      omega
  | true =>
    by_cases h : 0 < j.val
    · simp [neighborIndex, h, Fin.ext_iff]
      omega
    · simp [neighborIndex, h]
      omega

private theorem neighbor_lookup {A : Type} {N : ℕ} {xs : List A} (size : xs.length = N)
    (shifted : Bool) (padding : A) (j : Fin N) :
    (if shifted then padding :: xs else xs.drop 1 ++ [padding])[j.val]? =
      some (match neighborIndex shifted j with
        | none => padding
        | some i => (xs[i.val]?).getD padding) := by
  cases shifted with
  | false =>
    change (xs.drop 1 ++ [padding])[j.val]? = _
    by_cases next : j.val + 1 < N
    · have before : j.val < (xs.drop 1).length := by simp only [List.length_drop, size]; omega
      rw [List.getElem?_append_left before, List.getElem?_drop, Nat.add_comm 1]
      simp only [neighborIndex, next, dif_pos]
      exact getD_lookup size ⟨j.val + 1, next⟩ padding
    · have valid := j.isLt
      have atEnd : (xs.drop 1).length = j.val := by simp only [List.length_drop, size]; omega
      rw [List.getElem?_append_right atEnd.le, atEnd, Nat.sub_self]
      simp [neighborIndex, next]
  | true =>
    change (padding :: xs)[j.val]? = _
    cases index : j.val with
    | zero => simp [neighborIndex, index]
    | succ n =>
      have valid : n < N := by have := j.isLt; omega
      simpa [neighborIndex, index] using getD_lookup size ⟨n, valid⟩ padding

private theorem adjacent_lookup {A : Type} {N : ℕ} {xs : List A} (size : xs.length = N)
    (shifted : Bool) (padding : A) (j : Fin N) :
    (adjacent shifted padding xs)[j.val]? =
      some ((xs[j.val]?).getD padding, match neighborIndex shifted j with
        | none => padding
        | some i => (xs[i.val]?).getD padding) :=
  List.getElem?_zip_eq_some.mpr ⟨getD_lookup size j padding, neighbor_lookup size shifted padding j⟩

private theorem rows_lookup (N : ℕ) (positive : 0 < N) (shifted : Bool) (j : Fin N) :
    let old := registeredCells N positive shifted
    let target := registeredCell N positive (!shifted) j
    (rows old (registeredCells N positive (!shifted)) shifted)[j.val]? =
      some (overlapFactor (registeredCell N positive shifted j) target,
        match neighborIndex shifted j with
        | none => 0
        | some i => overlapFactor (registeredCell N positive shifted i) target) := by
  dsimp
  let padding : RegisteredCell := ⟨0, 0, 0, 0⟩
  have getD_eq (i : Fin N) :
      ((registeredCells N positive shifted)[i.val]?).getD padding =
        registeredCell N positive shifted i := by rw [registeredCell_lookup]; rfl
  have source := adjacent_lookup (registeredCells_length N positive shifted) shifted padding j
  simp only [getD_eq] at source
  unfold rows
  rw [List.getElem?_zipWith, registeredCell_lookup, source]
  cases neighborIndex shifted j
  · simp [padding, overlapNumerator, overlapFactor]
  · rfl

private theorem eval_add (x y : Affine) (a b : ℝ) :
    (add x y).eval a b = x.eval a b + y.eval a b := by
  simp only [add, Affine.eval, Int.cast_add]
  ring

private theorem eval_scaleBy (m : ℤ) (x : Affine) (a b : ℝ) :
    (scaleBy m x).eval a b = (m : ℝ) * x.eval a b := by
  simp only [scaleBy, Affine.eval, Int.cast_mul]
  ring

private theorem eval_zero (a b : ℝ) : zero.eval a b = 0 := by simp [zero, Affine.eval]

/-- Read the numerator from the actual computed transfer list. -/
theorem transfer_value_eval (N : ℕ) (positive : 0 < N) (state : ReplayState N)
    (finish : CellValues N) (j : Fin N) (a b : ℝ) :
    let target := registeredCell N positive (!state.shifted) j
    (valueAt (transfer (register N positive) state finish).cellValues j).eval a b =
      (overlapFactor (registeredCell N positive state.shifted j) target : ℝ) *
        (valueAt finish j).eval a b +
      (match neighborIndex state.shifted j with
      | none => 0
      | some i => (overlapFactor (registeredCell N positive state.shifted i) target : ℝ) *
          (valueAt finish i).eval a b) := by
  let grid := register N positive
  have actualRows :
      (if state.shifted then grid.toUniform else grid.toShifted) =
        rows (registeredCells N positive state.shifted)
          (registeredCells N positive (!state.shifted)) state.shifted := by
    cases state.shifted <;> rfl
  change (valueAt (transfer grid state finish).cellValues j).eval a b = _
  simp only [valueAt_eq_getD, ReplayState.cellValues, transfer]
  rw [actualRows, List.getElem?_zipWith, rows_lookup, adjacent_lookup finish.property]
  cases neighborIndex state.shifted j
  · simp [eval_add, eval_scaleBy, eval_zero]
  · simp only [Option.getD_some, eval_add, eval_scaleBy]

theorem register_unit (N : ℕ) (positive : 0 < N) : (register N positive).unit = 3 * N := rfl

theorem register_initial_scale (N : ℕ) (positive : 0 < N) :
    (register N positive).initialScale = 2 * (3 * N) ^ 2 := rfl

theorem register_gap_base_scale (N : ℕ) (positive : 0 < N) :
    (register N positive).gapBaseScale = (16 * (3 * N) ^ 3) * (2 * (3 * N) ^ 2) := rfl

@[simp] theorem initial_shifted {N : ℕ} (grid : RegisteredGrid N) :
    (initial grid).shifted = false := rfl

@[simp] theorem initial_scaleMultiplier {N : ℕ} (grid : RegisteredGrid N) :
    (initial grid).scaleMultiplier = 1 := rfl

@[simp] theorem transfer_shifted {N : ℕ}
    (grid : RegisteredGrid N) (state : ReplayState N) (finish : CellValues N) :
    (transfer grid state finish).shifted = !state.shifted := rfl

@[simp] theorem transfer_scaleMultiplier {N : ℕ}
    (grid : RegisteredGrid N) (state : ReplayState N) (finish : CellValues N) :
    (transfer grid state finish).scaleMultiplier = state.scaleMultiplier * 12 := rfl

/-- Evaluate the stored initial affine numerator in one uniform cell. -/
theorem initial_value_eval (N : ℕ) (positive : 0 < N) (i : Fin N) (a b : ℝ) :
    let c := registeredCell N positive false i
    let E : ℝ := (3 * N : ℕ)
    (valueAt (initial (register N positive)).cellValues i).eval a b =
      2 * E ^ 2 + a * (2 * E * ((c.left : ℝ) + c.right - E)) +
        b * (4 * ((c.left : ℝ) ^ 2 + c.left * c.right + (c.right : ℝ) ^ 2) -
          6 * E * ((c.left : ℝ) + c.right) + 2 * E ^ 2) := by
  have lookup : (register N positive).uniform[i.val]? = some (registeredCell N positive false i) :=
    registeredCell_lookup N positive false i
  simp only [valueAt_eq_getD, ReplayState.cellValues, initial, List.getElem?_map, lookup,
    Option.map_some, Option.getD_some, Affine.eval, register_unit, register_initial_scale]
  push_cast
  rfl

/-- Evaluate the actual value in the list emitted by source evolution. -/
theorem advance_value_eval (N : ℕ) (positive : 0 < N) (state : ReplayState N)
    (i : Fin N) (a b : ℝ) :
    (valueAt (advance (register N positive) state).2 i).eval a b =
      (valueAt state.cellValues i).eval a b + (state.scaleMultiplier : ℝ) *
        ((registeredCell N positive state.shifted i).sourceNumerator : ℝ) := by
  rw [valueAt_eq_getD (advance (register N positive) state).2 i]
  simp only [advance]
  rw [List.getElem?_zipWith, ← registeredCells, registeredCell_lookup,
    show state.values[i.val]? = some (valueAt state.cellValues i) from
      valueAt_lookup state.cellValues i]
  simp only [Option.getD_some, Affine.eval, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  ring

private theorem fold_dot_eval (xs : List (RegisteredCell × Affine)) (acc : Affine) (a b : ℝ) :
    (xs.foldl (fun acc (c, v) => add acc (scaleBy c.gapNumerator v)) acc).eval a b =
      acc.eval a b + (xs.map fun (c, v) => (c.gapNumerator : ℝ) * v.eval a b).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨c, v⟩ := head
    simp only [List.foldl_cons, ih, eval_add, eval_scaleBy, List.map_cons, List.sum_cons]
    ring

private theorem observe_eval (N : ℕ) (positive : 0 < N) (shifted : Bool) (values : CellValues N)
    (scale : ℕ) (a b : ℝ) :
    (observe (registeredCells N positive shifted) values.val scale).eval a b =
      100 * (∑ i : Fin N, ((registeredCell N positive shifted i).gapNumerator : ℝ) *
        (valueAt values i).eval a b) + (scale : ℝ) := by
  have zipped : (registeredCells N positive shifted).zip values.val =
      List.ofFn (fun i : Fin N => (registeredCell N positive shifted i, valueAt values i)) := by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_ofFn]
    by_cases within : j < N
    · rw [dif_pos within]
      exact List.getElem?_zip_eq_some.mpr
        ⟨registeredCell_lookup N positive shifted ⟨j, within⟩,
          valueAt_lookup values ⟨j, within⟩⟩
    · rw [dif_neg within]
      exact List.getElem?_eq_none (by
        simpa only [List.length_zip, registeredCells_length, values.property, min_self] using
          Nat.le_of_not_gt within)
  rw [observe, eval_add, eval_scaleBy, fold_dot_eval, eval_zero, zero_add, zipped,
    List.map_ofFn, List.sum_ofFn]
  simp [Affine.eval]

theorem advance_gap_scale {N : ℕ} (grid : RegisteredGrid N) (state : ReplayState N) :
    (advance grid state).1.scale = 100 * (grid.gapBaseScale * state.scaleMultiplier) := rfl

/-- The recorded start is the signed fixed row applied to the actual start state. -/
theorem advance_start_eval (N : ℕ) (positive : 0 < N) (state : ReplayState N) (a b : ℝ) :
    (advance (register N positive) state).1.start.eval a b =
      100 * (∑ i : Fin N, ((registeredCell N positive state.shifted i).gapNumerator : ℝ) *
        (valueAt state.cellValues i).eval a b) +
        (((register N positive).gapBaseScale * state.scaleMultiplier : ℕ) : ℝ) :=
  observe_eval N positive state.shifted state.cellValues _ a b

/-- The recorded finish uses the same row on the state after source evolution. -/
theorem advance_finish_eval (N : ℕ) (positive : 0 < N) (state : ReplayState N) (a b : ℝ) :
    (advance (register N positive) state).1.finish.eval a b =
      100 * (∑ i : Fin N, ((registeredCell N positive state.shifted i).gapNumerator : ℝ) *
        (valueAt (advance (register N positive) state).2 i).eval a b) +
        (((register N positive).gapBaseScale * state.scaleMultiplier : ℕ) : ℝ) :=
  observe_eval N positive state.shifted (advance (register N positive) state).2 _ a b

end Navier.Endpoint.JointGuard.DirectionalBenchmark.Replay
