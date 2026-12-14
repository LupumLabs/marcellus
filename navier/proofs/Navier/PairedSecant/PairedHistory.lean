import Navier.PairedSecant.Window

/-! The paired primitives and their transport stages share the registered mesh geometry. -/

namespace Navier.PairedSecant.PairedHistory

open Matrix Transport Window
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

abbrev Node (cells : ℕ) := Fin (cells + 1)

inductive Mesh where
  | uniform
  | shifted
  deriving DecidableEq

variable {cells : ℕ}

/-- Registered coordinates as integer ticks over `3 * cells`. -/
def Mesh.tick (mesh : Mesh) (i : Node cells) : ℕ :=
  3 * i.val + if mesh = .shifted ∧ 0 < i.val ∧ i.val < cells then 1 else 0

def Mesh.coordinate (mesh : Mesh) (i : Node cells) : ℝ := mesh.tick i / (3 * (cells : ℝ))

@[simp] private theorem uniform_tick (i : Node cells) : Mesh.uniform.tick i = 3 * i.val := by
  simp [Mesh.tick]

private theorem tick_bounds (mesh : Mesh) (i : Node cells) :
    3 * i.val ≤ mesh.tick i ∧ mesh.tick i ≤ 3 * i.val + 1 := by
  unfold Mesh.tick
  split <;> omega

private theorem coordinate_le_of_tick_le (old new : Mesh) {i j : Node cells}
    (ordered : old.tick i ≤ new.tick j) : old.coordinate i ≤ new.coordinate j :=
  div_le_div_of_nonneg_right (by exact_mod_cast ordered) (by positivity)

theorem Mesh.coordinate_strictMono (mesh : Mesh) : StrictMono (mesh.coordinate (cells := cells)) := by
  intro i j ordered
  have index_lt : i.val < j.val := ordered
  have j_bound := j.isLt
  have pos : (0 : ℝ) < (cells : ℝ) := by exact_mod_cast (show 0 < cells by omega)
  have tick_lt : mesh.tick i < mesh.tick j := by
    have upper := (tick_bounds mesh i).2
    have lower := (tick_bounds mesh j).1
    omega
  exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by exact_mod_cast tick_lt)

/-- The two neighbors and their widths come from the same coordinates as the remap. -/
def Mesh.faces (mesh : Mesh) (i : Node cells) : Option (InteriorFace (Node cells)) :=
  if inside : 0 < i.val ∧ i.val < cells then
    let left : Node cells := ⟨i.val - 1, by omega⟩
    let right : Node cells := ⟨i.val + 1, by omega⟩
    let x := mesh.coordinate i
    have x_nonneg : 0 ≤ x := by
      dsimp [x, Mesh.coordinate]
      positivity
    have x_le_one : x ≤ 1 := by
      have bound := (tick_bounds mesh i).2
      have tick_le : mesh.tick i ≤ 3 * cells := by omega
      have pos : (0 : ℝ) < (cells : ℝ) := by exact_mod_cast (show 0 < cells by omega)
      exact (div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact_mod_cast tick_le)
    some ⟨⟨x, x - mesh.coordinate left, mesh.coordinate right - x, x_nonneg, x_le_one,
      sub_pos.mpr (mesh.coordinate_strictMono (show left.val < i.val by dsimp [left]; omega)),
      sub_pos.mpr (mesh.coordinate_strictMono (show i.val < right.val by dsimp [right]; omega))⟩,
      left, right⟩
  else none

/-- An exact sample of the old primitive uses one node or a verified adjacent bracket. -/
private inductive Sample {cells : ℕ} (old : Mesh) (x : ℝ) where
  | node (i : Node cells) (at_node : old.coordinate i = x)
  | cell (i : Fin cells) (lower : old.coordinate i.castSucc ≤ x) (upper : x ≤ old.coordinate i.succ)

private def sample (old new : Mesh) (j : Node cells) : Sample (cells := cells) old (new.coordinate j) :=
  match old, new with
  | .uniform, .uniform => .node j rfl
  | .shifted, .shifted => .node j rfl
  | .uniform, .shifted =>
    if inside : 0 < j.val ∧ j.val < cells then
      let i : Fin cells := ⟨j.val, inside.2⟩
      .cell i (coordinate_le_of_tick_le .uniform .shifted (by simp [i, Mesh.tick, inside]))
        (coordinate_le_of_tick_le .shifted .uniform (by
          have bound := (tick_bounds .shifted j).2
          simp [i]
          omega))
    else .node j (by simp only [Mesh.coordinate, Mesh.tick, reduceCtorEq, true_and, false_and,
      if_false, if_neg inside, Nat.add_zero])
  | .shifted, .uniform =>
    if inside : 0 < j.val ∧ j.val < cells then
      let i : Fin cells := ⟨j.val - 1, by omega⟩
      .cell i (coordinate_le_of_tick_le .shifted .uniform (by
          have bound := (tick_bounds .shifted i.castSucc).2
          simp [i] at bound ⊢
          omega))
        (coordinate_le_of_tick_le .uniform .shifted (by
          have bound := (tick_bounds .shifted i.succ).1
          simp [i] at bound ⊢
          omega))
    else .node j (by simp only [Mesh.coordinate, Mesh.tick, reduceCtorEq, true_and, false_and,
      if_false, if_neg inside, Nat.add_zero])

private def fraction (old : Mesh) (x : ℝ) (i : Fin cells) : ℝ :=
  (x - old.coordinate i.castSucc) / (old.coordinate i.succ - old.coordinate i.castSucc)

private def Sample.row {old : Mesh} {x : ℝ} : Sample (cells := cells) old x → Node cells → ℝ
  | .node i _ => fun j => if j = i then 1 else 0
  | .cell i _ _ => fun j =>
    (if j = i.castSucc then 1 - fraction old x i else 0) +
      (if j = i.succ then fraction old x i else 0)

private def Sample.value {old : Mesh} {x : ℝ} (z : Node cells → ℝ) : Sample (cells := cells) old x → ℝ
  | .node i _ => z i
  | .cell i _ _ => (1 - fraction old x i) * z i.castSucc + fraction old x i * z i.succ

/-- Evaluate the old continuous piecewise linear primitive at each new node. -/
def interpolate (old new : Mesh) (z : Node cells → ℝ) : Node cells → ℝ :=
  fun i => (sample old new i).value z

def remapMatrix (old new : Mesh) : Matrix (Node cells) (Node cells) ℝ :=
  fun i => (sample old new i).row

theorem remapMatrix_mulVec (old new : Mesh) (z : Node cells → ℝ) :
    remapMatrix old new *ᵥ z = interpolate old new z := by
  funext i
  change (sample old new i).row ⬝ᵥ z = (sample old new i).value z
  cases sample old new i <;>
    simp [Sample.row, Sample.value, dotProduct, add_mul, Finset.sum_add_distrib, ite_mul]

theorem remapMatrix_stochastic (old new : Mesh) : RowStochastic (remapMatrix (cells := cells) old new) := by
  constructor
  · intro i j
    change 0 ≤ (sample old new i).row j
    cases sample old new i with
    | node k _ => simp only [Sample.row]; split <;> positivity
    | cell k lower upper =>
      have width : 0 < old.coordinate k.succ - old.coordinate k.castSucc :=
        sub_pos.mpr (old.coordinate_strictMono (by simp))
      have nonneg : 0 ≤ fraction old (new.coordinate i) k := div_nonneg (sub_nonneg.mpr lower) width.le
      have le_one : fraction old (new.coordinate i) k ≤ 1 :=
        (div_le_iff₀ width).mpr (by linarith)
      simp only [Sample.row]
      split_ifs <;> linarith
  · intro i
    change ∑ j, (sample old new i).row j = 1
    cases sample old new i <;> simp [Sample.row, Finset.sum_add_distrib]

@[simp] theorem interpolate_self (mesh : Mesh) (z : Node cells → ℝ) : interpolate mesh mesh z = z := by
  cases mesh <;> rfl

/-- At the first interior uniform node, the old shifted cell has width `4 / (3 * cells)`. -/
theorem first_reverse_overlap (count : 1 < cells) (z : Node cells → ℝ) :
    interpolate .shifted .uniform z ⟨1, by omega⟩ = z 0 / 4 + 3 * z ⟨1, by omega⟩ / 4 := by
  let first : Node cells := ⟨1, by omega⟩
  let cell : Fin cells := ⟨0, by omega⟩
  have inside : 0 < first.val ∧ first.val < cells := ⟨by change 0 < (1 : ℕ); decide, count⟩
  have pos : (0 : ℝ) < (cells : ℝ) := by exact_mod_cast (show 0 < cells by omega)
  have ratio : fraction .shifted (Mesh.uniform.coordinate first) cell = 3 / 4 := by
    rw [fraction, show cell.castSucc = 0 by rfl, show cell.succ = first by rfl]
    simp [Mesh.coordinate, Mesh.tick, first, count]
    field_simp [pos.ne']
  change interpolate .shifted .uniform z first = z 0 / 4 + 3 * z first / 4
  simp only [interpolate, sample, dif_pos inside, Sample.value]
  change (1 - fraction .shifted (Mesh.uniform.coordinate first) cell) * z 0 +
    fraction .shifted (Mesh.uniform.coordinate first) cell * z first = _
  rw [ratio]
  ring

structure Pair (cells : ℕ) where
  mesh : Mesh
  rounded : Node cells → ℝ
  exact : Node cells → ℝ

inductive Step (cells : ℕ) where
  | evolution (elapsed : ℝ) (residual : Node cells → ℝ)
  | remap (target : Mesh)

def Step.advance (step : Step cells) (nonlinearity quantum : ℝ) (p : Pair cells) : Pair cells :=
  match step with
  | .evolution elapsed residual =>
    ⟨p.mesh,
      update p.rounded (roundedFluxes p.mesh.faces nonlinearity quantum p.rounded residual) elapsed,
      update p.exact (idealFluxes p.mesh.faces nonlinearity p.exact) elapsed⟩
  | .remap target => ⟨target, interpolate p.mesh target p.rounded, interpolate p.mesh target p.exact⟩

def Step.stage (step : Step cells) (nonlinearity : ℝ) (p : Pair cells) : Stage (Node cells) :=
  match step with
  | .evolution elapsed residual =>
    Window.evolution p.mesh.faces nonlinearity elapsed p.rounded p.exact residual
  | .remap target => .remap (remapMatrix p.mesh target)

/-- A query stops after its elapsed update and includes the remap exactly when requested. -/
def run (nonlinearity quantum : ℝ) : List (Step cells) → Pair cells → Pair cells
  | [], initial => initial
  | step :: later, initial => run nonlinearity quantum later (step.advance nonlinearity quantum initial)

def stages (nonlinearity quantum : ℝ) : List (Step cells) → Pair cells → List (Stage (Node cells))
  | [], _ => []
  | step :: later, initial =>
    step.stage nonlinearity initial :: stages nonlinearity quantum later (step.advance nonlinearity quantum initial)

private theorem normalized_interpolate (h : ℝ) (old new : Mesh) (rounded ideal : Node cells → ℝ) :
    normalized h (interpolate old new rounded) (interpolate old new ideal) =
      remapMatrix old new *ᵥ normalized h rounded ideal := by
  have scaled (a b : Node cells → ℝ) : normalized h a b = h⁻¹ • (a - b) := by
    funext i
    simp only [normalized, div_eq_mul_inv, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, mul_comm]
  simp only [← remapMatrix_mulVec, scaled, Matrix.mulVec_smul, Matrix.mulVec_sub]

private theorem Step.normalized_advance (step : Step cells) (nonlinearity quantum : ℝ) {h : ℝ}
    (h_ne : h ≠ 0) (p : Pair cells) :
    normalized h (step.advance nonlinearity quantum p).rounded (step.advance nonlinearity quantum p).exact =
      (step.stage nonlinearity p).advance (quantum / h) (normalized h p.rounded p.exact) := by
  cases step with
  | evolution elapsed residual =>
    exact (evolution_advance p.mesh.faces nonlinearity quantum elapsed h_ne p.rounded p.exact residual).symm
  | remap target => exact normalized_interpolate h p.mesh target p.rounded p.exact

/-- Every actual paired prefix determines the replay matrices, sources and elapsed durations. -/
theorem normalized_run (nonlinearity quantum : ℝ) {h : ℝ} (h_ne : h ≠ 0)
    (history : List (Step cells)) (initial : Pair cells) :
    normalized h (run nonlinearity quantum history initial).rounded (run nonlinearity quantum history initial).exact =
      replay (quantum / h) (stages nonlinearity quantum history initial) (normalized h initial.rounded initial.exact) := by
  induction history generalizing initial with
  | nil => rfl
  | cons step later ih =>
    simp only [run, stages, replay, ← step.normalized_advance nonlinearity quantum h_ne]
    exact ih _

theorem normalized_run_of_common (nonlinearity quantum : ℝ) {h : ℝ} (h_ne : h ≠ 0)
    (history : List (Step cells)) (initial : Pair cells) (common : initial.rounded = initial.exact) :
    normalized h (run nonlinearity quantum history initial).rounded (run nonlinearity quantum history initial).exact =
      replay (quantum / h) (stages nonlinearity quantum history initial) 0 := by
  have initial_zero : normalized h initial.rounded initial.exact = 0 := by
    rw [common]
    funext i
    simp [normalized]
  rw [normalized_run nonlinearity quantum h_ne, initial_zero]

end
end Navier.PairedSecant.PairedHistory

/-- info: 'Navier.PairedSecant.PairedHistory.remapMatrix_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.PairedHistory.remapMatrix_stochastic

/-- info: 'Navier.PairedSecant.PairedHistory.normalized_run_of_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.PairedHistory.normalized_run_of_common
