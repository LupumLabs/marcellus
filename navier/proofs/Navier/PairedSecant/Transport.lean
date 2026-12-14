import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Reflection
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact transport of the normalized primitive difference along a recorded history.

Both meshes use the same finite index type. The stage matrices, residuals, and
terminal observation row are data supplied by the chosen history and query.
-/

namespace Navier.PairedSecant.Transport

open Matrix
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- An evolution stores its elapsed duration and the residual of its rounded incoming flux. -/
inductive Stage (ι : Type*) where
  | evolution (P : Matrix ι ι ℝ) (elapsed : ℝ) (residual : ι → ℝ)
  | remap (M : Matrix ι ι ℝ)

variable {ι : Type*}

def Stage.matrix : Stage ι → Matrix ι ι ℝ
  | .evolution P _ _ => P
  | .remap M => M

variable [Fintype ι]

def Stage.advance (stage : Stage ι) (rho : ℝ) (W : ι → ℝ) : ι → ℝ :=
  match stage with
  | .evolution P elapsed residual => P *ᵥ W - (elapsed * rho) • residual
  | .remap M => M *ᵥ W

/-- Apply the recorded stages in chronological order. -/
def replay (rho : ℝ) : List (Stage ι) → (ι → ℝ) → (ι → ℝ)
  | [], W => W
  | stage :: later, W => replay rho later (stage.advance rho W)

/-- Pull the terminal row back through the linear parts of the supplied stages. -/
def adjoint : List (Stage ι) → (ι → ℝ) → (ι → ℝ)
  | [], terminal => terminal
  | stage :: later, terminal => adjoint later terminal ᵥ* stage.matrix

/-- Sum a supplied value at each source window with its elapsed weight.
The value can use the window data and all subsequent stages. -/
def sumSources (history : List (Stage ι))
    (value : Matrix ι ι ℝ → ℝ → (ι → ℝ) → List (Stage ι) → ℝ) : ℝ :=
  match history with
  | [] => 0
  | .evolution P elapsed residual :: later =>
      elapsed * value P elapsed residual later + sumSources later value
  | .remap _ :: later => sumSources later value

def sourceSum (history : List (Stage ι)) (terminal : ι → ℝ) : ℝ :=
  sumSources history fun _ _ residual later => adjoint later terminal ⬝ᵥ residual

theorem replay_append (rho : ℝ) (earlier later : List (Stage ι)) (W : ι → ℝ) :
    replay rho (earlier ++ later) W = replay rho later (replay rho earlier W) := by
  induction earlier generalizing W with
  | nil => rfl
  | cons stage earlier ih => exact ih (stage.advance rho W)

/-- Pairing the forward replay gives the transported initial state and the signed source sum. -/
theorem replay_pairing (rho : ℝ) (history : List (Stage ι)) (initial terminal : ι → ℝ) :
    terminal ⬝ᵥ replay rho history initial =
      adjoint history terminal ⬝ᵥ initial - rho * sourceSum history terminal := by
  induction history generalizing initial with
  | nil => simp [replay, adjoint, sourceSum, sumSources]
  | cons stage later ih =>
    rw [replay, ih]
    cases stage with
    | evolution P elapsed residual =>
      simp only [Stage.advance, adjoint, Stage.matrix, sourceSum, sumSources,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec]
      ring
    | remap M =>
      simp only [Stage.advance, adjoint, Stage.matrix, sourceSum, sumSources,
        Matrix.dotProduct_mulVec]

theorem replay_zero_pairing (rho : ℝ) (history : List (Stage ι)) (terminal : ι → ℝ) :
    terminal ⬝ᵥ replay rho history 0 = -rho * sourceSum history terminal := by
  rw [replay_pairing, dotProduct_zero, zero_sub, neg_mul]

/-- Isolate one injection while holding the recorded evolution and suffix fixed.
The row at the injection is the pullback through `later`. -/
theorem post_source_pairing (rho : ℝ) (earlier later : List (Stage ι))
    (P : Matrix ι ι ℝ) (elapsed : ℝ) (residual initial terminal : ι → ℝ) :
    terminal ⬝ᵥ replay rho (earlier ++ .evolution P elapsed residual :: later) initial -
        terminal ⬝ᵥ replay rho (earlier ++ .evolution P elapsed 0 :: later) initial =
      -(elapsed * rho) * (adjoint later terminal ⬝ᵥ residual) := by
  simp only [replay_append, replay, Stage.advance, smul_zero, sub_zero, replay_pairing,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

/-- A remap immediately after the injection acts on its post-evolution state. -/
theorem post_source_pairing_remap (rho : ℝ) (earlier later : List (Stage ι))
    (P M : Matrix ι ι ℝ) (elapsed : ℝ) (residual initial terminal : ι → ℝ) :
    terminal ⬝ᵥ replay rho (earlier ++ .evolution P elapsed residual :: .remap M :: later)
        initial -
        terminal ⬝ᵥ replay rho (earlier ++ .evolution P elapsed 0 :: .remap M :: later)
          initial =
      -(elapsed * rho) * ((adjoint later terminal ᵥ* M) ⬝ᵥ residual) := by
  exact post_source_pairing rho earlier (.remap M :: later) P elapsed residual initial terminal

def RowStochastic (P : Matrix ι ι ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

def rowL1 (row : ι → ℝ) : ℝ := ∑ i, |row i|

/-- Right multiplication by a stochastic matrix contracts every signed row. -/
theorem rowL1_vecMul_le (row : ι → ℝ) (P : Matrix ι ι ℝ) (stochastic : RowStochastic P) :
    rowL1 (row ᵥ* P) ≤ rowL1 row := by
  unfold rowL1
  calc
    (∑ j, |(row ᵥ* P) j|) ≤ ∑ j, ∑ i, |row i * P i j| :=
      Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs (fun i => row i * P i j) _
    _ = ∑ j, ∑ i, |row i| * P i j := by
      simp only [abs_mul, abs_of_nonneg (stochastic.1 _ _)]
    _ = ∑ i, ∑ j, |row i| * P i j := Finset.sum_comm
    _ = ∑ i, |row i| := by simp only [← Finset.mul_sum, stochastic.2, mul_one]

theorem rowL1_adjoint_le (history : List (Stage ι)) (terminal : ι → ℝ)
    (stochastic : ∀ stage ∈ history, RowStochastic stage.matrix) :
    rowL1 (adjoint history terminal) ≤ rowL1 terminal := by
  induction history with
  | nil => exact le_rfl
  | cons stage later ih =>
    exact (rowL1_vecMul_le (adjoint later terminal) stage.matrix
      (stochastic stage (List.mem_cons_self ..))).trans
      (ih fun next inside => stochastic next (List.mem_cons_of_mem stage inside))

theorem abs_dotProduct_le_rowL1_mul (row residual : ι → ℝ) (bound : ℝ)
    (bounded : ∀ i, |residual i| ≤ bound) :
    |row ⬝ᵥ residual| ≤ rowL1 row * bound := by
  calc
    |row ⬝ᵥ residual| ≤ ∑ i, |row i * residual i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |row i| * bound := by
      simp only [abs_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bounded i) (abs_nonneg _)
    _ = rowL1 row * bound := Finset.sum_mul .. |>.symm

/-- Bounds on the individual signed pairings compose with the actual elapsed durations. -/
theorem abs_sourceSum_le (history : List (Stage ι)) (terminal : ι → ℝ)
    (bound : Matrix ι ι ℝ → ℝ → (ι → ℝ) → List (Stage ι) → ℝ)
    (windows : ∀ (earlier : List (Stage ι)) P elapsed residual later,
      history = earlier ++ .evolution P elapsed residual :: later →
        0 ≤ elapsed ∧ |adjoint later terminal ⬝ᵥ residual| ≤ bound P elapsed residual later) :
    |sourceSum history terminal| ≤ sumSources history bound := by
  induction history with
  | nil => simp [sourceSum, sumSources]
  | cons stage later ih =>
    have tailBound := ih fun earlier P elapsed residual suffix split =>
      windows (stage :: earlier) P elapsed residual suffix (congrArg (List.cons stage) split)
    cases stage with
    | evolution P elapsed residual =>
      obtain ⟨nonneg, pairingBound⟩ := windows [] P elapsed residual later rfl
      simp only [sourceSum, sumSources] at *
      exact (abs_add_le ..).trans (by
        rw [abs_mul, abs_of_nonneg nonneg]
        exact add_le_add (mul_le_mul_of_nonneg_left pairingBound nonneg) tailBound)
    | remap M => exact tailBound

/-- A finite correction certificate with a caller-supplied bound at each post-source row. -/
theorem abs_replay_zero_pairing_le (rho : ℝ) (rho_nonneg : 0 ≤ rho)
    (history : List (Stage ι)) (terminal : ι → ℝ)
    (bound : Matrix ι ι ℝ → ℝ → (ι → ℝ) → List (Stage ι) → ℝ)
    (windows : ∀ (earlier : List (Stage ι)) P elapsed residual later,
      history = earlier ++ .evolution P elapsed residual :: later →
        0 ≤ elapsed ∧ |adjoint later terminal ⬝ᵥ residual| ≤ bound P elapsed residual later) :
    |terminal ⬝ᵥ replay rho history 0| ≤ rho * sumSources history bound := by
  rw [replay_zero_pairing, abs_mul, abs_neg, abs_of_nonneg rho_nonneg]
  exact mul_le_mul_of_nonneg_left (abs_sourceSum_le history terminal bound windows) rho_nonneg

/-- Check a partial query and both cut traces with a noncommuting evolution and remap. -/
theorem elapsed_source_timing_regression :
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 0]
    let terminal : Fin 2 → ℝ := ![1, -2]
    let residual : Fin 2 → ℝ := ![2, -1]
    let partialWindow := Stage.evolution P (1 / 4) residual
    let window := Stage.evolution P (1 / 2) residual
    terminal ⬝ᵥ replay (1 / 4) [partialWindow] 0 = -(1 / 4) ∧
      terminal ⬝ᵥ replay (1 / 4) [window] 0 = -(1 / 2) ∧
      terminal ⬝ᵥ replay (1 / 4) [window, .remap M] 0 = 1 / 4 := by
  dsimp only
  simp only [replay_zero_pairing]
  norm_num [sourceSum, sumSources, adjoint, Stage.matrix, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two]

end
end Navier.PairedSecant.Transport

/-- info: 'Navier.PairedSecant.Transport.replay_zero_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.Transport.replay_zero_pairing

/-- info: 'Navier.PairedSecant.Transport.post_source_pairing_remap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.Transport.post_source_pairing_remap

/-- info: 'Navier.PairedSecant.Transport.rowL1_adjoint_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.Transport.rowL1_adjoint_le

/-- info: 'Navier.PairedSecant.Transport.abs_replay_zero_pairing_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.Transport.abs_replay_zero_pairing_le

/-- info: 'Navier.PairedSecant.Transport.elapsed_source_timing_regression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.Transport.elapsed_source_timing_regression
