import Mathlib.Tactic.Linarith
import Navier.PairedSecant.Transport

/-! The transported square of the paired primitive pays mixing at every stage. -/

namespace Navier.PairedSquareBudget.TransportedSquare

open Matrix
open Navier.PairedSecant.Transport
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable {ι : Type*} [Fintype ι]

def square (W : ι → ℝ) : ι → ℝ := fun i => W i ^ 2

/-- Mixing of the incoming primal vector in each row of a stage. -/
def rowVariance (M : Matrix ι ι ℝ) (W : ι → ℝ) : ι → ℝ :=
  M *ᵥ square W - square (M *ᵥ W)

theorem rowVariance_eq_sum (M : Matrix ι ι ℝ) (W : ι → ℝ) (stochastic : RowStochastic M)
    (i : ι) :
    rowVariance M W i = ∑ j, M i j * (W j - (M *ᵥ W) i) ^ 2 := by
  let mean := (M *ᵥ W) i
  have mean_eq : (∑ j, M i j * W j) = mean := rfl
  calc
    rowVariance M W i = (∑ j, M i j * W j ^ 2) - 2 * mean * mean + mean ^ 2 * 1 := by
      change (∑ j, M i j * W j ^ 2) - mean ^ 2 = _
      ring
    _ = (∑ j, M i j * W j ^ 2) - (2 * mean) * (∑ j, M i j * W j) +
        mean ^ 2 * (∑ j, M i j) := by rw [mean_eq, stochastic.2 i]
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      change M i j * W j ^ 2 - 2 * mean * (M i j * W j) + mean ^ 2 * M i j =
        M i j * (W j - mean) ^ 2
      ring

theorem rowVariance_nonneg (M : Matrix ι ι ℝ) (W : ι → ℝ) (stochastic : RowStochastic M) (i : ι) :
    0 ≤ rowVariance M W i := by
  rw [rowVariance_eq_sum M W stochastic i]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (stochastic.1 i j) (sq_nonneg _)

/-- The forcing work in the primal square uses the row at the source injection. -/
theorem stage_square_identity (M : Matrix ι ι ℝ) (W f μ : ι → ℝ) :
    μ ⬝ᵥ square (M *ᵥ W + f) - (μ ᵥ* M) ⬝ᵥ square W + μ ⬝ᵥ rowVariance M W =
      μ ⬝ᵥ (fun i => 2 * f i * (M *ᵥ W) i + f i ^ 2) := by
  rw [← Matrix.dotProduct_mulVec, ← dotProduct_sub, ← dotProduct_add]
  congr 1
  funext i
  simp only [square, rowVariance, Pi.add_apply, Pi.sub_apply]
  ring

variable (ι) in
/-- Evolution residuals are in units of the quantum. Remaps have zero forcing. -/
def StageAdmitted (stage : Stage ι) : Prop :=
  RowStochastic stage.matrix ∧
    match stage with
    | .evolution _ s r => 0 ≤ s ∧ ∀ i, |r i| ≤ 1 / 2
    | .remap _ => True

def duration : Stage ι → ℝ
  | .evolution _ s _ => s
  | .remap _ => 0

def elapsed (history : List (Stage ι)) : ℝ := (history.map duration).sum

private def forcing (rho : ℝ) : Stage ι → (ι → ℝ)
  | .evolution _ s r => fun i => -(s * rho) * r i
  | .remap _ => 0

/-- The row after the stage is the pullback through its suffix. Remap variance
is included without a duration factor. -/
def sumVariance (rho : ℝ) : List (Stage ι) → (ι → ℝ) → (ι → ℝ) → ℝ
  | [], _, _ => 0
  | stage :: later, W, terminal =>
    adjoint later terminal ⬝ᵥ rowVariance stage.matrix W +
      sumVariance rho later (stage.advance rho W) terminal

theorem vecMul_nonneg {M : Matrix ι ι ℝ} {μ : ι → ℝ}
    (stochastic : RowStochastic M) (positive : ∀ i, 0 ≤ μ i) (j : ι) :
    0 ≤ (μ ᵥ* M) j := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (positive i) (stochastic.1 i j)

theorem vecMul_mass_eq {M : Matrix ι ι ℝ} (μ : ι → ℝ) (stochastic : RowStochastic M) :
    (∑ j, (μ ᵥ* M) j) = ∑ i, μ i := by
  change (∑ j, ∑ i, μ i * M i j) = _
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, stochastic.2, mul_one]

theorem adjoint_nonneg (history : List (Stage ι)) {μ : ι → ℝ}
    (stochastic : ∀ stage ∈ history, RowStochastic stage.matrix) (positive : ∀ i, 0 ≤ μ i) :
    ∀ i, 0 ≤ adjoint history μ i := by
  induction history with
  | nil => exact positive
  | cons stage later ih =>
    exact vecMul_nonneg (stochastic stage (List.mem_cons_self ..))
      (ih fun next inside => stochastic next (List.mem_cons_of_mem stage inside))

theorem adjoint_mass_eq (history : List (Stage ι)) (μ : ι → ℝ)
    (stochastic : ∀ stage ∈ history, RowStochastic stage.matrix) :
    (∑ j, adjoint history μ j) = ∑ i, μ i := by
  induction history with
  | nil => rfl
  | cons stage later ih =>
    rw [adjoint, vecMul_mass_eq _ (stochastic stage (List.mem_cons_self ..))]
    exact ih fun next inside => stochastic next (List.mem_cons_of_mem stage inside)

private theorem abs_vecMul_le {M : Matrix ι ι ℝ} {w μ : ι → ℝ}
    (stochastic : RowStochastic M) (dominated : ∀ i, |w i| ≤ μ i) (j : ι) :
    |(w ᵥ* M) j| ≤ (μ ᵥ* M) j := by
  change |∑ i, w i * M i j| ≤ ∑ i, μ i * M i j
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (stochastic.1 i j)]
  exact mul_le_mul_of_nonneg_right (dominated i) (stochastic.1 i j)

theorem abs_adjoint_le (history : List (Stage ι)) (w : ι → ℝ)
    (stochastic : ∀ stage ∈ history, RowStochastic stage.matrix) (i : ι) :
    |adjoint history w i| ≤ adjoint history (fun j => |w j|) i := by
  induction history generalizing i with
  | nil => exact le_rfl
  | cons stage later ih =>
    exact abs_vecMul_le (stochastic stage (List.mem_cons_self ..))
      (ih fun next inside => stochastic next (List.mem_cons_of_mem stage inside)) i

private theorem abs_mulVec_le {M : Matrix ι ι ℝ} {W : ι → ℝ} {bound : ℝ}
    (stochastic : RowStochastic M) (bounded : ∀ i, |W i| ≤ bound) (i : ι) :
    |(M *ᵥ W) i| ≤ bound := by
  change |∑ j, M i j * W j| ≤ bound
  calc
    _ ≤ ∑ j, |M i j * W j| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ j, M i j * bound := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (stochastic.1 i j)]
      exact mul_le_mul_of_nonneg_left (bounded j) (stochastic.1 i j)
    _ = bound := by rw [← Finset.sum_mul, stochastic.2 i, one_mul]

private theorem duration_nonneg {stage : Stage ι} (admitted : StageAdmitted ι stage) :
    0 ≤ duration stage := by
  cases stage with
  | evolution _ _ _ => exact admitted.2.1
  | remap _ => exact le_rfl

theorem elapsed_nonneg (history : List (Stage ι))
    (admitted : ∀ stage ∈ history, StageAdmitted ι stage) :
    0 ≤ elapsed history := by
  induction history with
  | nil => exact le_rfl
  | cons stage later ih =>
    exact add_nonneg (duration_nonneg (admitted stage (List.mem_cons_self ..)))
      (ih fun next inside => admitted next (List.mem_cons_of_mem stage inside))

private theorem advance_eq (stage : Stage ι) (rho : ℝ) (W : ι → ℝ) :
    stage.advance rho W = stage.matrix *ᵥ W + forcing rho stage := by
  cases stage with
  | evolution _ _ _ =>
    ext i
    simp [Stage.advance, Stage.matrix, forcing, sub_eq_add_neg]
  | remap _ => simp [Stage.advance, Stage.matrix, forcing]

private theorem forcing_bound {rho : ℝ} (rho_nonneg : 0 ≤ rho) {stage : Stage ι}
    (admitted : StageAdmitted ι stage) (i : ι) :
    |forcing rho stage i| ≤ rho * duration stage / 2 := by
  cases stage with
  | evolution P s r =>
    change |-(s * rho) * r i| ≤ rho * s / 2
    rw [abs_mul, abs_neg, abs_of_nonneg (mul_nonneg admitted.2.1 rho_nonneg)]
    calc
      _ ≤ (s * rho) * (1 / 2) :=
        mul_le_mul_of_nonneg_left (admitted.2.2 i) (mul_nonneg admitted.2.1 rho_nonneg)
      _ = _ := by ring
  | remap M => simp [forcing, duration]

private theorem advance_bound {rho t : ℝ} (rho_nonneg : 0 ≤ rho) {stage : Stage ι}
    (admitted : StageAdmitted ι stage) {W : ι → ℝ} (bounded : ∀ i, |W i| ≤ rho * t / 2)
    (i : ι) :
    |stage.advance rho W i| ≤ rho * (t + duration stage) / 2 := by
  rw [advance_eq]
  change |(stage.matrix *ᵥ W) i + forcing rho stage i| ≤ _
  calc
    _ ≤ |(stage.matrix *ᵥ W) i| + |forcing rho stage i| := abs_add_le ..
    _ ≤ rho * t / 2 + rho * duration stage / 2 :=
      add_le_add (abs_mulVec_le admitted.1 bounded i) (forcing_bound rho_nonneg admitted i)
    _ = _ := by ring

private theorem forcing_work_bound {rho t : ℝ} (rho_nonneg : 0 ≤ rho) {stage : Stage ι}
    (admitted : StageAdmitted ι stage) {W : ι → ℝ} (bounded : ∀ i, |W i| ≤ rho * t / 2)
    (i : ι) :
    2 * forcing rho stage i * (stage.matrix *ᵥ W) i + (forcing rho stage i) ^ 2 ≤
      rho ^ 2 * ((t + duration stage) ^ 2 - t ^ 2) / 4 := by
  let f := forcing rho stage i
  let a := (stage.matrix *ᵥ W) i
  have f_bound : |f| ≤ rho * duration stage / 2 := forcing_bound rho_nonneg admitted i
  have a_bound : |a| ≤ rho * t / 2 := abs_mulVec_le admitted.1 bounded i
  have cross : f * a ≤ (rho * duration stage / 2) * (rho * t / 2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul f_bound a_bound (abs_nonneg _) ((abs_nonneg f).trans f_bound)
  have energy := pow_le_pow_left₀ (abs_nonneg f) f_bound 2
  rw [sq_abs] at energy
  change 2 * f * a + f ^ 2 ≤ _
  calc
    _ ≤ 2 * (rho * duration stage / 2) * (rho * t / 2) +
        (rho * duration stage / 2) ^ 2 := by linarith only [cross, energy]
    _ = _ := by ring

/-- Generalize the budget to an elapsed offset so its forcing costs telescope. -/
private theorem sumVariance_le_from (rho t : ℝ) (rho_nonneg : 0 ≤ rho)
    (history : List (Stage ι)) (W μ : ι → ℝ)
    (bounded : ∀ i, |W i| ≤ rho * t / 2) (positive : ∀ i, 0 ≤ μ i)
    (admitted : ∀ stage ∈ history, StageAdmitted ι stage) :
    sumVariance rho history W μ + μ ⬝ᵥ square (replay rho history W) ≤
      adjoint history μ ⬝ᵥ square W + (∑ i, μ i) * rho ^ 2 * ((t + elapsed history) ^ 2 - t ^ 2) / 4 := by
  induction history generalizing t W with
  | nil => simp [sumVariance, replay, adjoint, elapsed]
  | cons stage later ih =>
    have current := admitted stage (List.mem_cons_self ..)
    have tail (next : Stage ι) (inside : next ∈ later) : StageAdmitted ι next :=
      admitted next (List.mem_cons_of_mem stage inside)
    let nextRow := adjoint later μ
    have nextPositive : ∀ i, 0 ≤ nextRow i :=
      adjoint_nonneg later (fun st inside => (tail st inside).1) positive
    have nextMass : (∑ i, nextRow i) = ∑ i, μ i :=
      adjoint_mass_eq later μ (fun st inside => (tail st inside).1)
    let work : ι → ℝ := fun i => 2 * forcing rho stage i * (stage.matrix *ᵥ W) i +
      (forcing rho stage i) ^ 2
    let cost := rho ^ 2 * ((t + duration stage) ^ 2 - t ^ 2) / 4
    have work_le : nextRow ⬝ᵥ work ≤ (∑ i, μ i) * cost := by
      calc
        _ ≤ ∑ i, nextRow i * cost := Finset.sum_le_sum
          (fun i _ => mul_le_mul_of_nonneg_left (forcing_work_bound rho_nonneg current bounded i)
            (nextPositive i))
        _ = _ := by rw [← Finset.sum_mul, nextMass]
    have step :
        nextRow ⬝ᵥ square (stage.advance rho W) - (nextRow ᵥ* stage.matrix) ⬝ᵥ square W +
          nextRow ⬝ᵥ rowVariance stage.matrix W = nextRow ⬝ᵥ work := by
      rw [advance_eq]
      exact stage_square_identity stage.matrix W (forcing rho stage) nextRow
    have tail_le := ih (t + duration stage) (stage.advance rho W)
      (advance_bound rho_nonneg current bounded) tail
    simp only [sumVariance, replay, adjoint] at ⊢
    calc
      _ ≤ (nextRow ᵥ* stage.matrix) ⬝ᵥ square W + (∑ i, μ i) * cost +
          (∑ i, μ i) * rho ^ 2 *
            ((t + duration stage + elapsed later) ^ 2 - (t + duration stage) ^ 2) / 4 := by
        change sumVariance rho later (stage.advance rho W) μ +
          μ ⬝ᵥ square (replay rho later (stage.advance rho W)) ≤
          nextRow ⬝ᵥ square (stage.advance rho W) + _ at tail_le
        change nextRow ⬝ᵥ rowVariance stage.matrix W +
          sumVariance rho later (stage.advance rho W) μ +
          μ ⬝ᵥ square (replay rho later (stage.advance rho W)) ≤ _
        linarith only [tail_le, step, work_le]
      _ = _ := by
        change _ = (nextRow ᵥ* stage.matrix) ⬝ᵥ square W +
          (∑ i, μ i) * rho ^ 2 * ((t + elapsed (stage :: later)) ^ 2 - t ^ 2) / 4
        simp only [cost, elapsed, List.map_cons, List.sum_cons]
        ring

/-- The terminal square and every evolution and remap variance share one budget. -/
theorem transported_square_budget (rho : ℝ) (rho_nonneg : 0 ≤ rho)
    (history : List (Stage ι)) (terminal : ι → ℝ) (positive : ∀ i, 0 ≤ terminal i)
    (admitted : ∀ stage ∈ history, StageAdmitted ι stage) :
    sumVariance rho history 0 terminal + terminal ⬝ᵥ square (replay rho history 0) ≤
      (∑ i, terminal i) * rho ^ 2 * (elapsed history) ^ 2 / 4 := by
  have bounded : ∀ i : ι, |(0 : ι → ℝ) i| ≤ rho * 0 / 2 := by simp
  have square_zero : square (0 : ι → ℝ) = 0 := by
    funext i
    simp [square]
  simpa [square_zero] using
    sumVariance_le_from rho 0 rho_nonneg history 0 terminal bounded positive admitted

end
end Navier.PairedSquareBudget.TransportedSquare

/-- info: 'Navier.PairedSquareBudget.TransportedSquare.rowVariance_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSquareBudget.TransportedSquare.rowVariance_eq_sum

/-- info: 'Navier.PairedSquareBudget.TransportedSquare.stage_square_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSquareBudget.TransportedSquare.stage_square_identity

/-- info: 'Navier.PairedSquareBudget.TransportedSquare.transported_square_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSquareBudget.TransportedSquare.transported_square_budget
