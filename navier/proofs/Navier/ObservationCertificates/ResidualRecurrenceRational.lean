import Navier.ObservationCertificates.ResidualRecurrence
import Navier.ObservationCertificates.ResidualRecurrenceScale
import Navier.ObservationCertificates.ResidualRecurrenceCompanion

/-! The explicit rational recurrence construction interpreted on its original real path law.
No smallness or potential-solve premise is imposed on the recurrence input. -/

namespace Navier.ObservationCertificates.ResidualRecurrence

open Matrix ProjectedRate ResidualMemory
open scoped BigOperators

noncomputable section

namespace Rational

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def vec (v : ι → ℚ) (i : ι) : ℝ := v i

def matrix (M : Matrix ι ι ℚ) : Matrix ι ι ℝ := fun i j => M i j

def realBlock (B : Block ι ℚ) : Block ι ℝ := ⟨matrix B.M, vec B.x, vec B.y, B.ε⟩

omit [DecidableEq ι] in
theorem dot (v w : ι → ℚ) : vec v ⬝ᵥ vec w = (v ⬝ᵥ w : ℚ) := by
  simp [dotProduct, vec]

omit [DecidableEq ι] in
theorem action (M : Matrix ι ι ℚ) (v : ι → ℚ) : matrix M *ᵥ vec v = vec (M *ᵥ v) := by
  funext i
  exact dot (M i) v

omit [DecidableEq ι] in
theorem row_action (M : Matrix ι ι ℚ) (v : ι → ℚ) : vec v ᵥ* matrix M = vec (v ᵥ* M) := by
  funext j
  exact dot v (fun i => M i j)

omit [DecidableEq ι] [Fintype ι] in
theorem real_Z (B : Block ι ℚ) : (realBlock B).Z = matrix B.Z := by
  ext i j
  simp [Block.Z, realBlock, matrix]

omit [Fintype ι] in
theorem real_N (B : Block ι ℚ) : (realBlock B).N = matrix B.N := by
  ext i j
  simp [Block.N, real_Z, matrix, Matrix.one_apply]
  split <;> simp

theorem real_beta (B : Block ι ℚ) : (realBlock B).beta = vec B.beta := by
  rw [Block.beta, real_N]
  exact row_action B.N B.x

theorem real_p (B : Block ι ℚ) : (realBlock B).p = vec B.p := by
  rw [Block.p, real_beta, real_N, row_action]
  funext j
  simp [Block.p, vec]

theorem real_alpha (B : Block ι ℚ) : (realBlock B).alpha = (B.alpha : ℝ) := by
  rw [Block.alpha, real_N, Block.alpha, dotProduct_add, dotProduct_add, dotProduct_mulVec, dotProduct_mulVec]
  change (B.ε : ℝ) * (vec B.x ⬝ᵥ vec B.y + (vec B.x ᵥ* matrix B.N) ⬝ᵥ vec B.y) = _
  rw [row_action, dot, dot]
  push_cast
  rfl

theorem real_T (B : Block ι ℚ) : (realBlock B).T = matrix B.T := by
  ext i j
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp only [Block.T, real_p, real_alpha, real_Z, vec, matrix, Rat.cast_mul, Rat.cast_zero] <;> rfl

theorem real_solve (B : Block ι ℚ) {g : ι → ℚ} (solved : B.Solves g) :
    (realBlock B).Solves (vec g) := by
  rw [Block.Solves, real_N, action, show B.N *ᵥ g = B.ε • B.y from solved]
  funext i
  simp [realBlock, vec]

omit [DecidableEq ι] in
theorem iterate_action (M : Matrix ι ι ℚ) (y : ι → ℚ) (j : ℕ) :
    ((matrix M).mulVec^[j]) (vec y) = vec ((M.mulVec^[j]) y) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, action]

theorem real_primal (B : Block ι ℚ) (g : ι → ℚ) : (realBlock B).primal (vec g) = vec (B.primal g) := by
  rw [Block.primal, real_p, real_alpha, dot]
  funext i
  rcases i with i | i | i <;> simp [Block.primal, pack, vec, realBlock]

theorem real_dual (B : Block ι ℚ) : (realBlock B).dual = vec B.dual := by
  rw [Block.dual, real_beta, real_alpha]
  change pack 1 _ (1 + (B.ε : ℝ) * (B.alpha : ℝ) - (B.ε : ℝ)^2 * (vec B.beta ⬝ᵥ vec B.y)) = _
  rw [dot]
  funext i
  rcases i with i | i | i <;> simp [Block.dual, pack, vec, realBlock]

theorem real_shifted (B : Block ι ℚ) (g : ι → ℚ) : (realBlock B).shifted (vec g) = vec (B.shifted g) := by
  rw [Block.shifted, real_p, real_alpha, dot]
  funext i
  rcases i with i | i | i <;> simp [Block.shifted, pack, vec, realBlock]

/-- The two explicitly rational potential vectors solve the forward and backward equations
for the same readout, and their actual stationary threshold is zero. -/
theorem paired_contact (B : Block ι ℚ) {g : ι → ℚ} (solved : B.Solves g)
    (small : Lift.Small (realBlock B).T) :
    let K := (realBlock B).law small
    let w := Lift.Q (vec (B.primal g))
    let v := Lift.Q (vec B.dual)
    K.IsPoissonWitness (Block.residual ι) w ∧
      (Lift.adjoint (realBlock B).T small).backward.IsPoissonWitness (Block.residual ι) v ∧
      pairing K v (ResidualMemory.action K w) = 0 := by
  dsimp only
  rw [← real_primal, ← real_dual]
  exact ⟨(realBlock B).source_primal (real_solve B solved) small, (realBlock B).source_dual small,
    (realBlock B).source_threshold (real_solve B solved) small⟩

/-- The reported budget is a finite rational number calculated on the original rational
potentials and uniform weights. -/
def budget (B : Block ι ℚ) (g : ι → ℚ) : ℚ :=
  ((B.primal g ⬝ᵥ B.primal g) - (B.shifted g ⬝ᵥ B.shifted g)) / (Fintype.card (Coord ι) : ℚ)

theorem rate_eq_budget (B : Block ι ℚ) {g : ι → ℚ} (solved : B.Solves g) (small : Lift.Small (realBlock B).T) :
    ((realBlock B).law small).varianceRate (Lift.Q (vec (B.primal g))) = (budget B g : ℝ) := by
  rw [← real_primal, StationaryKernel.varianceRate_eq]
  simp only [pow_two]
  let K := (realBlock B).law small
  let w := Lift.Q ((realBlock B).primal (vec g))
  change pairing K w w - pairing K (ResidualMemory.action K w) (ResidualMemory.action K w) = _
  dsimp only [K, w, Block.law]
  rw [Lift.action_Q, (realBlock B).action_primal (real_solve B solved), real_primal, real_shifted,
    Lift.pairing_Q, Lift.pairing_Q, dot, dot]
  simp only [budget, Lift.gramScale, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast]
  ring

/-- Every individual transition entry has the rational, doubled-state formula. -/
theorem transition (B : Block ι ℚ) (small : Lift.Small (realBlock B).T) (s t : Bool × Coord ι) :
    ((realBlock B).law small).transition s t =
      (((Fintype.card (Coord ι) : ℚ)⁻¹ / 2 +
        (if s.1 = t.1 then B.T s.2 t.2 else -B.T s.2 t.2) / 2 : ℚ) : ℝ) := by
  change Lift.entry (realBlock B).T s t = _
  rw [Lift.entry, real_T]
  by_cases h : s.1 = t.1 <;> simp [h, Lift.mass, Lift.gramScale, matrix]

/-- All data of the block come from rational inputs, including its forward and backward
potentials. The resulting real stationary path budget detects every negative rational term. -/
theorem matrix_reduction (M : Matrix ι ι ℚ) (x y : ι → ℚ) :
    let B := Size.scaledBlock M x y (Size.height M x y : ℚ)
    ∃ (g : ι → ℚ) (small : Lift.Small (realBlock B).T),
      B.Solves g ∧ 0 < B.ε ∧
      ((realBlock B).law small).varianceRate (Lift.Q (vec (B.primal g))) = (budget B g : ℝ) ∧
      ((∀ n, 0 < n → normalizedVariance ((realBlock B).law small) (Block.residual ι) n ≤
        (budget B g : ℝ)) ↔
        ∀ j, 0 ≤ x ⬝ᵥ (M.mulVec^[j]) y) := by
  let B := Size.scaledBlock M x y (Size.height M x y : ℚ)
  obtain ⟨pos, entries, g, solve⟩ := Size.rational_scale_admitted M x y
  have small : Lift.Small (realBlock B).T := by
    intro i j
    rw [real_T]
    change |(B.T i j : ℝ)| ≤ (Fintype.card (Coord ι) : ℝ)⁻¹ / 2
    have h : ((|B.T i j| : ℚ) : ℝ) ≤ (((Fintype.card (Coord ι) : ℚ)⁻¹ / 2 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (entries i j)
    push_cast at h
    exact h
  have amount := rate_eq_budget B solve small
  refine ⟨g, small, solve, pos, amount, ?_⟩
  rw [← amount, ← real_primal]
  have positive : 0 < (realBlock B).ε := Rat.cast_pos.mpr pos
  rw [(realBlock B).all_horizons_iff (real_solve B solve) small positive]
  change (∀ j, 0 ≤ vec x ⬝ᵥ ((matrix M).mulVec^[j]) (vec y)) ↔ _
  simp only [iterate_action, dot, Rat.cast_nonneg]

/-- A rational scalar recurrence, specified by its original coefficients and initial
values, is weakly positive exactly when every positive horizon satisfies the constructed
finite stationary variance-rate budget. -/
theorem recurrence_reduction {q : ℕ} (c : Fin (q+1) → ℚ) (u : ℕ → ℚ)
    (recurrence : ∀ n, u (n+(q+1)) = ∑ j, c j * u (n+j.val)) :
    let M := companion c
    let x := fun i : Fin (q+1) => u i.val
    let y := Pi.single (0 : Fin (q+1)) (1 : ℚ)
    let B := Size.scaledBlock M x y (Size.height M x y : ℚ)
    ∃ (g : Fin (q+1) → ℚ) (small : Lift.Small (realBlock B).T),
      B.Solves g ∧ 0 < B.ε ∧
      ((realBlock B).law small).varianceRate (Lift.Q (vec (B.primal g))) = (budget B g : ℝ) ∧
      ((∀ n, 0 < n → normalizedVariance ((realBlock B).law small) (Block.residual (Fin (q+1))) n ≤
        (budget B g : ℝ)) ↔
        ∀ j, 0 ≤ u j) := by
  dsimp only
  simpa only [companion_realizes c u recurrence] using matrix_reduction (companion c)
    (fun i : Fin (q+1) => u i.val) (Pi.single 0 1)

end Rational

end

end Navier.ObservationCertificates.ResidualRecurrence

/-- info: 'Navier.ObservationCertificates.ResidualRecurrence.Rational.real_dual'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.ResidualRecurrence.Rational.real_dual

/-- info: 'Navier.ObservationCertificates.ResidualRecurrence.Rational.transition'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.ResidualRecurrence.Rational.transition

/-- info: 'Navier.ObservationCertificates.ResidualRecurrence.Rational.rate_eq_budget'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.ResidualRecurrence.Rational.rate_eq_budget

/-- info: 'Navier.ObservationCertificates.ResidualRecurrence.Rational.recurrence_reduction'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.ResidualRecurrence.Rational.recurrence_reduction

/-- info: 'Navier.ObservationCertificates.ResidualRecurrence.Rational.paired_contact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.ResidualRecurrence.Rational.paired_contact
