import Navier.Semantics.RadauReserveTail
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation

/-! The scalar reserve-tail benchmark at macro length `1/8`, with exact rational arithmetic.
The six history entries are the current left/right endpoints followed by the two
previous pairs. The six stage rows are coarse, first fine, and second fine, each
in its local tableau order. A step uses one pre-solve proposal for all six rows. -/

open Matrix
open scoped BigOperators

namespace Navier.Semantics.RadauReserveTail.Benchmark

set_option autoImplicit false

abbrev Vec := Fin 6 → ℚ
abbrev Mat := Matrix (Fin 6) (Fin 6) ℚ

def step : ℚ := 1 / 8

def offsets : Vec := ![1 / 3, 1, 1 / 6, 1 / 2, 2 / 3, 1]

def weights : Vec := ![3 / 4, 1 / 4, 3 / 8, 1 / 8, 3 / 8, 1 / 8]

/-- The three Lagrange weights at the current and previous two macro endpoints. -/
def lagrange (t : ℚ) : Fin 3 → ℚ :=
  ![(t + 1) * (t + 2) / 2, -t * (t + 2), t * (t + 1) / 2]

/-- All six inputs come from the opposite side's common-endpoint history. -/
def incomingMap : Mat := Matrix.of fun i j =>
  if (j.val % 2 = 1) ↔ (i.val < 2) then
    lagrange (offsets i) ⟨j.val / 2, by have := j.isLt; omega⟩
  else 0

def localTableau : Matrix (Fin 2) (Fin 2) ℚ :=
  !![5 / 12, -1 / 12; 3 / 4, 1 / 4]

/-- The lower fine block adds the accepted first-fine endpoint before taking
the second half-step. The two fine inputs in that block remain frozen. -/
def macroTableau : Mat :=
  let a := localTableau
  !![a 0 0, a 0 1, 0, 0, 0, 0;
    a 1 0, a 1 1, 0, 0, 0, 0;
    0, 0, a 0 0 / 2, a 0 1 / 2, 0, 0;
    0, 0, a 1 0 / 2, a 1 1 / 2, 0, 0;
    0, 0, a 1 0 / 2, a 1 1 / 2, a 0 0 / 2, a 0 1 / 2;
    0, 0, a 1 0 / 2, a 1 1 / 2, a 1 0 / 2, a 1 1 / 2]

def initialStageMap : Mat :=
  Matrix.of fun i j => if j = (if i.val < 2 then 0 else 1) then 1 else 0

/-- Exact stage coefficients, verified against the original tableau below. -/
def outgoingMap : Mat := Matrix.of ![
  ![(104 / 113), (50 / 1017), 0, (-23 / 2034), 0, (2 / 1017)],
  ![(88 / 113), (49 / 226), 0, (-35 / 226), 0, (11 / 226)],
  ![(457 / 20016), (400 / 417), (-31 / 10008), 0, (13 / 20016), 0],
  ![(559 / 6672), (368 / 417), (-39 / 1112), 0, (67 / 6672), 0],
  ![(21203 / 173889), (147200 / 173889), (-11132 / 173889), 0, (6547 / 347778), 0],
  ![(75337 / 347778), (135424 / 173889), (-17905 / 115926), 0, (16843 / 347778), 0]]

def transition : Mat :=
  Matrix.of ![outgoingMap 1, outgoingMap 5, ![1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0]]

def incoming (x : Vec) : Vec := incomingMap *ᵥ x
def outgoing (x : Vec) : Vec := outgoingMap *ᵥ x

private theorem outgoingMap_equations :
    outgoingMap = initialStageMap + step • (macroTableau * (incomingMap - (2 : ℚ) • outgoingMap)) := by
  apply Matrix.ext
  decide +kernel

/-- The six implicit Radau stage equations for `z' = -2*z + v` and `u = z`.
The lower part of `macroTableau` implements the two sequential fine solves. -/
theorem outgoing_equations (x : Vec) :
    outgoing x = initialStageMap *ᵥ x + step • (macroTableau *ᵥ (incoming x - (2 : ℚ) • outgoing x)) := by
  have equations := congrArg (fun A : Mat => A *ᵥ x) outgoingMap_equations
  simpa only [add_mulVec, smul_mulVec, ← mulVec_mulVec, sub_mulVec, incoming, outgoing]
    using equations

private def stageOperator : Mat := 1 + (2 * step) • macroTableau

private def stageInverse : Mat := Matrix.of ![
  ![102 / 113, 2 / 113, 0, 0, 0, 0],
  ![-18 / 113, 106 / 113, 0, 0, 0, 0],
  ![0, 0, 132 / 139, 4 / 417, 0, 0],
  ![0, 0, -12 / 139, 404 / 417, 0, 0],
  ![0, 0, -1600 / 19321, -5200 / 173889, 132 / 139, 4 / 417],
  ![0, 0, -1472 / 19321, -4784 / 173889, -12 / 139, 404 / 417]]

private theorem stage_left_inverse : stageInverse * stageOperator = 1 := by
  apply Matrix.ext
  decide +kernel

/-- For the specified fixed tableau and step, the six stage equations uniquely
determine the actual outgoing stages for every starting history. -/
theorem outgoing_unique (x stages : Vec)
    (solved : stages =
      initialStageMap *ᵥ x + step • (macroTableau *ᵥ (incoming x - (2 : ℚ) • stages))) :
    stages = outgoing x := by
  have move_terms (u : Vec)
      (rows : u = initialStageMap *ᵥ x + step • (macroTableau *ᵥ (incoming x - (2 : ℚ) • u))) :
      stageOperator *ᵥ u = initialStageMap *ᵥ x + step • (macroTableau *ᵥ incoming x) := by
    have rearranged :
        u = initialStageMap *ᵥ x + step • (macroTableau *ᵥ incoming x) -
          (2 * step) • (macroTableau *ᵥ u) := by
      simpa only [mulVec_sub, mulVec_smul, smul_sub, smul_smul, add_sub_assoc, mul_comm step 2]
        using rows
    simpa only [stageOperator, add_mulVec, one_mulVec, smul_mulVec] using
      (eq_sub_iff_add_eq.mp rearranged)
  have same := (move_terms stages solved).trans (move_terms (outgoing x) (outgoing_equations x)).symm
  simpa only [mulVec_mulVec, stage_left_inverse, one_mulVec] using
    (congrArg (fun u : Vec => stageInverse *ᵥ u) same)

/-- Taylor startup from `x₀ = (1, 0)`, with the undelayed generator. -/
def startupPair (t : ℚ) : Fin 2 → ℚ :=
  let generator : Matrix (Fin 2) (Fin 2) ℚ := !![-2, 1; 1, -2]
  (1 + t • generator + (t ^ 2 / 2) • (generator * generator)) *ᵥ ![1, 0]

def startup : Vec :=
  let now := startupPair 0
  let previous := startupPair (-step)
  let earlier := startupPair (-2 * step)
  ![now 0, now 1, previous 0, previous 1, earlier 0, earlier 1]

def quad (A : Mat) (x : Vec) : ℚ := x ⬝ᵥ (A *ᵥ x)

theorem quad_pull (A B : Mat) (x : Vec) :
    quad (Bᵀ * A * B) x = quad A (B *ᵥ x) := by
  unfold quad
  rw [mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec]

theorem quad_diagonal (d : Vec) (x : Vec) :
    quad (diagonal d) x = ∑ i, d i * (x i) ^ 2 := by
  simp only [quad, mulVec_diagonal, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem stage_energy_nonneg (x : Vec) : 0 ≤ ∑ i, weights i * (x i) ^ 2 := by
  have nonneg : ∀ i, 0 ≤ weights i := by decide +kernel
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (nonneg i) (sq_nonneg _))

/-- The proposal and deposit use the original physical Radau weights, with
the factor `step` converting normalized weights to physical work. -/
def source : Source Vec ℚ where
  next := fun x => transition *ᵥ x
  reserve := fun x => step * ∑ i, weights i * (incoming x i) ^ 2
  deposit := fun x => step * ∑ i, weights i * (outgoing x i) ^ 2
  reserve_nonneg := fun _ => mul_nonneg (by decide +kernel) (stage_energy_nonneg _)
  deposit_nonneg := fun _ => mul_nonneg (by decide +kernel) (stage_energy_nonneg _)

def opening : ℚ := 11261371 / 113246208

theorem startup_reservation : source.reserve startup = opening := by
  decide +kernel

theorem startup_work : source.work startup = -1042746473400381779 / 6477702565795026960384 := by
  decide +kernel

theorem startup_work_negative : source.work startup < 0 := by
  rw [startup_work]
  decide +kernel

end Navier.Semantics.RadauReserveTail.Benchmark
