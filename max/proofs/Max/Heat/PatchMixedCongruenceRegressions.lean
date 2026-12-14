import Max.Heat.PatchMixedCongruence
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Exact two-coordinate pivot, outgoing update, and free-trace equality controls. -/

namespace Max.PatchMixedCongruenceRegressions

open Matrix Max.MixedPairing Max.PatchMixedCongruence

set_option autoImplicit false

private def coupled (k : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![0, k; k, 0]

/-- For either sign of the nonzero off-diagonal entry, this basis gives one
negative square and one positive square. Both original scalar diagonals vanish. -/
theorem coupled_pivot_signs (k : ℚ) (hk : k ≠ 0) :
    let T : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; -k, k]
    let U : Matrix (Fin 2) (Fin 2) ℚ := !![1/2, -1/(2*k); 1/2, 1/(2*k)]
    T * U = 1 ∧ Tᵀ * coupled k * T = diagonal ![-2*k^2, 2*k^2] ∧
      -2*k^2 < 0 ∧ 0 < 2*k^2 := by
  dsimp only
  refine ⟨?_, ?_, by nlinarith [sq_pos_of_ne_zero hk], by nlinarith [sq_pos_of_ne_zero hk]⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> field_simp <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [coupled, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply] <;> ring

private def coupling : Matrix (Fin 2) (Fin 1) ℚ := !![4; -2]
private def solve : Matrix (Fin 2) (Fin 1) ℚ := !![-1; 2]
private def scalar (k : ℚ) : Matrix (Fin 1) (Fin 1) ℚ := !![k]

/-- The coupled pivot's solve changes the retained scalar from 3 to 11.
Keeping the incoming value would fail the update identity. -/
theorem coupled_front_update :
    (shear (-solve))ᵀ * fromBlocks (coupled 2) coupling couplingᵀ (scalar 3) * shear (-solve) =
      fromBlocks (coupled 2) 0 0 (scalar 11) ∧
      scalar 3 ≠ scalar 3 - couplingᵀ * solve := by
  constructor
  · apply front_congruence <;> decide +kernel
  · decide +kernel

private def traceH (t : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![t-1, 0; 0, t]
private def traceB : Matrix (Fin 1) (Fin 2) ℚ := !![1, -1]
private def traceR : Matrix (Fin 2) (Fin 1) ℚ := !![1; 0]

/-- At the threshold 1/2, the diagonal coordinates are the negative and
positive coordinates of the hyperbolic pair, followed by the free null mode. -/
private def traceT : Matrix (Fin 2 ⊕ Fin 1) (Fin 1 ⊕ Fin 2) ℚ :=
  fromBlocks !![1/2; 0] !![1/2, 1; 0, 1] !![-3/8] !![5/8, 1/2]

private def traceU : Matrix (Fin 1 ⊕ Fin 2) (Fin 2 ⊕ Fin 1) ℚ :=
  fromBlocks !![5/4, -3/4] !![-1] !![3/4, -5/4; 0, 1] !![1; 0]

private def traceD : Fin 1 ⊕ Fin 2 → ℚ := Sum.elim (fun _ => -1/2) ![1/2, 0]

private theorem trace_record :
    (traceH (1/2))ᵀ = traceH (1/2) ∧ traceB * traceR = 1 ∧ traceT * traceU = 1 ∧
      traceTᵀ * saddle (traceH (1/2)) traceB * traceT = diagonal traceD ∧
      ∀ j, 0 ≤ traceD (.inr j) := by decide +kernel

/-- Replay accepts the non-strict threshold on the entire true kernel. The
nonzero feasible trace attains equality and strictly violates 49/100. -/
theorem trace_equality_and_violation :
    (∀ q, traceB *ᵥ q = 0 → 0 ≤ energy (traceH (1/2)) q) ∧
    let q : Fin 2 → ℚ := ![1, 1]
    q ≠ 0 ∧ traceB *ᵥ q = 0 ∧ energy (traceH (1/2)) q = 0 ∧
      energy (traceH (49/100)) q = -1/50 := by
  constructor
  · obtain ⟨symm, rank, inverse, record, signs⟩ := trace_record
    exact kernel_nonnegative_of_signed_congruence _ _ traceR traceT traceU traceD symm rank inverse
      record signs
  · decide +kernel

/-- The exact rational replay certifies the two-edge physical bound for all
real trace coordinates, including traces with irrational coefficients. -/
theorem trace_real_kernel_bound :
    ∀ q : Fin 2 → ℝ, (!![1, -1] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ q = 0 →
      energy (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) q ≤
        (1/2 : ℝ) * energy (1 : Matrix (Fin 2) (Fin 2) ℝ) q := by
  let cast := Rat.castHom ℝ
  obtain ⟨symm, rank, inverse, record, signs⟩ := trace_record
  have rows : traceB.map cast = !![1, -1] := by
    ext i j
    fin_cases i
    fin_cases j <;> norm_num [Matrix.map_apply, traceB, cast]
  have shifted : (traceH (1/2)).map cast = (1/2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.map_apply, traceH, cast, Matrix.one_apply, smul_eq_mul]
  rw [← rows]
  apply kernel_bound_of_signed_congruence _ _ _ _ (traceR.map cast) (traceT.map cast)
    (traceU.map cast) (fun i => cast (traceD i))
  · rw [← shifted, ← transpose_map, symm]
  · simpa only [Matrix.map_mul, Matrix.map_one _ (map_zero cast) (map_one cast)] using
      congrArg (fun A => Matrix.map A cast) rank
  · simpa only [Matrix.map_mul, Matrix.map_one _ (map_zero cast) (map_one cast)] using
      congrArg (fun A => Matrix.map A cast) inverse
  · rw [← shifted]
    simpa only [Matrix.map_mul, saddle, fromBlocks_map, transpose_map, Matrix.map_zero _ (map_zero cast),
      diagonal_map (map_zero cast)] using congrArg (fun A => Matrix.map A cast) record
  · intro j
    change 0 ≤ (traceD (.inr j) : ℝ)
    exact_mod_cast signs j

/-- One negative entry in the saddle diagonal does not certify a primal
kernel bound when the single declared row is dependent. -/
theorem deficient_constraint :
    let B : Matrix (Fin 1) (Fin 1) ℚ := 0
    let q : Fin 1 → ℚ := ![1]
    saddle (scalar (-1)) B = diagonal (Sum.elim (fun _ => -1) (fun _ => 0)) ∧
      (∀ R, B * R ≠ 1) ∧ B *ᵥ q = 0 ∧ energy (scalar (-1)) q < 0 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  intro R
  simpa only [Matrix.zero_mul] using (show (0 : Matrix (Fin 1) (Fin 1) ℚ) ≠ 1 by decide +kernel)

end Max.PatchMixedCongruenceRegressions

/-- info: 'Max.PatchMixedCongruenceRegressions.trace_equality_and_violation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Max.PatchMixedCongruenceRegressions.trace_equality_and_violation
