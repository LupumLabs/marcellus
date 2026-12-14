import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Invariant forms at scalar contacts and a counterexample to pointwise band tests. -/

namespace Max.PeriodicStepMetric

set_option autoImplicit false

open Matrix

variable {K : Type*} [Field K] [CharZero K]

/-- The symmetric form obtained from the trace-free part of a two-dimensional return. -/
def centeredForm (F : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![-F 1 0, (F 0 0 - F 1 1) / 2; (F 0 0 - F 1 1) / 2, F 0 1]

theorem centeredForm_det (F : Matrix (Fin 2) (Fin 2) K) :
    (centeredForm F).det = F.det - (F.trace / 2) ^ 2 := by
  simp [centeredForm, Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

private theorem centeredForm_transport (F : Matrix (Fin 2) (Fin 2) K) :
    Fᵀ * centeredForm F * F = F.det • centeredForm F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [centeredForm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

private theorem scalar_of_centeredForm_eq_zero {F : Matrix (Fin 2) (Fin 2) K}
    (h : centeredForm F = 0) : F = F 0 0 • (1 : Matrix (Fin 2) (Fin 2) K) := by
  have h01 : F 0 1 = 0 := by simpa [centeredForm] using congrFun₂ h 1 1
  have h10 : F 1 0 = 0 := by simpa [centeredForm] using congrFun₂ h 0 0
  have h11 : F 1 1 = F 0 0 := by
    have diagonal := congrFun₂ h 0 1
    simp [centeredForm, div_eq_zero_iff, sub_eq_zero] at diagonal
    exact diagonal.symm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01, h10, h11]

/-- An exact common-factor identity gives invariant transport even at a zero of the factor. -/
theorem deflatedForm_transport {F Q : Matrix (Fin 2) (Fin 2) K} {q : K}
    (det_one : F.det = 1) (factor : q • Q = centeredForm F) : Fᵀ * Q * F = Q := by
  by_cases zero : q = 0
  · have scalar := scalar_of_centeredForm_eq_zero (by simpa [zero] using factor.symm)
    have square : (F 0 0) ^ 2 = 1 := by
      simpa [det_one, Matrix.det_smul] using (congrArg Matrix.det scalar).symm
    calc
      Fᵀ * Q * F = (F 0 0 • (1 : Matrix (Fin 2) (Fin 2) K)) * Q * (F 0 0 • 1) :=
        congrArg₂ (fun left right => left * Q * right)
          (by simpa using congrArg Matrix.transpose scalar) scalar
      _ = (F 0 0) ^ 2 • Q := by simp [smul_smul, pow_two]
      _ = Q := by simp [square]
  · have transport := centeredForm_transport F
    rw [← factor, det_one, one_smul, Matrix.mul_smul, Matrix.smul_mul] at transport
    ext i j
    exact (mul_left_cancel₀ zero) (congrFun₂ transport i j)

/-- Squared physical norm in orthonormal modal coordinates. -/
def squaredSize (x : Fin 2 → K) : K := x 0 ^ 2 + x 1 ^ 2

private def quadratic (Q : Matrix (Fin 2) (Fin 2) K) (x : Fin 2 → K) : K :=
  x ⬝ᵥ Q *ᵥ x

omit [CharZero K] in
private theorem quadratic_id (x : Fin 2 → K) :
    quadratic 1 x = squaredSize x := by
  simp [quadratic, squaredSize, dotProduct, Fin.sum_univ_two, pow_two]

omit [CharZero K] in
private theorem quadratic_powers {F Q : Matrix (Fin 2) (Fin 2) K} (preserved : Fᵀ * Q * F = Q)
    (n : ℕ) (x : Fin 2 → K) : quadratic Q (F ^ n *ᵥ x) = quadratic Q x := by
  have step (z : Fin 2 → K) : quadratic Q (F *ᵥ z) = quadratic Q z := calc
    _ = quadratic (Fᵀ * Q * F) z := by
      unfold quadratic
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec]
      exact dotProduct_comm _ _
    _ = _ := by rw [preserved]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← mulVec_mulVec, step, ih]

theorem scalar_power_size {F : Matrix (Fin 2) (Fin 2) K} {a : K}
    (det_one : F.det = 1) (scalar : F = a • 1) (n : ℕ) (x : Fin 2 → K) :
    squaredSize (F ^ n *ᵥ x) = squaredSize x := by
  have factor : (0 : K) • (1 : Matrix (Fin 2) (Fin 2) K) = centeredForm F := by
    rw [scalar]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [centeredForm]
  simpa only [quadratic_id] using quadratic_powers (deflatedForm_transport det_one factor) n x

variable [LinearOrder K] [IsStrictOrderedRing K]

omit [CharZero K] in
private theorem trace_scaled_bounds (a b c : K) (nonnegative : 0 ≤ a * c - b ^ 2)
    (x : Fin 2 → K) :
    let Q : Matrix (Fin 2) (Fin 2) K := !![a, b; b, c]
    Q.det * squaredSize x ≤ Q.trace * quadratic Q x ∧
      Q.trace * quadratic Q x ≤ Q.trace ^ 2 * squaredSize x := by
  simp only [Matrix.det_fin_two_of, Matrix.trace_fin_two_of, quadratic, squaredSize, mulVec,
    dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one]
  constructor
  · have squares := add_nonneg (sq_nonneg (a * x 0 + b * x 1)) (sq_nonneg (b * x 0 + c * x 1))
    linarith only [squares]
  · have squares := add_nonneg (sq_nonneg (c * x 0 - b * x 1)) (sq_nonneg (a * x 1 - b * x 0))
    have floor := mul_nonneg nonnegative (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))
    linarith only [squares, floor]

/-- A bound on the trace squared of the centered form relative to its determinant
controls all powers at an elliptic parameter. -/
theorem elliptic_power_bound (F : Matrix (Fin 2) (Fin 2) K) (det_one : F.det = 1)
    (elliptic : 0 < (centeredForm F).det) {gain : K}
    (condition : (centeredForm F).trace ^ 2 ≤ gain * (centeredForm F).det)
    (n : ℕ) (x : Fin 2 → K) : squaredSize (F ^ n *ᵥ x) ≤ gain * squaredSize x := by
  let Q := centeredForm F
  have nonnegative : 0 ≤ -F 1 0 * F 0 1 - ((F 0 0 - F 1 1) / 2) ^ 2 := by
    simpa only [centeredForm, Matrix.det_fin_two_of, pow_two] using elliptic.le
  have compare (z : Fin 2 → K) : Q.det * squaredSize z ≤ Q.trace * quadratic Q z ∧
      Q.trace * quadratic Q z ≤ Q.trace ^ 2 * squaredSize z :=
    trace_scaled_bounds _ _ _ nonnegative z
  have invariant : Fᵀ * Q * F = Q :=
    deflatedForm_transport det_one (one_smul K Q)
  have energy_nonnegative : 0 ≤ squaredSize x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ elliptic
  calc
    Q.det * squaredSize (F ^ n *ᵥ x) ≤ Q.trace * quadratic Q (F ^ n *ᵥ x) := (compare _).1
    _ = Q.trace * quadratic Q x := by rw [quadratic_powers invariant n x]
    _ ≤ Q.trace ^ 2 * squaredSize x := (compare x).2
    _ ≤ (gain * Q.det) * squaredSize x := mul_le_mul_of_nonneg_right condition energy_nonnegative
    _ = Q.det * (gain * squaredSize x) := by ring

end Max.PeriodicStepMetric

/-- info: 'Max.PeriodicStepMetric.deflatedForm_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PeriodicStepMetric.deflatedForm_transport
