import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.NoncommRing

/-! # Shifted Lyapunov equations for backward Euler second moments -/

namespace Max.BackwardEulerClock

open Matrix

set_option autoImplicit false

variable {ι : Type*} [Fintype ι]

/-- The shifted Lyapunov map for the scaled generator `A = h • L`. -/
def shifted (A X : Matrix ι ι ℝ) : Matrix ι ι ℝ := X + A * X + X * Aᵀ

@[simp] theorem shifted_zero (A : Matrix ι ι ℝ) : shifted A 0 = 0 := by
  simp [shifted]

theorem shifted_add (A X Y : Matrix ι ι ℝ) : shifted A (X + Y) = shifted A X + shifted A Y := by
  unfold shifted
  noncomm_ring

theorem shifted_sub (A X Y : Matrix ι ι ℝ) : shifted A (X - Y) = shifted A X - shifted A Y := by
  unfold shifted
  noncomm_ring

theorem shifted_smul (A X : Matrix ι ι ℝ) (r : ℝ) : shifted A (r • X) = r • shifted A X := by
  simp only [shifted, smul_add, Matrix.mul_smul, Matrix.smul_mul]

theorem shifted_transpose (A X : Matrix ι ι ℝ) : shifted A Xᵀ = (shifted A X)ᵀ := by
  simp only [shifted, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose]
  abel

private theorem trace_congruence_nonneg {A : Matrix ι ι ℝ} (ha : (A + Aᵀ).PosSemidef)
    (W : Matrix ι ι ℝ) : 0 ≤ (Wᵀ * A * W).trace := by
  have nonneg := (ha.conjTranspose_mul_mul_same W).trace_nonneg
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_add, Matrix.add_mul,
    Matrix.trace_add] at nonneg
  have same : (Wᵀ * Aᵀ * W).trace = (Wᵀ * A * W).trace := calc
    _ = ((Wᵀ * A * W)ᵀ).trace := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = _ := Matrix.trace_transpose _
  rw [same] at nonneg
  linarith only [nonneg]

/-- The Frobenius pairing with `Z` is coercive, even for nonsymmetric `Z`. -/
theorem shifted_injective {A : Matrix ι ι ℝ} (ha : (A + Aᵀ).PosSemidef) :
    Function.Injective (shifted A) := by
  intro X Y same
  let Z := X - Y
  have hz : shifted A Z = 0 := by
    change shifted A (X - Y) = 0
    rw [shifted_sub, same, sub_self]
  have haT : (Aᵀ + (Aᵀ)ᵀ).PosSemidef := by simpa [add_comm] using ha
  have left : 0 ≤ (Zᵀ * (A * Z)).trace := by
    simpa only [Matrix.mul_assoc] using trace_congruence_nonneg ha Z
  have right : 0 ≤ (Zᵀ * (Z * Aᵀ)).trace := by
    rw [Matrix.trace_mul_comm]
    simpa only [Matrix.transpose_transpose] using trace_congruence_nonneg haT Zᵀ
  have size : 0 ≤ (Zᵀ * Z).trace := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self Z).trace_nonneg
  have pairing : (Zᵀ * Z).trace + (Zᵀ * (A * Z)).trace + (Zᵀ * (Z * Aᵀ)).trace = 0 := by
    simpa only [shifted, Matrix.mul_zero, Matrix.mul_add, Matrix.trace_add, Matrix.trace_zero] using
      congrArg (fun W => (Zᵀ * W).trace) hz
  have trace_zero : (Zᵀ * Z).trace = 0 := by linarith only [pairing, left, right, size]
  have zero : Z = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using trace_zero)
  exact sub_eq_zero.mp zero

/-- The incoming defect and the Euler congruence correction both enter the next solve. -/
theorem prefix_step_defect [DecidableEq ι] {A U Z C Y : Matrix ι ι ℝ}
    (clock : shifted A C = U) (euler : (1 + A) * Y * (1 + A)ᵀ = Z) :
    shifted A (C - Y) = U - Z + A * Y * Aᵀ := by
  have eq : (1 + A) * Y * (1 + Aᵀ) = Z := by simpa using euler
  rw [shifted_sub, clock, ← eq]
  unfold shifted
  noncomm_ring

/-- The shifted solve preserves positivity on symmetric inputs. -/
theorem psd_of_shifted_psd {A Z : Matrix ι ι ℝ} (hz : Z.IsHermitian)
    (ha : (A + Aᵀ).PosSemidef) (hc : (shifted A Z).PosSemidef) : Z.PosSemidef := by
  classical
  rw [hz.posSemidef_iff_eigenvalues_nonneg]
  intro i
  let v := (hz.eigenvectorBasis i).ofLp
  let μ := hz.eigenvalues i
  have he : Z *ᵥ v = μ • v := hz.mulVec_eigenvectorBasis i
  have hne : v ≠ 0 := fun hv => hz.eigenvectorBasis.toBasis.ne_zero i
    (WithLp.ofLp_injective 2 hv)
  have hvv : 0 < dotProduct v v := by simpa using Matrix.dotProduct_star_self_pos_iff.mpr hne
  have hab : 0 ≤ v ⬝ᵥ (A + Aᵀ) *ᵥ v := by simpa using ha.dotProduct_mulVec_nonneg v
  have hcc : 0 ≤ v ⬝ᵥ shifted A Z *ᵥ v := by simpa using hc.dotProduct_mulVec_nonneg v
  have ht : Zᵀ = Z := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hz.eq
  have right : v ⬝ᵥ Z *ᵥ (Aᵀ *ᵥ v) = μ * (v ⬝ᵥ Aᵀ *ᵥ v) := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, ht, he, smul_dotProduct, smul_eq_mul]
  have eq : v ⬝ᵥ shifted A Z *ᵥ v = μ * (v ⬝ᵥ v + v ⬝ᵥ (A + Aᵀ) *ᵥ v) := by
    simp only [shifted, add_mulVec, dotProduct_add, ← mulVec_mulVec, right, he, mulVec_smul,
      dotProduct_smul, smul_eq_mul]
    ring
  rw [eq] at hcc
  exact nonneg_of_mul_nonneg_left hcc (add_pos_of_pos_of_nonneg hvv hab)

/-- info: 'Max.BackwardEulerClock.shifted_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shifted_injective

/-- info: 'Max.BackwardEulerClock.psd_of_shifted_psd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms psd_of_shifted_psd

end Max.BackwardEulerClock
