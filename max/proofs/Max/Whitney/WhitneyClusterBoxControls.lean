import Max.Arithmetic.RationalBoxOrbit
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Rational box controls for the two-root cluster. -/

namespace Max.WhitneyClusterBoxControls

open Matrix Max.RationalBoxOrbit
open scoped BigOperators Matrix

set_option autoImplicit false
noncomputable section

def step (mean spread : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![mean + spread, spread, 0; spread, mean - spread, 0; 0, 0, mean]

def anchor : Fin 3 → ℚ := ![1, 0, 1]

def unitBox : Fin 3 → ℚ := ![1, 1, 1]

def scaledBox : Fin 3 → ℚ := ![2, 1, 1]

private def certificate {mean spread : ℚ} {upper : Fin 3 → ℚ}
    (nonneg : 0 ≤ spread) (diag : 1 / 4 ≤ mean - spread)
    (bounds : 0 ≤ upper) (invariant : step mean spread *ᵥ upper ≤ upper) :
    Certificate (step mean spread) upper where
  weight := 1 / 4
  weight_pos := by norm_num
  weight_lt_one := by norm_num
  upper_nonneg := bounds
  entry_nonneg i j := by fin_cases i <;> fin_cases j <;> simp [step] <;> linarith
  diagonal i := by fin_cases i <;> simp [step] <;> linarith
  upper_step := invariant

/-- Coalescing roots at fixed damping use the unit box from depth zero. -/
def coalescing (spread : ℚ) (nonneg : 0 ≤ spread) (small : spread ≤ 1 / 4) :
    Certificate (step (1 / 2) spread) unitBox := by
  apply certificate nonneg (by linarith [small])
  · intro i
    fin_cases i <;> norm_num [unitBox]
  · intro i
    fin_cases i
    all_goals norm_num [step, unitBox, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    all_goals linarith

/-- A bounded anisotropic scale also works when the damping tends to zero.
The first row of the scaled box constraint is tight. -/
def slow (gap : ℚ) (positive : 0 < gap) (small : gap ≤ 1 / 4) :
    Certificate (step (1 - gap) (2 * gap / 3)) scaledBox := by
  apply certificate (by linarith [positive]) (by linarith [small])
  · intro i
    fin_cases i <;> norm_num [scaledBox]
  · intro i
    fin_cases i <;>
      norm_num [step, scaledBox, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> linarith

theorem slow_refuses_unit_box (gap : ℚ) (positive : 0 < gap) :
    ¬ step (1 - gap) (2 * gap / 3) *ᵥ unitBox ≤ unitBox := by
  intro h
  have bound := h 0
  norm_num [step, unitBox, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at bound
  linarith only [bound, positive]

theorem anchor_unit : anchor ∈ Set.Icc 0 unitBox := by
  constructor <;> intro i <;> fin_cases i <;> norm_num [anchor, unitBox]

theorem anchor_scaled : anchor ∈ Set.Icc 0 scaledBox := by
  constructor <;> intro i <;> fin_cases i <;> norm_num [anchor, scaledBox]

/-- In the quadratic cluster algebra, the first column determines the
other column. The fixed block supplies the constant affine term. -/
def liftMatrix (x : Fin 3 → ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 0, 0, 0; 0, x 0, x 1, 0; 0, x 1, x 0 - 2 * x 1, 0; 0, 0, 0, x 2]

def roundTrip (mean spread : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  liftMatrix ![mean + spread, spread, mean]

private def linearLift : (Fin 3 → ℚ) →ₗ[ℚ] Matrix (Fin 4) (Fin 4) ℚ where
  toFun x := !![0, 0, 0, 0; 0, x 0, x 1, 0; 0, x 1, x 0 - 2 * x 1, 0; 0, 0, 0, x 2]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp
    all_goals ring
  map_smul' a x := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp
    all_goals ring

private def affineLift : (Fin 3 → ℚ) →ᵃ[ℚ] Matrix (Fin 4) (Fin 4) ℚ :=
  linearLift.toAffineMap + AffineMap.const ℚ (Fin 3 → ℚ) (liftMatrix 0)

@[simp] private theorem affineLift_apply (x : Fin 3 → ℚ) : affineLift x = liftMatrix x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [affineLift, linearLift, liftMatrix]

private theorem lift_anchor : liftMatrix anchor = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply, liftMatrix, anchor,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

/-- The checked three-dimensional recurrence represents left multiplication
of the four-dimensional return matrix in its original coordinates. -/
theorem lift_step (mean spread : ℚ) (x : Fin 3 → ℚ) :
    liftMatrix (step mean spread *ᵥ x) = roundTrip mean spread * liftMatrix x := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [step, liftMatrix, roundTrip, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]
  all_goals ring_nf
  all_goals simp

theorem roundTrip_pow (mean spread : ℚ) (n : ℕ) :
    roundTrip mean spread ^ n = liftMatrix (step mean spread ^ n *ᵥ anchor) := by
  induction n with
  | zero => simp [lift_anchor]
  | succ n ih => rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, lift_step, ih]

private theorem lift_convex (x y : Fin 3 → ℚ) (a : ℚ) :
    liftMatrix (a • x + (1 - a) • y) = a • liftMatrix x + (1 - a) • liftMatrix y := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [liftMatrix]
  all_goals ring

/-- Transfer the coordinate certificate to the physical power, retaining
the identity vertex. At anchor zero there is no prefix to replay. -/
theorem power_cover {mean spread : ℚ} {upper : Fin 3 → ℚ}
    (cert : Certificate (step mean spread) upper) (inside : anchor ∈ Set.Icc 0 upper) (n : ℕ) :
    ∃ W ∈ convexHull ℚ (liftMatrix '' corners upper),
      roundTrip mean spread ^ n = cert.weight ^ n • (1 : Matrix (Fin 4) (Fin 4) ℚ) +
        (1 - cert.weight ^ n) • W := by
  obtain ⟨tail, covered, eq⟩ := cert.retainedAnchor inside n
  refine ⟨liftMatrix tail, ?_, ?_⟩
  · have mapped := affineLift.image_convexHull (corners upper)
    simp only [affineLift_apply] at mapped
    rw [← mapped]
    exact ⟨tail, covered, rfl⟩
  · rw [roundTrip_pow, eq, lift_convex, lift_anchor]

def realMatrix : Matrix (Fin 4) (Fin 4) ℚ →+* Matrix (Fin 4) (Fin 4) ℝ :=
  (Rat.castHom ℝ).mapMatrix

private theorem realMatrix_smul (a : ℚ) (W : Matrix (Fin 4) (Fin 4) ℚ) :
    realMatrix (a • W) = (a : ℝ) • realMatrix W :=
  Matrix.map_smul' (Rat.castHom ℝ) a W (map_mul _)

/-- The same corner receipt supplies real powers for terminal comparisons.
No spectral embedding is chosen during the change of scalars. -/
theorem real_power_cover {mean spread : ℚ} {upper : Fin 3 → ℚ}
    (cert : Certificate (step mean spread) upper) (inside : anchor ∈ Set.Icc 0 upper) (n : ℕ) :
    ∃ W ∈ convexHull ℝ (realMatrix '' (liftMatrix '' corners upper)),
      realMatrix (roundTrip mean spread) ^ n =
        (cert.weight : ℝ) ^ n • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
          (1 - (cert.weight : ℝ) ^ n) • W := by
  obtain ⟨W, hW, eq⟩ := power_cover cert inside n
  refine ⟨realMatrix W, ?_, ?_⟩
  · obtain ⟨I, inst, w, vertices, nonneg, total, member, mix⟩ :=
      mem_convexHull_iff_exists_fintype.mp hW
    letI := inst
    refine mem_convexHull_of_exists_fintype (fun i => (w i : ℝ))
      (fun i => realMatrix (vertices i)) (fun i => by exact_mod_cast nonneg i)
      (by exact_mod_cast total) (fun i => ⟨vertices i, member i, rfl⟩) ?_
    rw [← mix, map_sum]
    exact Finset.sum_congr rfl fun i _ => (realMatrix_smul (w i) (vertices i)).symm
  · rw [← map_pow, eq, map_add, realMatrix_smul, realMatrix_smul, map_one,
      Rat.cast_pow, Rat.cast_sub, Rat.cast_one, Rat.cast_pow]

/-- The unit and scaled boxes contain this artificial corner. Its lift
sends a unit vector to one of squared length five. -/
theorem corner_expands :
    ![(0 : ℚ), 1, 0] ∈ corners unitBox ∧
      ![(0 : ℚ), 1, 0] ∈ corners scaledBox ∧
      liftMatrix ![0, 1, 0] *ᵥ ![0, 0, 1, 0] = ![0, 1, -2, 0] := by
  refine ⟨⟨![false, true, false], ?_⟩, ⟨![false, true, false], ?_⟩, ?_⟩
  · funext i
    fin_cases i <;> norm_num [unitBox]
  · funext i
    fin_cases i <;> norm_num [scaledBox]
  · funext i
    fin_cases i <;> norm_num [liftMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- No positive coefficient can verify a signed terminal bound on the
expanding corner, independently of the read. -/
theorem corner_terminal_refusal (read : Fin 4 → ℚ) (c : ℚ) (positive : 0 < c) :
    ¬ (∀ x : Fin 4 → ℚ, let y := liftMatrix ![0, 1, 0] *ᵥ x
      (read ⬝ᵥ (y - x)) ^ 2 ≤ c * (x ⬝ᵥ x - y ⬝ᵥ y)) := by
  intro universal
  have bound := universal ![0, 0, 1, 0]
  dsimp only at bound
  rw [corner_expands.2.2] at bound
  have nonneg := sq_nonneg (read ⬝ᵥ (![0, 1, -2, 0] - ![0, 0, 1, 0]))
  have energy : (![0, 0, 1, 0] : Fin 4 → ℚ) ⬝ᵥ ![0, 0, 1, 0] -
      ![0, 1, -2, 0] ⬝ᵥ ![0, 1, -2, 0] = -4 := by
    norm_num [dotProduct, Fin.sum_univ_succ]
  rw [energy] at bound
  linarith only [bound, nonneg, positive]

end
end Max.WhitneyClusterBoxControls

/-- info: 'Max.WhitneyClusterBoxControls.real_power_cover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyClusterBoxControls.real_power_cover
