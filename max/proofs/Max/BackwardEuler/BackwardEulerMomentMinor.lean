import Max.BackwardEuler.BackwardEulerMomentCharts
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # A selected minor certifies a centered moment chart -/

namespace Max.BackwardEulerCoupled

open Matrix
open scoped BigOperators

set_option autoImplicit false
noncomputable section

variable {K Rows Features Chart : Type*} [Field K] [Fintype Chart] [DecidableEq Chart]

/-- A factorization and one selected invertible minor suffice to identify the
chart rank and recover its means from the original rows. -/
structure MomentMinor (raw : Matrix Rows Features K) (lift : Matrix Rows Chart K)
    (chart : Matrix Chart Features K) (rows : Chart ↪ Rows) (columns : Chart ↪ Features) : Prop where
  factor : raw = lift * chart
  pivotColumns : chart.submatrix id columns = 1
  pivotUnit : IsUnit (lift.submatrix rows id).det

variable {raw : Matrix Rows Features K} {lift : Matrix Rows Chart K}
  {chart : Matrix Chart Features K} {rows : Chart ↪ Rows} {columns : Chart ↪ Features}

/-- The selected raw minor is the same square matrix used to read back the chart. -/
theorem MomentMinor.selected_submatrix (c : MomentMinor raw lift chart rows columns) :
    raw.submatrix rows columns = lift.submatrix rows id := by
  rw [c.factor, ← Matrix.submatrix_mul_equiv lift chart rows (Equiv.refl Chart) columns]
  simp only [Equiv.coe_refl, c.pivotColumns, Matrix.mul_one]

/-- The identity gives the upper rank bound. The selected minor gives the lower bound. -/
theorem MomentMinor.rank_eq [Fintype Features] (c : MomentMinor raw lift chart rows columns) :
    raw.rank = Fintype.card Chart := by
  apply le_antisymm
  · rw [c.factor]
    exact (Matrix.rank_mul_le_left _ _).trans lift.rank_le_card_width
  · have full := (lift.submatrix rows id).rank_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr c.pivotUnit)
    rw [← full, ← c.selected_submatrix]
    exact raw.rank_submatrix_le rows columns

/-- Read chart coordinates from the selected raw rows. Its correctness is
checked against the minor, and any norm bound is a separate premise. -/
def recoverMomentChart (lift : Matrix Rows Chart K) (rows : Chart ↪ Rows) :
    (Rows → K) →ₗ[K] (Chart → K) :=
  ((lift.submatrix rows id)⁻¹).mulVecLin.comp (LinearMap.funLeft K K rows)

theorem MomentMinor.recover_lift (c : MomentMinor raw lift chart rows columns) (v : Chart → K) :
    recoverMomentChart lift rows (lift.mulVecLin v) = v := by
  change ((lift.submatrix rows id)⁻¹) *ᵥ ((lift.submatrix rows id) *ᵥ v) = v
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ c.pivotUnit, Matrix.one_mulVec]

variable [Fintype Features]

/-- A normalized separating read can be evaluated directly on the original rows. -/
theorem MomentMinor.read_eq (c : MomentMinor raw lift chart rows columns)
    (read : (Chart → K) →ₗ[K] K) (features : Features → K) :
    (read.comp (recoverMomentChart lift rows)) (raw.mulVecLin features) =
      read (chart.mulVecLin features) := by
  rw [c.factor, Matrix.mulVecLin_mul, LinearMap.comp_apply, LinearMap.comp_apply, c.recover_lift]

/-- The same finite law solves both systems wherever the certificate is valid. -/
theorem MomentMinor.mean_eq_zero_iff (c : MomentMinor raw lift chart rows columns)
    {Atoms : Type*} [Fintype Atoms] (features : Atoms → Features → K) (weight : Atoms → K) :
    (∑ a, weight a • chart.mulVecLin (features a)) = 0 ↔
      (∑ a, weight a • raw.mulVecLin (features a)) = 0 := by
  have transfer : lift.mulVecLin (∑ a, weight a • chart.mulVecLin (features a)) =
      ∑ a, weight a • raw.mulVecLin (features a) := by
    simp only [map_sum, map_smul, c.factor, Matrix.mulVecLin_mul, LinearMap.comp_apply]
  constructor
  · intro zero
    simpa only [zero, map_zero] using transfer.symm
  · intro zero
    rw [zero] at transfer
    have eq := congrArg (recoverMomentChart lift rows) transfer
    simpa only [c.recover_lift, map_zero] using eq

/-- Convex membership at zero can be proved in either system at a guarded
parameter. Both hulls use the same set of schedules. -/
theorem MomentMinor.zero_mem_hull_iff {Schedules : Type*}
    {raw : Matrix Rows Features ℝ} {lift : Matrix Rows Chart ℝ}
    {chart : Matrix Chart Features ℝ} (c : MomentMinor raw lift chart rows columns)
    (features : Schedules → Features → ℝ) :
    0 ∈ convexHull ℝ (Set.range (chart.mulVecLin ∘ features)) ↔
      0 ∈ convexHull ℝ (Set.range (raw.mulVecLin ∘ features)) := by
  have mapped : lift.mulVecLin '' Set.range (chart.mulVecLin ∘ features) =
      Set.range (raw.mulVecLin ∘ features) := by
    rw [← Set.range_comp]
    congr 1
    funext s
    simp only [Function.comp_apply, c.factor, Matrix.mulVecLin_mul, LinearMap.comp_apply]
  rw [← mapped, ← lift.mulVecLin.image_convexHull]
  constructor
  · intro mem
    exact ⟨0, mem, map_zero _⟩
  · rintro ⟨v, mem, eq⟩
    have zero : v = 0 := by
      simpa only [c.recover_lift, map_zero] using congrArg (recoverMomentChart lift rows) eq
    simpa only [zero] using mem

/-- A leading term with an absolute coefficient budget certifies root-free
punctured coverage without isolating any roots. -/
theorem nonzero_of_guarded_leading_term {Terms : Type*} [Fintype Terms]
    {t δ a : ℝ} (ht : t ≠ 0) (bounded : |t| ≤ δ) (unit : δ ≤ 1) (order : ℕ)
    (coeff : Terms → ℝ) (power : Terms → ℕ) (positive : ∀ i, 0 < power i)
    (margin : δ * (∑ i, |coeff i|) < |a|) :
    t ^ order * (a + ∑ i, coeff i * t ^ power i) ≠ 0 := by
  have tail : |∑ i, coeff i * t ^ power i| < |a| := by
    apply lt_of_le_of_lt _ margin
    calc
      _ ≤ ∑ i, |coeff i * t ^ power i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, δ * |coeff i| := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_pow, mul_comm δ]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (positive i).ne'
        rw [hn, pow_succ]
        calc
          |t| ^ n * |t| ≤ 1 * |t| :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) (bounded.trans unit)) (abs_nonneg _)
          _ ≤ δ := by simpa only [one_mul] using bounded
      _ = _ := (Finset.mul_sum ..).symm
  refine mul_ne_zero (pow_ne_zero _ ht) ?_
  intro zero
  have asNeg := eq_neg_of_add_eq_zero_left zero
  have contradiction := congrArg abs asNeg
  rw [abs_neg] at contradiction
  exact (ne_of_lt tail) contradiction.symm

/-- info: 'Max.BackwardEulerCoupled.MomentMinor.rank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MomentMinor.rank_eq

/-- info: 'Max.BackwardEulerCoupled.MomentMinor.mean_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MomentMinor.mean_eq_zero_iff

/-- info: 'Max.BackwardEulerCoupled.MomentMinor.zero_mem_hull_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MomentMinor.zero_mem_hull_iff

/-- info: 'Max.BackwardEulerCoupled.nonzero_of_guarded_leading_term' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonzero_of_guarded_leading_term

end

end Max.BackwardEulerCoupled
