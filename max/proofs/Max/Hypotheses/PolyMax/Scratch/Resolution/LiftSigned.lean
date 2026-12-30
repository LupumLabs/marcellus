import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightClearance
import Max.Hypotheses.PolyMax.Sheet.Coordinates

/-! # The cleared outputs are the physical field and Jacobian

The sign of each distance moves into the strength exactly once.
The common polynomial multiplier W has no signs and is positive off
the sites. The derivative here is the full spatial field derivative.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.LiftSigned

open Height HeightRadial LiftCleared LiftRadical Electrostatics Finset
open LiftInteger (sites charges)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {a : Fin n → Fin 3 → ℤ} {x : Space}
  (q : Fin n → ℤ) (s : Sheet.Signs n)

theorem radial (p : Fin n → Space) (x : Space) : Radial p x (Sheet.distance p s x) := by
  intro i
  rw [Sheet.distance, dist_eq_norm, mul_pow]
  cases s i <;> norm_num [Sheet.polarity]

theorem continuous (p : Fin n → Space) : Continuous (Sheet.distance p s) := by
  apply continuous_pi
  intro i
  unfold Sheet.distance
  fun_prop

theorem positive (off : ∀ i, x ≠ sites a i) : 0 < value (W a) x := by
  rw [W, value_prod]
  refine prod_pos fun i _ => ?_
  rw [value_pow, distance]
  exact pow_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (off i))) _) _

theorem split (a : Fin n → Fin 3 → ℤ) (i : Fin n) (x : Space) :
    value (W a) x = ‖x - sites a i‖ ^ 6 * value (rest a i) x := by
  rw [divide a i, value_mul, value_pow, distance, ← pow_mul]

theorem offset (a : Fin n → Fin 3 → ℤ) (i : Fin n) (j : Fin 3) (x : Space) :
    value (delta a i j) x = (x - sites a i) j := by
  rw [delta, value_sub, value_X, value_C]
  rfl

theorem force (off : ∀ i, x ≠ sites a i) (j : Fin 3) :
    linear (fieldTerm a q j) x (Sheet.distance (sites a) s x) =
      value (W a) x * field (sites a) (Sheet.charges (charges q) s) x j := by
  simp only [linear, field, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (off i))
  rw [fieldTerm, value_mul, value_mul, value_mul, value_C, distance, offset,
    Electrostatics.weight, Sheet.charges, Sheet.distance, charges, split a i, dist_eq_norm]
  field_simp

theorem determinant (off : ∀ i, x ≠ sites a i) :
    (matrix a q x (Sheet.distance (sites a) s x)).det =
      value (W a) x ^ 3 * (fderiv ℝ (field (sites a) (Sheet.charges (charges q) s)) x).det := by
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let L := fderiv ℝ (field (sites a) (Sheet.charges (charges q) s)) x
  have coeff (j k) : LinearMap.toMatrix e e L.toLinearMap j k =
      ⟪L (EuclideanSpace.single k 1), EuclideanSpace.single j 1⟫ := by
    simp [e, LinearMap.toMatrix_apply, EuclideanSpace.inner_single_right]
  have eq : matrix a q x (Sheet.distance (sites a) s x) =
      value (W a) x • LinearMap.toMatrix e e L.toLinearMap := by
    ext j k
    rw [matrix, Matrix.of_apply, linear, Matrix.smul_apply, smul_eq_mul, coeff,
      show L = _ from fderiv_field (q := Sheet.charges (charges q) s) off,
      jacobian_apply, sum_inner, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (off i))
    rw [derivTerm, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      Sheet.charges, Sheet.distance, charges, split a i, dist_eq_norm]
    by_cases hk : j = k <;>
      simp only [hk, if_true, if_false, value_mul, value_C, value_sub, value_one, value_zero,
        distance, offset, EuclideanSpace.inner_single_right, PiLp.single_apply,
        conj_trivial, one_mul, Int.cast_ofNat] <;> field_simp
  rw [eq, Matrix.det_smul, Fintype.card_fin, LinearMap.det_toMatrix]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.LiftSigned
