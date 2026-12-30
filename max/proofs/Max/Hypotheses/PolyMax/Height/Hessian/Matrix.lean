import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! # Clearing the spatial Jacobian matrix

For `Z i = ‖V i‖²` each entry carries one copy of the same common
denominator `∏ i, Z i`. This expression works directly over the
integer polynomial ring and commutes with evaluation.
-/

namespace Max.Hypotheses.PolyMax.Height.Hessian

open Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

def cleared {R : Type*} [CommRing R] (W : Fin n → R) (V : Fin n → Fin 3 → R) (Z : Fin n → R) :
    Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun a b => ∑ i, W i * ((if a = b then Z i else 0) - 3 * V i a * V i b) *
    ∏ j ∈ univ.erase i, Z j

theorem map_cleared {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (W : Fin n → R) (V : Fin n → Fin 3 → R) (Z : Fin n → R) :
    f (cleared W V Z).det =
      (cleared (fun i => f (W i)) (fun i a => f (V i a)) (fun i => f (Z i))).det := by
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [cleared,apply_ite f,map_ofNat]

/-- All displacements on one coordinate axis give a diagonal witness.
Neither distinctness nor a realizable site array is needed here. -/
theorem axis [NeZero n] (v : Fin n → ℝ) (nonzero : ∀ i, v i ≠ 0) :
    (cleared (fun _ => (1 : ℝ)) (fun i a => if a = 0 then v i else 0)
      (fun i => v i ^ 2)).det ≠ 0 := by
  let Z (i : Fin n) := v i ^ 2
  let D := ∏ i, Z i
  let e (a : Fin 3) : ℝ := if a = 0 then -2 else 1
  have eq : cleared (fun _ => 1) (fun i a => if a = 0 then v i else 0) Z =
      Matrix.diagonal (fun a => (n : ℝ) * (e a * D)) := by
    ext a b
    rw [cleared,Matrix.of_apply,Matrix.diagonal_apply]
    by_cases ab : a = b
    · subst b
      rw [if_pos rfl,show (n : ℝ) * (e a * D) = ∑ _i : Fin n, e a * D by
        simp [nsmul_eq_mul]]
      refine Finset.sum_congr rfl fun i _ => ?_
      have prod : D = Z i * ∏ j ∈ univ.erase i, Z j :=
        (mul_prod_erase _ Z (mem_univ _)).symm
      rw [prod]
      by_cases hi : a = 0 <;> simp [hi,e,Z]
      ring
    rw [if_neg ab]
    apply Finset.sum_eq_zero
    intro i _
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by rintro rfl; contradiction
      simp [ab,hb]
    simp [ab,ha]
  rw [eq,Matrix.det_diagonal]
  have nz : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero 2 (nonzero i)
  refine Finset.prod_ne_zero_iff.mpr fun a _ => mul_ne_zero ?_ (mul_ne_zero ?_ nz)
  · exact Nat.cast_ne_zero.mpr (NeZero.ne n)
  unfold e
  split <;> norm_num

end
end Max.Hypotheses.PolyMax.Height.Hessian
