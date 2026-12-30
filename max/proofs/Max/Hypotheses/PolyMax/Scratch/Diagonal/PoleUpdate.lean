import Max.Hypotheses.PolyMax.Scratch.Diagonal.PoleMotion
import Max.Hypotheses.PolyMax.Scratch.Diagonal.Coordinates
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix

/-! # Rank-one coefficient of the determinant

The change of the determinant in a rank-one direction is affine in
the step, quadratic in the base matrix, and insensitive to shifting
the base along that same direction. These identities require no
invertibility. At a scalar base the coefficient has a closed form.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.PoleUpdate

open Coordinates
set_option autoImplicit false
noncomputable section

def outer (u : Space) : Mat := Matrix.of fun i j => u i * u j

def gain (A : Mat) (u : Space) := (A + outer u).det - A.det

theorem update (A : Mat) (u : Space) (t : ℝ) :
    (A + t • outer u).det = A.det + t * gain A u := by
  simp only [gain,Matrix.det_fin_three,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    outer,Matrix.of_apply]
  ring

theorem parallel (A : Mat) (u : Space) (t : ℝ) :
    gain (A + t • outer u) u = gain A u := by
  rw [gain,update,add_assoc,← show (t+1) • outer u = t • outer u + outer u by
    rw [add_smul,one_smul],update]
  ring

theorem matrix (A : Mat) (u : Space) (t : ℝ) :
    gain (t • A) u = t^2 * gain A u := by
  simp only [gain,Matrix.det_fin_three,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    outer,Matrix.of_apply]
  ring

theorem vector (A : Mat) (u : Space) (t : ℝ) :
    gain A (t • u) = t^2 * gain A u := by
  have eq : outer (t • u) = t^2 • outer u := by
    ext i j
    simp only [outer,Matrix.of_apply,PiLp.smul_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [gain,eq,update,add_sub_cancel_left]

theorem scalar (u : Space) (t : ℝ) : gain (t • 1) u = t^2 * ‖u‖^2 := by
  have eq : outer u = Matrix.replicateCol Unit (fun i => u i) *
      Matrix.replicateRow Unit (fun i => u i) := by
    ext i j
    simp [outer,Matrix.mul_apply]
  rw [matrix,gain,eq,Matrix.det_one_add_replicateCol_mul_replicateRow,Matrix.det_one,
    add_sub_cancel_left,EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct,sq]

theorem continuous : Continuous (fun z : Mat × Space => gain z.1 z.2) := by
  have co : Continuous (fun z : Mat × Space => outer z.2) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun z : Mat × Space => z.2 i * z.2 j)
    fun_prop
  exact (continuous_fst.add co).matrix_det.sub continuous_fst.matrix_det

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.PoleUpdate
