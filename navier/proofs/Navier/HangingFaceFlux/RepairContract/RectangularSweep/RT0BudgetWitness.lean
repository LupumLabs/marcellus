import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Weak.Pairing
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Bounds.Tests

/-! A unit physical gradient with an exact five-cell RT₀ representation. -/

open MeasureTheory InnerProductSpace Set
namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0BudgetWitness

open FrozenTrace (Square gradient)
open OldOptimum (Faces)
open Reflection (square V)
open RT0Representation (faceField faceField_ae)
open RT0Weak (gradientField gradientField_ae gradients weakKernel)

noncomputable section

/-- Coordinate-normal values in the chronological five-cell order. -/
def faces : Cell → Faces :=
  ![⟨0,1,0,0⟩, ⟨1,1,0,0⟩, ⟨1,0,0,0⟩, ⟨1,0,0,0⟩, ⟨1,1,0,0⟩]

def field : Broken V := WithLp.toLp 2 fun i => faceField i (faces i)

private def profile (x : ℝ) : ℝ := min (min x 1) (4 - 2*x)

private theorem profile_continuous : Continuous profile := by
  unfold profile
  fun_prop

private def primitive (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, profile t

private theorem primitive_derivative (x : ℝ) : HasDerivAt primitive (profile x) x :=
  (profile_continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

private theorem primitive_smooth : ContDiff ℝ 1 primitive := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (primitive_derivative x).differentiableAt, ?_⟩
  simpa only [funext fun x => (primitive_derivative x).deriv] using profile_continuous

private def potential (z : ℂ) : ℝ := primitive z.re

private theorem potential_smooth : ContDiff ℝ 1 potential :=
  primitive_smooth.comp Complex.reCLM.contDiff

private theorem potential_gradient (z : ℂ) : gradient potential z = (profile z.re : ℂ) := by
  have h := (primitive_derivative z.re).hasFDerivAt.comp z Complex.reCLM.hasFDerivAt
  have hd := h.fderiv
  change fderiv ℝ potential z = _ at hd
  apply Complex.ext <;> simp [gradient, hd, smul_eq_mul]

private theorem field_value (i : Cell) {z : ℂ} (hz : z ∈ (square i).cell) :
    (faces i).onSquare (square i) z = (profile z.re : ℂ) := by
  obtain ⟨hx, _⟩ := (square i).cell_subset_closed hz
  change (square i).left ≤ z.re ∧ z.re ≤ (square i).right at hx
  fin_cases i <;> norm_num [square, Square.right] at hx <;>
    apply Complex.ext <;> norm_num [square, faces, Faces.onSquare, Faces.parent,
      PhysicalRT0.ParentRT0.eval, profile, min_def] <;>
    split_ifs <;> linarith [hx.1, hx.2]

/-- The common primitive realizes these local RT₀ polynomials as one global test. -/
theorem field_mem_gradients : field ∈ gradients := by
  refine ⟨potential, potential_smooth, PiLp.ext fun i => ?_⟩
  apply Lp.ext
  have hm : MeasurableSet (square i).cell := (measurableSet_Ioc.prod measurableSet_Ioc).preimage
    Complex.measurableEquivRealProd.measurable
  filter_upwards [faceField_ae i (faces i), gradientField_ae potential potential_smooth i,
    ae_restrict_mem hm] with z hf hg hz
  exact hf.trans ((field_value i hz).trans ((potential_gradient z).symm.trans hg.symm))

theorem field_mem_orthogonal : field ∈ weakKernelᗮ :=
  gradients.le_orthogonal_orthogonal field_mem_gradients

theorem smul_field_mem_orthogonal (a : ℝ) : a • field ∈ weakKernelᗮ :=
  weakKernelᗮ.smul_mem a field_mem_orthogonal

theorem field_norm_sq : ‖field‖ ^ 2 = 1 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [field, PiLp.toLp_apply, RT0Bounds.face_norm_sq]
  norm_num [Fin.sum_univ_succ, square, faces, Faces.meanSq]

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0BudgetWitness
