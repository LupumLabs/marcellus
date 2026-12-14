import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Bounds.Green
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Representation
import Navier.HangingFaceFlux.RepairContract.OldOptimum.RingEnergy

/-! Physical norm of each test and its resulting bound on an active moment. -/

open MeasureTheory Set InnerProductSpace
namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Bounds
open FrozenTrace (Square dot)
open OldOptimum (Faces)
open Reflection (square V rot Stream fieldCell)
open RT0Representation (faceField faceField_ae)
noncomputable section

private theorem mem (i : Cell) {f : ℂ → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (square i).cell) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
    ((square i).integrable_cell (hf.norm.pow 2).continuousOn)

private theorem norm_integral (i : Cell) {a : V i} {f : ℂ → ℂ}
    (ha : (a : ℂ → ℂ) =ᵐ[volume.restrict (square i).cell] f) :
    ‖a‖^2 = ∫ z in (square i).cell, ‖f z‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha] with z h
  rw [h,real_inner_self_eq_norm_sq]

theorem face_norm_sq (i : Cell) (a : Faces) :
    ‖faceField i a‖^2 = (square i).side^2*a.meanSq :=
  (norm_integral i (faceField_ae i a)).trans (a.integral_sq _)

private theorem shape_bounds (p : Shape) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |p.v t| ≤ 1 ∧ |p.d t| ≤ 1 := by
  rcases ht with ⟨h0,h1⟩
  cases p <;> rw [abs_le,abs_le] <;> dsimp [Shape.v,Shape.d] <;>
    constructor <;> constructor <;> nlinarith [sq_nonneg t,mul_nonneg h0 (sub_nonneg.mpr h1)]

private theorem density_bound (K : Square) (j : Test) {z : ℂ} (hz : z ∈ K.cell) :
    ‖gradTest K j z‖^2 ≤ 4 := by
  obtain ⟨hx,hy⟩ := (K.cell_subset_closed hz : z ∈ K.closed)
  have unit (v l : ℝ) (h0 : l ≤ v) (h1 : v ≤ l+K.side) : (v-l)/K.side ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr h0) K.side_pos.le
    · rw [div_le_iff₀ K.side_pos]; linarith
  obtain ⟨hX,hDX⟩ := shape_bounds (sx j) (unit _ _ hx.1 hx.2)
  obtain ⟨hY,hDY⟩ := shape_bounds (sy j) (unit _ _ hy.1 hy.2)
  have h (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : (a*b)^2 ≤ 1 := by
    have hm : |a*b| ≤ 1 := by
      rw [abs_mul]
      simpa using mul_le_mul ha hb (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    exact (sq_le_one_iff_abs_le_one _).mpr hm
  have h1 := h _ _ hDX hY
  have h2 := h _ _ hX hDY
  rw [Complex.sq_norm,Complex.normSq_apply]
  change _*_ + _*_ ≤ (4:ℝ)
  dsimp [gradTest,X,Y]
  nlinarith only [h1,h2]

private def testField (i : Cell) (j : Test) : V i :=
  (mem i (gradTest_cont (square i) j)).toLp _

private theorem test_bound (i : Cell) (j : Test) : ‖testField i j‖ ≤ 2*(square i).side := by
  let K := square i
  have hm : MeasurableSet K.cell := (measurableSet_Ioc.prod measurableSet_Ioc).preimage
    Complex.measurableEquivRealProd.measurable
  have h := setIntegral_mono_on (K.integrable_cell ((gradTest_cont K j).norm.pow 2).continuousOn)
    (K.integrable_cell (continuous_const (y := (4:ℝ))).continuousOn) hm (fun _ hz => density_bound K j hz)
  have he : (∫ _ : ℂ in K.cell, (4:ℝ)) = 4*K.side^2 := by
    convert integral_const_mul (μ := volume.restrict K.cell) (4:ℝ) (fun _ : ℂ => (1:ℝ)) using 1
    · simp
    · rw [K.integral_one]
  rw [he] at h
  have he' : ‖testField i j‖^2 = ∫ z in K.cell, ‖gradTest K j z‖^2 :=
    norm_integral i (mem i (gradTest_cont (square i) j)).coeFn_toLp
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) K.side_pos.le)).mp
  rw [he']
  linarith only [h]

private theorem test_inner (i : Cell) (j : Test) {a : V i} {f : ℂ → ℂ}
    (ha : (a : ℂ → ℂ) =ᵐ[volume.restrict (square i).cell] f) :
    inner ℝ (testField i j) a = ∫ z in (square i).cell, dot (gradTest (square i) j z) (f z) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have he : (testField i j : ℂ → ℂ) =ᵐ[volume.restrict (square i).cell] gradTest (square i) j :=
    (mem i (gradTest_cont (square i) j)).coeFn_toLp
  filter_upwards [he,ha] with z hz ha
  rw [hz,ha]
  simp [dot,Complex.inner,Complex.mul_re,mul_comm]

theorem moment_le {i : Cell} {j : Test} (hj : active i j) (a : Faces) {w : Stream} (hw : ZeroEdges i w) :
    |moment (square i) j a| ≤ 2*(square i).side*‖faceField i a-fieldCell i w‖ := by
  have e1 := (test_inner i j (faceField_ae i a)).trans (integral_moment _ _ a)
  have hr : (fieldCell i w : ℂ → ℂ) =ᵐ[volume.restrict (square i).cell] rot w :=
    (mem i (Reflection.rot_continuous w)).coeFn_toLp
  have e2 := (test_inner i j hr).trans (annihilates hj hw)
  have h := abs_real_inner_le_norm (testField i j) (faceField i a-fieldCell i w)
  rw [inner_sub_right,e1,e2,sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (test_bound i j) (norm_nonneg _))

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Bounds
