import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailTrace
import Max.Hypotheses.PolyMax.Resolution.BranchSpectrum

/-! # Physical chords on a single bias ray in a transverse chart

A weak axis and transverse gain suffice. Tilting the ray away from
the plane perpendicular to the weak axis forces every equal-bearing
chord in the ball into the same double cone. The two magnitudes of
the field are free, including zero.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailChord

open Electrostatics RaySurface RayAngle Resolution Resolution.SplitScale
open Resolution.BranchCone Resolution.BranchEigen Conditioned
open Set Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L K M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c e y z : Space} {a : Plane}

theorem remainder (live : ∃ i, q i ≠ 0) (off : ∀ i, c ≠ p i)
    (hy : dist c y ≤ reach p c M) (hz : dist c z ≤ reach p c M) :
    (2:ℝ)^M * ‖field p q z - field p q y - fderiv ℝ (field p q) c (z-y)‖ ≤
      slope p q c * dist y z / 2 := by
  have rp := reach_pos off M
  have er := SplitScale.error live off (show dist c y ≤ 2 * reach p c M by linarith)
    (show dist c z ≤ 2 * reach p c M by linarith)
  have shift := BranchShift.change live off hy (z-y)
  rw [← dist_eq_norm z y,dist_comm z y] at shift
  let u := field p q z - field p q y
  let v := fderiv ℝ (field p q) y (z-y)
  let w := fderiv ℝ (field p q) c (z-y)
  have le : ‖u-w‖ ≤ ‖u-v‖ + ‖w-v‖ := by
    rw [norm_sub_rev w v]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have b := mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ 2^M)
  unfold u v w at b
  linarith only [b,er,shift,mul_nonneg (slope_pos live off).le
    (dist_nonneg (x := y) (y := z))]

def Tilt (e : Space) (a : Plane) (K : ℕ) : Prop := 1 ≤ (2:ℝ)^K * |⟪e,dir a⟫|

theorem axial (live : ∃ i, q i ≠ 0) (off : ∀ i, c ≠ p i) (w : Weak p q c e M)
    (hy : dist c y ≤ reach p c M) (hz : dist c z ≤ reach p c M) :
    (2:ℝ)^M * |⟪e,field p q z - field p q y⟫| ≤ slope p q c * dist y z := by
  let u := field p q z - field p q y
  let D := fderiv ℝ (field p q) c
  have lo := abs_real_inner_le_norm e (u - D (z-y))
  rw [w.1,one_mul,inner_sub_right] at lo
  have hi : |⟪e,D (z-y)⟫| ≤ ‖D e‖ * dist y z := by
    rw [← symmetric_fderiv_field off q,dist_comm,dist_eq_norm]
    exact abs_real_inner_le_norm _ _
  have tri := abs_sub_abs_le_abs_sub ⟪e,u⟫ ⟪e,D (z-y)⟫
  have h := mul_le_mul_of_nonneg_left (tri.trans lo) (by positivity : (0:ℝ) ≤ 2^M)
  have t := mul_le_mul_of_nonneg_left hi (by positivity : (0:ℝ) ≤ 2^M)
  dsimp only [D,u] at h t
  linarith only [h,t,remainder live off hy hz,
    mul_le_mul_of_nonneg_right w.2.le (dist_nonneg (x := y) (y := z)),
    mul_nonneg (slope_pos live off).le (dist_nonneg (x := y) (y := z))]

def bits (L K : ℕ) := L + K + 5

theorem small (live : ∃ i, q i ≠ 0) (off : ∀ i, c ≠ p i)
    (w : Weak p q c e (bits L K)) (sq : a ∈ RayBudget.square) (tilt : Tilt e a K)
    (hy : dist c y ≤ reach p c (bits L K)) (hz : dist c z ≤ reach p c (bits L K))
    {t : ℝ} (diff : field p q z - field p q y = t • dir a) :
    (2:ℝ)^(L+1) * ‖field p q z - field p q y‖ ≤ slope p q c * dist y z / 8 := by
  have h := axial live off w hy hz
  rw [diff,real_inner_smul_right,abs_mul,bits,pow_add,pow_add] at h
  have t1 := mul_le_mul_of_nonneg_left tilt (abs_nonneg t)
  have t2 := mul_le_mul_of_nonneg_left t1 (by positivity : (0:ℝ) ≤ 2^L)
  have g := mul_le_mul_of_nonneg_left (RayRows.narrow sq) (abs_nonneg t)
  have le := mul_le_mul_of_nonneg_left g (by positivity : (0:ℝ) ≤ 2^L)
  rw [diff,norm_smul,Real.norm_eq_abs,pow_succ]
  linarith only [h,t2,le]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailChord
