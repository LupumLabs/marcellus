import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentFrame
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentRank
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatLinear
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchChartPlane

/-! # One-axis reduction in a box with transverse gain

The field equation and the transverse inverse make the projection
onto the transverse plane a small multiplier on normalized samples.
After an orthogonal frame change every transverse monomial tests a
contracting multiplier, independently of the axial precision cost.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentPlane

open Electrostatics Conditioned BranchFlatMoment BranchFlatCost HeightMomentAxis
open HeightMomentIsolation BranchCone BranchChartPlane SplitScale Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v w : ι → Space} {A C R : ℝ}
  {B : Space →L[ℝ] Space} {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space}

theorem applied (h : ∀ k, Cost v (fun i => w i k) A) (bd : ∀ z, ‖B z‖ ≤ C*‖z‖)
    (j : Fin 3) : Cost v (fun i => B (w i) j) (3*C*A) := by
  let b (k : Fin 3) : Space := EuclideanSpace.single k 1
  have eq (z : Space) : ∑ k, z k • b k = z := by
    ext l
    simp [WithLp.ofLp_sum,Finset.sum_apply,b,Pi.single_apply]
  have step (k : Fin 3) : Cost v (fun i => B (b k) j * w i k) (C*A) := by
    refine ((h k).scale _).mono (mul_le_mul_of_nonneg_right ?_ (h k).pos)
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans ((bd _).trans (by simp [b]))
  refine ((total step).mono ?_).congr ?_
  · simp [mul_assoc]
  intro i
  conv_rhs => rw [← eq (w i),map_sum]
  simp only [WithLp.ofLp_sum,Finset.sum_apply,map_smul,PiLp.smul_apply,smul_eq_mul,mul_comm]

variable [NeZero n]

theorem residual (box : UnitBox v) (root : Equilibrium p q c)
    (all : ∀ i, Equilibrium p q (point c R v i)) (pos : 0 < R) (tiny : 32*R ≤ gap p c)
    (j : Fin 3) : Cost v (fun i => fderiv ℝ (field p q) c (v i) j)
      (65536 * R / gap p c * slope p q c) := by
  have cost := BranchFlatLinear.expansion box root.1 pos tiny q j
  refine ((cost.scale (-R⁻¹)).mono ?_).congr ?_
  · rw [abs_neg,abs_of_pos (inv_pos.mpr pos)]
    exact le_of_eq (by field_simp)
  intro i
  rw [show c + R • v i = point c R v i from rfl, (all i).2, root.2, PiLp.zero_apply]
  field_simp
  ring

theorem small (pos : 0 < R)
    (tiny : (2:ℝ)^(L+20) * R ≤ gap p c) : 128*R ≤ gap p c := by
  have b : (128:ℝ) ≤ (2:ℝ)^(L+20) := by
    refine (show (128:ℝ) = 2^7 by norm_num).trans_le ?_
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact (mul_le_mul_of_nonneg_right b pos.le).trans tiny

theorem fit (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c)
    (inv : Inverse p q c HeightMomentFrame.axis L B) (box : UnitBox v)
    (all : ∀ i, Equilibrium p q (point c R v i)) (pos : 0 < R)
    (tiny : (2:ℝ)^(L+20) * R ≤ gap p c) : Fit v 0 := by
  have sp := slope_pos live root.1
  have gp := gap_pos root.1
  have sm := small pos tiny
  have gain (z : Space) : ‖B z‖ ≤ ((2:ℝ)^L / slope p q c) * ‖z‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ sp, mul_comm]
    exact inv.bound z
  have cost := applied (w := fun i => fderiv ℝ (field p q) c (v i))
    (residual box root all pos (by linarith)) gain
  intro k nk
  refine ((cost k).mono ?_).congr ?_
  · rw [pow_add] at tiny
    field_simp
    linarith only [tiny,gp]
  intro i
  rw [inv.left]
  simp [perp,HeightMomentFrame.axis,nk]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentPlane
