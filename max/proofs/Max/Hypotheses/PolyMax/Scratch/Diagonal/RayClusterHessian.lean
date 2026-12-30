import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySplit
import Max.Hypotheses.PolyMax.Resolution.BranchCuspKernel

/-! # A large second derivative forces nearby unsigned mass

About a nearest source, a prefix of charges contributes at most a
universal multiple of the unsigned load divided by the fourth power
of the gap. Exterior derivatives carry the extra ratio gap/distance.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterHessian

open Electrostatics Resolution Resolution.BranchCuspImplicit Resolution.BranchCuspKernel
open RaySplit RayCrossover RayEuler Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s : Finset (Fin n)}
  {x c z : Space} {C e r d : ℝ}

def second := fderiv ℝ (fderiv ℝ kernel)

def Cap (C : ℝ) := ∀ z : Space, z ≠ 0 → ‖z‖^4 * ‖second z‖ ≤ C

theorem uniform : ∃ C, 1 ≤ C ∧ Cap C :=
  radial_bound (radial_deriv (radial_deriv radial))

theorem mono (h : Cap C) (le : C ≤ e) : Cap e :=
  fun _ nz => (h _ nz).trans le

private theorem scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ) (v : E) : ‖q • v‖ = |q| * ‖v‖ := by rw [norm_smul,Real.norm_eq_abs]

theorem site (h : Cap C) (nz : z ≠ 0) (q : ℝ) :
    ‖q • second z‖ ≤ C * |q| / ‖z‖^4 := by
  erw [scale q (second z),le_div_iff₀ (pow_pos (norm_pos_iff.mpr nz) 4)]
  linarith only [mul_le_mul_of_nonneg_right (h z nz) (abs_nonneg q)]

theorem near (h : Cap C) (cp : 0 ≤ C) (rp : 0 < r) (le : r ≤ ‖z‖) (q : ℝ) :
    r^2 * ‖q • second z‖ ≤ C * (|q| / r^2) := by
  have pos := rp.trans_le le
  apply (mul_le_mul_of_nonneg_left (site h (norm_pos_iff.mp pos) q) (sq_nonneg r)).trans
  apply (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (mul_nonneg cp (abs_nonneg q)) (pow_pos rp 4)
      (pow_le_pow_left₀ rp.le le 4)) (sq_nonneg r)).trans_eq
  field_simp

theorem far (h : Cap C) (cp : 0 ≤ C) (rp : 0 < r)
    (bd : d ≤ r + ‖z‖) (out : 4*r < d) (pay : tail r d ≤ e) (q : ℝ) :
    r^2 * ‖q • second z‖ ≤ C * (2*e * (r * (|q| / ‖z‖^3))) := by
  have pos : 0 < ‖z‖ := by linarith
  have dp : 0 < d := by linarith
  have ep := (RayCrossover.nonneg rp.le dp.le).trans pay
  rw [← RayCrossover.flip,small dp rp.le (by linarith),div_le_iff₀ dp] at pay
  have small : r ≤ 2*e*‖z‖ := by
    linarith only [pay,mul_le_mul_of_nonneg_left
      (show d ≤ 2*‖z‖ by linarith only [bd,out,rp]) ep]
  apply (mul_le_mul_of_nonneg_left (site h (norm_pos_iff.mp pos) q) (sq_nonneg r)).trans
  field_simp
  linarith only [mul_le_mul_of_nonneg_left small (mul_nonneg cp (abs_nonneg q))]

theorem bound (cap : Cap C) (cp : 0 ≤ C) (h : Layout p x c s)
    (ep : 0 ≤ e) (all : ∀ j, tail (dist x c) (dist c (p j)) ≤ e) :
    dist x c ^ 2 * ‖H p q x‖ ≤ C * (load q s / dist x c ^ 2 +
      2*e * (dist x c * Conditioned.slope p q x)) := by
  have off (j) := dist_pos.mp (h.pos.trans_le (h.least j))
  have repr : H p q x = ∑ j, q j • second (x-p j) :=
    sources_deriv (radial_deriv radial) (sources_deriv radial (sources p q)) x off
  rw [repr]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ (fun j => q j • second (x-p j)))
    (sq_nonneg (dist x c))).trans
  rw [← sum_add_sum_compl s, mul_add,mul_add C]
  apply add_le_add
  · rw [load,sum_div,mul_sum,mul_sum]
    apply sum_le_sum
    intro j _
    exact near cap cp h.pos (by rw [← dist_eq_norm]; exact h.least j) _
  have part : ∑ j ∈ sᶜ, mass (q j) x (p j) ≤ Conditioned.slope p q x :=
    sum_le_univ_sum_of_nonneg fun _ => RayEuler.nonneg ..
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left part h.pos.le)
      (show 0 ≤ 2*e by positivity)) cp)
  rw [mul_sum,mul_sum,mul_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [mass,dist_eq_norm x (p j)]
  exact far cap cp h.pos (by rw [← dist_eq_norm,dist_comm x c]; exact dist_triangle ..)
    (h.far j hj) (all j) _

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterHessian
