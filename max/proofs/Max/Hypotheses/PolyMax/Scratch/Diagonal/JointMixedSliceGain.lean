import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceStep

/-! # Gain in a section with one time column -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceGain

open Electrostatics Conditioned Resolution Resolution.SplitScale SignSpread EventModel
open JointMixedSliceMap JointMixedSliceSpeed JointMixedRegularTest

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {a b : Fin n → ℝ}
  {x : Space} {s h : ℝ} {k : Axis}

def Strong (p : Fin n → Space) (a b : Fin n → ℝ) (x : Space) (k : Axis) (s : ℝ) (m : ℕ) :=
  tol m / 1024 * slope p a x ^ 3 ≤ |(sectionAt p a b x k s).det|

theorem bound (safe : Safe p a b x h s) (k : Axis) (u : Space) :
    ‖sectionAt p a b x k s u‖ ≤ 4 * (3*slope p a x * ‖u‖) := by
  have sp := slope_pos safe.live safe.off
  have first : ‖fderiv ℝ (field p a) x (plane k u)‖ ≤ 4 * (slope p a x * (2*‖u‖)) := by
    rw [fderiv_field safe.off]
    exact (WeakSite.jacobian_bound a safe.off _).trans (by gcongr; exact plane_le ..)
  have second : ‖u k • s • field p b x‖ ≤ ‖u‖ * slope p a x := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos safe.pos]
    exact mul_le_mul (coord_le k u) safe.size (by have := safe.pos; positivity) (norm_nonneg _)
  exact (norm_add_le _ _).trans ((add_le_add first second).trans
    (by linarith only [mul_nonneg sp.le (norm_nonneg u)]))

theorem lower (safe : Safe p a b x h s) (g : Strong p a b x k s m) (u : Space) :
    slope p a x * ‖u‖ ≤ 2^(m+23) * ‖sectionAt p a b x k s u‖ := by
  let σ := slope p a x
  let D := sectionAt p a b x k s
  have sp : 0 < σ := slope_pos safe.live safe.off
  have test : 1 ≤ (2:ℝ)^(m+16) * |(3*σ)⁻¹ ^ 3 * D.det| := by
    rw [abs_mul,abs_pow,abs_of_pos (by positivity : 0 < (3*σ)⁻¹),inv_pow,inv_mul_eq_div,
      ← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,pow_add]
    change ((2:ℝ)^m)⁻¹ / 1024 * σ^3 ≤ |D.det| at g
    field_simp at g
    linarith only [g,pow_pos sp 3]
  by_cases hz : u = 0
  · simp [hz]
  have high := BarrierGain.unit (show 0 < 3*σ by positivity) (bound safe k) test
    (NormedSpace.normalize u) (NormedSpace.norm_normalize hz)
  rw [NormedSpace.normalize,map_smul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)),inv_mul_eq_div,← mul_div_assoc,
    le_div_iff₀ (norm_pos_iff.mpr hz)] at high
  exact (mul_le_mul_of_nonneg_right (by linarith : σ ≤ 3 * σ) (norm_nonneg u)).trans high

def fraction (m : ℕ) := tol (m+54)

def limit (p : Fin n → Space) (x : Space) (m : ℕ) := fraction m * gap p x

def precision (m : ℕ) := 2*m+80

theorem frac_pos (m : ℕ) : 0 < fraction m := JointMixedRegularTest.pos _

theorem half (m : ℕ) : 2 * fraction m ≤ 1/2 := by
  have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 2 ≤ m+54 by omega)
  rw [fraction,tol,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith only [h]

theorem det_margin (m : ℕ) : (2:ℝ)^35 * (2 * fraction m) < tol m / 1024 := by
  unfold fraction tol
  rw [pow_add]
  field_simp
  norm_num

theorem small (m : ℕ) : (2:ℝ)^(m+23) * 4096 * fraction m ≤ 1/2 := by
  unfold fraction tol
  rw [pow_add,pow_add]
  field_simp
  norm_num

theorem fine (m : ℕ) : (2:ℝ)^(m+23) * tol (precision m) < fraction m / 2 := by
  unfold fraction tol precision
  rw [pow_add,pow_add,pow_add,two_mul,pow_add]
  field_simp
  norm_num

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceGain
