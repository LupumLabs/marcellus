import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith

/-!
# Wiener trajectories in the streamwise-independent sector

Sum the time suprema, so every mode has its own time majorant.
The stored coefficient in the solution space is multiplied by the
wave number. Sources use the same sequence space without scaling.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set Real

set_option autoImplicit false
noncomputable section

abbrev K := ℤ × ℤ
abbrev Vec := EuclideanSpace ℂ (Fin 3)
abbrev Path (T : ℝ) := C(Icc (0 : ℝ) T, Vec)
abbrev Series (T : ℝ) := lp (fun _ : K => Path T) 1

def d (k : K) : ℝ := (k.1 : ℝ)^2 + (k.2 : ℝ)^2
def wt (k : K) : ℝ := max 1 (√(d k))
def freq (k : K) : Vec := !₂[0, (k.1 : ℂ), (k.2 : ℂ)]

theorem one_le_wt (k : K) : 1 ≤ wt k := le_max_left _ _
theorem wt_pos (k : K) : 0 < wt k := lt_of_lt_of_le zero_lt_one (one_le_wt k)

theorem d_nonneg (k : K) : 0 ≤ d k := by unfold d; positivity

theorem d_ge {k : K} (h : k ≠ 0) : 1 ≤ d k := by
  obtain ⟨a, b⟩ := k
  change 1 ≤ (a : ℝ)^2 + (b : ℝ)^2
  have nz : a ≠ 0 ∨ b ≠ 0 := by simpa [Prod.ext_iff, or_iff_not_imp_left] using h
  exact_mod_cast (show (1 : ℤ) ≤ a^2 + b^2 by
    rcases nz with ha | hb
    · have := sq_pos_of_ne_zero ha; have := sq_nonneg b; omega
    · have := sq_pos_of_ne_zero hb; have := sq_nonneg a; omega)

theorem wt_sq {k : K} (h : k ≠ 0) : wt k ^ 2 = d k := by
  rw [wt, max_eq_right (Real.one_le_sqrt.mpr (d_ge h)), Real.sq_sqrt (d_nonneg k)]

theorem freq_norm (k : K) : ‖freq k‖ = √(d k) := by
  simp [freq, d, EuclideanSpace.norm_eq, Fin.sum_univ_three, Complex.norm_intCast, sq_abs]

theorem freq_le (k : K) : ‖freq k‖ ≤ wt k := by rw [freq_norm]; exact le_max_right _ _

variable {T : ℝ}

def seriesOf (f : K → Path T) (h : Summable fun k => ‖f k‖) : Series T :=
  ⟨f, memℓp_gen (by simpa using h)⟩

theorem series_summable (x : Series T) : Summable fun k => ‖x k‖ := by
  simpa using x.property.summable (by simp)

theorem tsum_norm (x : Series T) : (∑' k, ‖x k‖) = ‖x‖ := by
  simp [lp.norm_eq_tsum_rpow]

def coeff (k : K) : Series T →ₗ[ℝ] Path T where
  toFun x := (wt k)⁻¹ • x k
  map_add' _ _ := smul_add _ _ _
  map_smul' c x := smul_comm (wt k)⁻¹ c (x k)

theorem coeff_norm (k : K) (x : Series T) : ‖coeff k x‖ * wt k = ‖x k‖ := by
  change ‖(wt k)⁻¹ • x k‖ * wt k = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (wt_pos k))]
  field_simp [(wt_pos k).ne']

theorem coeff_le (k : K) (x : Series T) : ‖coeff k x‖ ≤ ‖x k‖ :=
  (le_mul_of_one_le_right (norm_nonneg _) (one_le_wt k)).trans_eq (coeff_norm k x)

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.wt_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.wt_sq

/-- info: 'Navier.Shear.Nonlinear.Fourier.coeff_norm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.coeff_norm
