import Max.Hypotheses.PolyMax.Meridian.Layers.Angular
import Max.Hypotheses.PolyMax.Meridian.Layers.Field

/-! # Uniform expansion of the meridional kernel

Factor the kernel into two complex binomial series. The absolute
majorant in a half disk is the same expansion on the positive radius.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Layers

open Finset Complex Filter Topology
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

private theorem factor {u : ℂ} (hu : u ∈ slitPlane) :
    (1 / u ^ ((1/2 : ℝ) : ℂ)) * (1 / (conj u) ^ ((3/2 : ℝ) : ℂ)) = kernel u := by
  have nz : u ≠ 0 := by rintro rfl; exact zero_notMem_slitPlane hu
  have nc : conj u ≠ 0 := by simpa using nz
  have hn : (‖u‖ : ℂ) ≠ 0 := by simpa using nz
  have eq : (((3/2 : ℝ) : ℂ)) = ((1/2 : ℝ) : ℂ)+1 := by norm_num
  rw [div_mul_div_comm, eq, cpow_add _ _ nc, cpow_one, ← mul_assoc,
    conj_cpow _ _ (slitPlane_arg_ne_pi hu), conj_ofReal, mul_conj',
    norm_cpow_real, ← Real.sqrt_eq_rpow, ← ofReal_pow,
    Real.sq_sqrt (norm_nonneg _), kernel]
  field_simp
  linear_combination -mul_conj' u

private theorem binomial (a : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    let f := fun j => (↑(Ring.multichoose a j) : ℂ) * z^j
    HasSum f (1 / (1-z) ^ (a : ℂ)) ∧ Summable (fun j => ‖f j‖) := by
  have mem : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
    exact hz
  have h := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero a
  have h₁ := h.hasSum mem
  have h₂ := FormalMultilinearSeries.summable_norm_apply _
    (Metric.eball_subset_eball h.r_le mem)
  have eq (j : ℕ) : Ring.choose ((a : ℂ) + j - 1) j = ↑(Ring.multichoose a j) := by
    rw [Ring.choose, show (a : ℂ) + j - 1 - j + 1 = a by ring]
    exact (Ring.map_multichoose Complex.ofRealHom a j).symm
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, eq, zero_add]
    using And.intro h₁ h₂

theorem hasSum_layer {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k => layer k z) (kernel (1-z)) := by
  obtain ⟨ha,sa⟩ := binomial (1/2) hz
  obtain ⟨hb,sb⟩ := binomial (3/2) (z := conj z) (by simpa using hz)
  have h := hasSum_sum_range_mul_of_summable_norm sa sb
  have good : 1-z ∈ slitPlane := by
    simpa [sub_eq_add_neg] using mem_slitPlane_of_norm_lt_one (z := -z) (by simpa using hz)
  rw [ha.tsum_eq, hb.tsum_eq, ← map_one (conj : ℂ →+* ℂ), ← map_sub,
    map_one, factor good] at h
  apply h.congr_fun
  intro k
  refine sum_congr rfl fun j _ => ?_
  rw [coeff, ofReal_mul]
  ring

theorem norm_layer_le (k : ℕ) (z : ℂ) :
    ‖layer k z‖ ≤ (layer k 1).re * ‖z‖^k := by
  simp only [layer, re_sum, one_pow, mul_one, map_one, ofReal_re, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [norm_mul,norm_mul,norm_pow,norm_pow,norm_conj,norm_real,Real.norm_eq_abs,
    abs_of_pos (coeff_pos k j), mul_assoc, ← pow_add,
    Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]

open Asymptotics in
/-- Every truncation has a uniform remainder of the next order, in all directions. -/
theorem kernel_expansion (k : ℕ) :
    (fun z : ℂ => kernel (1-z) - ∑ j ∈ range k, layer j z) =O[𝓝 0] (fun z => z^k) := by
  let c := fun n => (layer (n+k) (((1/2 : ℝ) : ℂ))).re
  have h : Summable c := (summable_nat_add_iff (f := fun n => (layer n ((1/2 : ℝ) : ℂ)).re) k).mpr
    (Complex.hasSum_re (hasSum_layer (z := ((1/2 : ℝ) : ℂ)) (by norm_num))).summable
  apply IsBigO.of_bound ((∑' n, c n) * 2^k)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1/2)] with z hz
  have hz' : ‖z‖ < 1/2 := by simpa using hz
  have tail : HasSum (fun n => layer (n+k) z) (kernel (1-z) - ∑ j ∈ range k, layer j z) := by
    rw [hasSum_nat_add_iff (f := fun n => layer n z) k, sub_add_cancel]
    exact hasSum_layer (by linarith)
  rw [norm_pow, mul_assoc]
  apply tail.norm_le_of_bounded (h.hasSum.mul_right _)
  intro n
  refine (norm_layer_le _ _).trans ?_
  have pos : 0 ≤ (layer (n+k) 1).re := by
    simp only [layer, map_one, one_pow, mul_one, re_sum, ofReal_re]
    exact sum_nonneg fun j _ => (coeff_pos _ _).le
  have eq : c n = (1/2 : ℝ)^(n+k) * (layer (n+k) 1).re := by
    simpa only [c,mul_one, ← ofReal_pow, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      using congrArg Complex.re (layer_smul (n+k) (1/2) 1)
  rw [eq, pow_add, pow_add]
  calc
    _ ≤ (layer (n+k) 1).re * ((1/2)^n * ‖z‖^k) := by gcongr
    _ = _ := by simp only [div_pow, one_pow]; field_simp

end
end Max.Hypotheses.PolyMax.Meridian.Layers
