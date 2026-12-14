import Mhd.Kyp.Hall.Locality.SampledInverse
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Exact Chebyshev gain for extra degrees

The exterior Chebyshev value gives a common improvement for both
grid parities. The strict slack at the first passing degree survives
any integer offset, even when rounding leaves little initial slack.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Filter Topology Real Polynomial Polynomial.Chebyshev

variable {m d : ℕ} {η ξ : ℝ}

private theorem chebyshev_cosh (x : ℝ) (h : ℕ) :
    (T ℝ h).eval (1+2*x^2) = cosh (2*h*arsinh x) := by
  rw [show 1+2*x^2 = cosh (2*arsinh x) by
    rw [cosh_two_mul,cosh_sq',sinh_arsinh]; ring, T_real_cosh]
  push_cast
  congr 1
  ring

/-- The exact multiplier bound includes degrees at or beyond the vanishing threshold. -/
theorem bestError_multiplier (hm : 3 ≤ m) (d h : ℕ) :
    bestError m (d+h) * cosh (2*h*arsinh (tan (π/m))) ≤ bestError m d := by
  by_contra! he
  have hp := boost_chebyshev hm (passes_iff_error_or_empty.mpr (Or.inr he)) h
  rw [chebyshev_cosh,mul_div_cancel_right₀ _ (cosh_pos _).ne',passes_iff_error_or_empty] at hp
  exact hp.elim (by omega) (lt_irrefl _)

/-- Strict passing yields a strict gain at every offset. -/
theorem degreeAt_multiplier_slack (hm : 3 ≤ m) (hη : 0 < η) (h : ℕ) :
    1 - (cosh (2*h*arsinh (tan (π/m))))⁻¹ <
      1 - bestError m (degreeAt m η+h)/η := by
  apply sub_lt_sub_left
  rw [div_lt_iff₀ hη,inv_mul_eq_div,lt_div_iff₀ (cosh_pos _)]
  exact (bestError_multiplier hm _ h).trans_lt
    ((passes_iff_error hη).mp (passes_degreeAt m hη))

/-- One extra degree at tolerance 1/6, with the margin in sine coordinates. -/
theorem scalarDegree_successor_slack (hm : 3 ≤ m) :
    2*sin (π/m)^2/(1+sin (π/m)^2) < 1-6*bestError m (scalarDegree m+1) := by
  have hm' : 0 < m := by omega
  have hc : 0 < cos (π/m) := cos_pos_of_mem_Ioo
    ⟨by linarith only [pi_pos,show 0 < π/m by positivity],
      div_lt_div_of_pos_left pi_pos (by norm_num) (by exact_mod_cast (show 2 < m by omega))⟩
  have he : 2*sin (π/m)^2/(1+sin (π/m)^2) = 1 - (cosh (2*1*arsinh (tan (π/m))))⁻¹ := by
    rw [mul_one,cosh_two_mul,cosh_sq',sinh_arsinh,tan_eq_sin_div_cos,div_pow]
    field_simp
    linear_combination 2*sin (π/m)^2 * (sin_sq_add_cos_sq (π/m))
  rw [he,show 6*bestError m (scalarDegree m+1) = bestError m (degreeAt m (1/6)+1)/(1/6) by
    change 6*bestError m (scalarDegree m+1) = bestError m (scalarDegree m+1)/(1/6)
    ring]
  simpa only [Nat.cast_one] using degreeAt_multiplier_slack hm (by norm_num : (0:ℝ) < 1/6) 1

/-- The argument of the hyperbolic cosine scales with twice the added degree. -/
theorem multiplier_argument_limit {M H : ℕ → ℕ} {t : ℝ} (hm : Tendsto M atTop atTop)
    (ht : Tendsto (fun i => 2*(H i:ℝ)/M i) atTop (𝓝 t)) :
    Tendsto (fun i => 2*(H i:ℝ)*arsinh (tan (π/M i))) atTop (𝓝 (π*t)) := by
  have hd : HasDerivAt (fun x => arsinh (tan x)) 1 0 := by
    simpa using (hasDerivAt_tan (x := 0) (by simp)).arsinh
  have hp : Tendsto (fun i => π/M i) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(tendsto_const_div_atTop_nhds_zero_nat π).comp hm,?_⟩
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with i hi
    exact (show π/M i ≠ 0 by positivity)
  have hh := (ht.const_mul π).mul (hd.tendsto_slope_zero.comp hp)
  rw [mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply,zero_add,tan_zero,arsinh_zero,sub_zero,smul_eq_mul]
  field_simp

/-- In inverse coordinates, the exact gain applies throughout the closed bandwidth interval. -/
theorem bandwidth_multiplier (hη : 0 ≤ η) (h : η ≤ ξ) (hξ : ξ ≤ 1) :
    η * cosh (π*(bandwidth η-bandwidth ξ)) ≤ ξ := by
  rcases hη.eq_or_lt with rfl|hp
  · simpa using h
  have hξ' := hp.trans_le h
  let H (m : ℕ) := degreeAt m η - degreeAt m ξ
  have he (m : ℕ) : degreeAt m ξ + H m = degreeAt m η :=
    Nat.add_sub_of_le ((passes_degreeAt m hp).relax h).degree_le
  have ht : Tendsto (fun m : ℕ => 2*(H m:ℝ)/m) atTop (𝓝 (bandwidth η-bandwidth ξ)) := by
    refine ((bandwidth_limit hp).sub (bandwidth_limit hξ')).congr fun m => ?_
    rw [← he m,Nat.cast_add]
    ring
  have ha := multiplier_argument_limit (M := id) tendsto_id ht
  have hb := bestError_limit (M := id) (D := fun m => degreeAt m η)
    ⟨hp.le,h.trans hξ⟩ tendsto_id (Eventually.of_forall fun m => (passes_full_at m hp).degree_le)
    (bandwidth_limit hp)
  refine le_of_tendsto (hb.mul ((continuous_cosh.tendsto _).comp ha)) ?_
  filter_upwards [eventually_ge_atTop 3] with m hm
  have hg := bestError_multiplier hm (degreeAt m ξ) (H m)
  rw [he] at hg
  exact hg.trans ((passes_iff_error hξ').mp (passes_degreeAt m hξ')).le

/-- The limiting relative slack above the critical fraction. -/
theorem fraction_multiplier_slack (hη : 0 ≤ η) (h : η ≤ 1/6) :
    1 - (cosh (π*(bandwidth η-fraction)))⁻¹ ≤ 1-6*η := by
  have hg := bandwidth_multiplier hη h (by norm_num)
  rw [bandwidth_sixth] at hg
  apply sub_le_sub_left
  rw [← one_div,le_div_iff₀ (cosh_pos _)]
  linarith only [hg]

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
