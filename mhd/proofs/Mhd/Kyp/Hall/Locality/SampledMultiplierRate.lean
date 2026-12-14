import Mhd.Kyp.Hall.Locality.SampledMultiplier
import Mhd.Kyp.Hall.Locality.SampledPrice
import Mhd.Kyp.Hall.Locality.RateLimit

/-!
# Strict rate at a fixed degree offset

The exact Chebyshev margin gives a sufficient rate at either radius
parity. For a fixed positive offset h its cubic coefficient is 5/(2π³h).
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Filter Topology

variable {m h R : ℕ}

/-- Rate obtained by spending h degrees beyond the first strict pass. -/
def multiplierRate (m h : ℕ) :=
  let z := sinh (h*arsinh (tan (π/m)))
  5*√(1+2*z^2)/(2*sin (π/m)^2*z)

private theorem sine_pos (hm : 3 ≤ m) : 0 < sin (π/m) := by
  have hp : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  exact sin_pos_of_pos_of_lt_pi (div_pos pi_pos (zero_lt_one.trans hp)) (div_lt_self pi_pos hp)

/-- Both radius parities admit the same strict witness. -/
theorem multiplierRate_mem (hm : 3 ≤ m) (hh : 0 < h) (hr : 2*(scalarDegree m+h) ≤ R) :
    multiplierRate m h ∈ localStrictRates m R := by
  have hm' : 0 < m := by omega
  have hs := sine_pos hm
  have ht := tan_pos_of_pos_of_lt_pi_div_two (show 0 < π/m by positivity)
    (div_lt_div_of_pos_left pi_pos (by norm_num) (by exact_mod_cast (show 2 < m by omega)))
  let z := sinh (h*arsinh (tan (π/m)))
  have hz : 0 < z := sinh_pos_iff.mpr (mul_pos (by positivity) (arsinh_pos_iff.mpr ht))
  have hp : 0 < multiplierRate m h := by change 0 < 5*√(1+2*z^2)/(2*sin (π/m)^2*z); positivity
  have he : 2*z^2/(1+2*z^2) < 1-6*bestError m (scalarDegree m+h) := by
    have hu := degreeAt_multiplier_slack hm (by norm_num : (0:ℝ) < 1/6) h
    rw [mul_assoc,cosh_two_mul,cosh_sq',show degreeAt m (1/6) = scalarDegree m from rfl] at hu
    change 1 - (1+z^2+z^2)⁻¹ < _ at hu
    rw [show 2*z^2/(1+2*z^2) = 1 - (1+z^2+z^2)⁻¹ by field_simp; ring]
    convert hu using 1
    ring
  have hc : 25 ≤ 2*scaledCost m (scalarDegree m+h) (multiplierRate m h) := by
    rw [scaledCost,← mul_assoc]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he.le (by positivity))
    change 25 = 2*(5*√(1+2*z^2)/(2*sin (π/m)^2*z)*sin (π/m)^2)^2*(2*z^2/(1+2*z^2))
    rw [mul_pow,div_pow,mul_pow,sq_sqrt (by positivity)]
    field_simp
    ring
  obtain ⟨hl,inst,B,hB,ha,hf⟩ := cost_sufficient hm hp hc
  exact ⟨hl,inst,B,fun i j hij => hB i j (hr.trans_lt hij),ha,hf⟩

/-- At one extra degree the rate needs only the first sine. -/
theorem multiplierRate_one (hm : 3 ≤ m) :
    multiplierRate m 1 = 5*√(1+sin (π/m)^2)/(2*sin (π/m)^3) := by
  have hm' : 0 < m := by omega
  have hc : 0 < cos (π/m) := cos_pos_of_mem_Ioo
    ⟨by linarith only [pi_pos,show 0 < π/m by positivity],
      div_lt_div_of_pos_left pi_pos (by norm_num) (by exact_mod_cast (show 2 < m by omega))⟩
  have hs := sine_pos hm
  have he : 1+2*tan (π/m)^2 = (1+sin (π/m)^2)/cos (π/m)^2 := by
    rw [tan_eq_sin_div_cos,div_pow]
    field_simp
    linarith only [sin_sq_add_cos_sq (π/m)]
  simp only [multiplierRate,Nat.cast_one,one_mul,sinh_arsinh,he,
    sqrt_div (by positivity : 0 ≤ 1+sin (π/m)^2),sqrt_sq hc.le]
  rw [tan_eq_sin_div_cos]
  field_simp

theorem scalarDegree_successor_rate (hm : 3 ≤ m) (hr : 2*scalarDegree m+2 ≤ R) :
    5*√(1+sin (π/m)^2)/(2*sin (π/m)^3) ∈ localStrictRates m R := by
  rw [← multiplierRate_one hm]
  exact multiplierRate_mem hm (by decide) (by omega)

/-- Sharp asymptotic coefficient for this particular construction. -/
theorem multiplierRate_limit (hh : 0 < h) :
    Tendsto (fun m : ℕ => multiplierRate m h/(m:ℝ)^3) atTop (𝓝 (5/(2*π^3*h))) := by
  let f x := sinh (h*arsinh (tan x))
  have hd : HasDerivAt f (h:ℝ) 0 := by
    simpa [f] using (((hasDerivAt_tan (x := 0) (by simp)).arsinh).const_mul (h:ℝ)).sinh
  have hp : Tendsto (fun m : ℕ => π/m) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat π,?_⟩
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact (show π/m ≠ 0 by positivity)
  have hf : Tendsto (fun m : ℕ => f (π/m)*m) atTop (𝓝 (h*π)) := by
    refine ((hd.tendsto_slope_zero.comp hp).mul_const π).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp only [Function.comp_apply,zero_add,show f 0 = 0 by simp [f],sub_zero,smul_eq_mul]
    field_simp
  have hu : Tendsto (fun m : ℕ => f (π/m)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,show f 0 = 0 by simp [f]] using
      hd.continuousAt.tendsto.comp (tendsto_const_div_atTop_nhds_zero_nat π)
  have hn := ((((hu.pow 2).const_mul 2).const_add 1).sqrt).const_mul 5
  have hb := hn.div (((scaled_sine_limit.pow 2).const_mul 2).mul hf) (by positivity)
  rw [show 2*π^2*(h*π) = 2*π^3*h by ring] at hb
  norm_num only [zero_pow (by decide : 2 ≠ (0:ℕ)),mul_zero,add_zero,sqrt_one,mul_one] at hb
  refine hb.congr fun m => ?_
  simp only [multiplierRate,f,Pi.div_apply]
  rw [div_div]
  congr 1
  ring

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
