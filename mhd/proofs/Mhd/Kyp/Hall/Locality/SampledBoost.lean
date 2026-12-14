import Mhd.Kyp.Hall.Locality.SampledBoostScalar
import Mhd.Kyp.Hall.Locality.SampledLimit

/-!
# A finite rate at a prescribed distance above the sampled threshold

At zero contrast, h extra scalar degrees cost two sites each. They give
a strict witness at rate m³/(4h) for 1 ≤ h ≤ m/2. When h ≤ m/6,
m³/(8h) suffices. Both estimates hold at the least passing degree
without a lower bound on the original strict margin.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Mhd.HallCycle

variable {m d h : ℕ} {l : ℝ}

/-- A sufficient rate budget at any passing degree. No upper bound
on the number of extra degrees is needed here. -/
theorem strict_boost_of_budget (hm : 3 ≤ m) (hp : Passes m d) (hh : 0 < h) (hl : 0 < l)
    (ht : 25*(1+18*((h:ℝ)/m)^2) ≤ 36*((h:ℝ)/m*l*sin (π/m)^2)^2) :
    l ∈ localStrictRates m (2*(d+h)) := by
  haveI : NeZero (2*m) := ⟨by omega⟩
  let r := (h:ℝ)/m
  have hr : 0 < r := by unfold r; positivity
  let η := 1/6/(1+18*r^2)
  have he : η < 1/6 := div_lt_self (by norm_num) (by simpa using
    (show 0 < 18*r^2 by positivity))
  have ht' : 5/2 ≤ (1-6*η)/5*(l*sin (π/m)^2)^2 := by
    change 25*(1+18*r^2) ≤ 36*(r*l*sin (π/m)^2)^2 at ht
    unfold η
    field_simp
    linarith only [ht]
  obtain ⟨a,ha,hb⟩ := boost_at hm hp h
  exact ⟨hl,inferInstance,strict_of_primal hm ⟨ha,fun i => (hb i).le⟩ he hl ht'⟩

private theorem sine_monotone {k : ℝ} (hk : 1 ≤ k) (hm : k ≤ m) :
    (k*sin (π/k))^2 ≤ ((m:ℝ)*sin (π/m))^2 := by
  have hk' : 0 < k := by linarith only [hk]
  have hm' := hk'.trans_le hm
  have hπ : π/k ∈ Set.Icc (0:ℝ) π :=
    ⟨by positivity,div_le_self pi_pos.le hk⟩
  have ht := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl,pi_pos.le⟩ hπ
    (sub_nonneg.mpr ((div_le_one hm').mpr hm)) (by positivity) (sub_add_cancel _ _)
  simp only [smul_eq_mul,mul_zero,zero_add,sin_zero] at ht
  rw [show k/m*(π/k) = π/m by field_simp,← mul_div_right_comm,div_le_iff₀ hm',mul_comm
    (sin _)] at ht
  exact pow_le_pow_left₀ (mul_nonneg hk'.le (sin_nonneg_of_nonneg_of_le_pi hπ.1 hπ.2)) ht 2

private theorem sufficient_ratio (hm : 3 ≤ m) (hh : 0 < h) {c : ℝ} (hc : 0 < c)
    (ht : 25*(1+18*((h:ℝ)/m)^2) ≤ 36*(((m:ℝ)*sin (π/m))^2/c)^2) :
    (m:ℝ)^3/(c*h) ∈ localStrictRates m (2*(scalarDegree m+h)) := by
  have hm' : 0 < m := by omega
  apply strict_boost_of_budget hm (passes_min m) hh (by positivity)
  rwa [show (h:ℝ)/m*((m:ℝ)^3/(c*h))*sin (π/m)^2 = ((m:ℝ)*sin (π/m))^2/c by field_simp]

/-- Each additional pair of sites buys a quantitative margin, even
when the original passing polynomial is arbitrarily close to 1/6. -/
theorem strict_boost (hm : 3 ≤ m) (hh : 0 < h) (hu : h ≤ m/2) :
    (m:ℝ)^3/(4*h) ∈ localStrictRates m (2*(scalarDegree m+h)) := by
  apply sufficient_ratio hm hh (by norm_num)
  rcases hm.eq_or_lt with hm|hm
  · subst m
    have : h = 1 := by omega
    norm_num [this,mul_pow,div_pow,sq_sqrt]
  have hs := sine_monotone (by norm_num : (1:ℝ) ≤ 4)
    (show (4:ℝ) ≤ m by exact_mod_cast (show 4 ≤ m by omega))
  rw [sin_pi_div_four,mul_pow,div_pow,sq_sqrt (by norm_num)] at hs
  have hr : (h:ℝ)/m ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact_mod_cast (show h*2 ≤ m by omega)
  linarith only [pow_le_pow_left₀ (by positivity) hr 2,pow_le_pow_left₀ (by norm_num) hs 2]

/-- A smaller rate in the regime of at most m/6 extra degrees. -/
theorem strict_boost_small (hm : 3 ≤ m) (hh : 0 < h) (hu : h ≤ m/6)
    (hl : (m:ℝ)^3/(8*h) ≤ l) :
    l ∈ localStrictRates m (2*(scalarDegree m+h)) := by
  have hm' : 0 < m := by omega
  apply strict_boost_of_budget hm (passes_min m) hh (lt_of_lt_of_le (by positivity) hl)
  have hb : ((m:ℝ)*sin (π/m))^2/8 ≤ h/(m:ℝ)*l*sin (π/m)^2 := by
    have e : ((m:ℝ)*sin (π/m))^2/8 = h/(m:ℝ)*((m:ℝ)^3/(8*h))*sin (π/m)^2 := by
      field_simp
    rw [e]
    gcongr
  have hs := sine_monotone (by norm_num : (1:ℝ) ≤ 6)
    (show (6:ℝ) ≤ m by exact_mod_cast (show 6 ≤ m by omega))
  rw [sin_pi_div_six] at hs
  have hr : (h:ℝ)/m ≤ 1/6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact_mod_cast (show h*6 ≤ m by omega)
  have ht : (9:ℝ)/8 ≤ h/(m:ℝ)*l*sin (π/m)^2 := by linarith only [hs,hb]
  linarith only [pow_le_pow_left₀ (by positivity) hr 2,pow_le_pow_left₀ (by norm_num) ht 2]

/-- A rate coefficient independent of the unknown sampled margin.
Choose h by rounding up a quarter of the extra radius budget. -/
theorem strict_at_fraction {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/3) (hm : 8 ≤ δ*m) :
    ∃ R : ℕ, (R:ℝ) ≤ (fraction+δ)*m ∧
      (m:ℝ)^2/(2*δ) ∈ localStrictRates m R := by
  have hδ := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg m)
  have hm' : 3 ≤ m := by exact_mod_cast (show (3:ℝ) ≤ m by linarith only [hm,hδ])
  let h := ⌈δ*m/4⌉₊
  have lo : δ*m/4 ≤ (h:ℝ) := Nat.le_ceil _
  have hi : (h:ℝ) < δ*m/4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hp : 0 < h := by exact_mod_cast (show (0:ℝ) < h by linarith only [lo,hm])
  have h₆ : h ≤ m/6 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    exact_mod_cast (show (h:ℝ)*6 ≤ m by linarith only [hi,hm,hδ])
  refine ⟨_,?_,strict_boost_small hm' hp h₆ ?_⟩
  · have hf := (div_le_iff₀ (by positivity : 0 < (m:ℝ))).mp
      (fraction_bounds (by omega : 0 < m)).1
    push_cast
    linarith only [hf,hi,hm]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left lo (sq_nonneg (m:ℝ))]

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
