import Mhd.Hall.Layer.Propagation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Sharpness of the inverse perturbation bound

On a single positive mode, a unit shift of the eigenvalue reverses the
trajectory at time π. The reciprocal shift can be arbitrarily small.
-/

namespace Mhd.HallLayer.CutoffSharpness

open Filter Propagation
open scoped Real InnerProductSpace

noncomputable section

def op (a : ℝ) : ℂ →L[ℂ] ℂ := (a : ℂ) • ContinuousLinearMap.id ℂ ℂ

def energy (a : ℝ) (x : ℂ) : ℝ := (⟪x, op a x⟫_ℂ).re

/-- Reciprocal scaling is zero on the kernel. -/
def gap (a b : ℝ) : ℝ := ‖op b⁻¹ - op a⁻¹‖

def wave (a : ℝ) (x : ℂ) (t : ℝ) : ℂ := Complex.exp (↑(a * t) * Complex.I) * x

theorem symmetric (a : ℝ) : (op a).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪(a : ℂ) • x, y⟫_ℂ = ⟪x, (a : ℂ) • y⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]

theorem energy_eq (a : ℝ) (x : ℂ) : energy a x = a * ‖x‖ ^ 2 := by
  change (⟪x, (a : ℂ) • x⟫_ℂ).re = _
  rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, ← inner_self_eq_norm_sq (𝕜 := ℂ) x]
  rfl

theorem positive {a : ℝ} (ha : 0 < a) {x : ℂ} (hx : x ≠ 0) : 0 < energy a x := by
  rw [energy_eq]
  exact mul_pos ha (pow_pos (norm_pos_iff.mpr hx) 2)

theorem reciprocal {a : ℝ} (ha : a ≠ 0) (x : ℂ) :
    op a⁻¹ (op a x) = x ∧ op a (op a⁻¹ x) = x := by
  simp [op, ha]

theorem gap_eq (a b : ℝ) : gap a b = |1 / a - 1 / b| := by
  rw [gap, norm_sub_rev, op, op, ← sub_smul _ _ (ContinuousLinearMap.id ℂ ℂ),
    norm_smul, ContinuousLinearMap.norm_id, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, one_div, one_div]

theorem wave_flow (a : ℝ) (x : ℂ) : Flow (op a).toLinearMap 1 (wave a x) := by
  intro t
  have h := ((((hasDerivAt_id' t).const_mul a).ofReal_comp.mul_const Complex.I).cexp.mul_const x)
  convert! h using 1
  simp only [op, ContinuousLinearMap.coe_coe, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, wave, Complex.ofReal_one, mul_one]
  ring

@[simp] theorem wave_zero (a : ℝ) (x : ℂ) : wave a x 0 = x := by
  simp [wave]

theorem separation (a : ℝ) (x : ℂ) :
    ‖wave a x π - wave (a + 1) x π‖ = 2 * ‖x‖ := by
  have h : wave (a + 1) x π = -wave a x π := by
    simp [wave, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  rw [h, sub_neg_eq_add, ← two_mul, norm_mul, wave, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  norm_num

private theorem inverse_shift {k : ℝ} (hk : 0 < k) :
    0 < gap (k ^ 2) (k ^ 2 + 1) ∧ gap (k ^ 2) (k ^ 2 + 1) ≤ 1 / k ^ 4 := by
  have h : 1 / k ^ 2 - 1 / (k ^ 2 + 1) = 1 / (k ^ 2 * (k ^ 2 + 1)) := by
    field_simp
    ring
  rw [gap_eq, h, abs_of_pos (by positivity)]
  refine ⟨by positivity, one_div_le_one_div_of_le (by positivity) ?_⟩
  nlinarith [sq_nonneg k]

private theorem power_le {k η p : ℝ} (hk : 0 < k) (hη : 0 ≤ η)
    (h : η ≤ 1 / k ^ 4) (hp : 0 ≤ p) : η ^ p ≤ 1 / k ^ (4 * p) := by
  refine (Real.rpow_le_rpow hη h hp).trans_eq ?_
  rw [one_div, Real.inv_rpow (by positivity), one_div, ← Real.rpow_natCast_mul hk.le]
  norm_num

/-- Unit reference energy, unit frequency shift and a half turn at time π. -/
theorem sharp_family {k : ℝ} (hk : 0 < k) :
    ∃ u v : ℝ → ℂ,
      Flow (op (k ^ 2)).toLinearMap 1 u ∧ Flow (op (k ^ 2 + 1)).toLinearMap 1 v ∧
      u 0 = 1 / (k : ℂ) ∧ v 0 = u 0 ∧ energy (k ^ 2) (u 0) = 1 ∧
      0 < gap (k ^ 2) (k ^ 2 + 1) ∧ gap (k ^ 2) (k ^ 2 + 1) ≤ 1 / k ^ 4 ∧
      ‖u π - v π‖ = 2 / k ∧ 2 * gap (k ^ 2) (k ^ 2 + 1) ^ (1 / 4 : ℝ) ≤ ‖u π - v π‖ := by
  let x := 1 / (k : ℂ)
  have hx : ‖x‖ = 1 / k := by
    unfold x
    rw [norm_div, norm_one, Complex.norm_of_nonneg hk.le]
  obtain ⟨hpos, hle⟩ := inverse_shift hk
  refine ⟨wave _ x, wave _ x, wave_flow _ _, wave_flow _ _, wave_zero _ _,
    by simp, ?_, hpos, hle, ?_, ?_⟩
  · rw [wave_zero, energy_eq, hx]
    field_simp
  · rw [separation, hx]
    ring
  · rw [separation, hx]
    have h := power_le hk hpos.le hle (by norm_num : (0 : ℝ) ≤ 1 / 4)
    norm_num at h
    simpa using mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)

private theorem small_gap {δ k : ℝ} (hδ : 0 < δ) (hk : 1 < k) (h : 1 / δ < k) :
    gap (k ^ 2) (k ^ 2 + 1) < δ := by
  have hk' : 0 < k := by linarith
  apply (inverse_shift hk').2.trans_lt
  exact (one_div_lt (by positivity) hδ).mpr
    (h.trans_le (by simpa using pow_le_pow_right₀ hk.le (by decide : 1 ≤ 4)))

/-- No larger exponent works uniformly, even locally at zero inverse error. -/
theorem larger_power_fails {p δ : ℝ} (hp : 1 / 4 < p) (hδ : 0 < δ) (C : ℝ) :
    ∃ (a : ℝ) (u v : ℝ → ℂ), 0 < a ∧
      Flow (op a).toLinearMap 1 u ∧ Flow (op (a + 1)).toLinearMap 1 v ∧
      v 0 = u 0 ∧ energy a (u 0) = 1 ∧ 0 < gap a (a + 1) ∧ gap a (a + 1) < δ ∧
      C * gap a (a + 1) ^ p < ‖u π - v π‖ := by
  have ht := (tendsto_rpow_atTop (by linarith : 0 < 4 * p - 1)).comp
    tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hC⟩ := ((tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (max 1 (1 / δ)))).and (ht.eventually (eventually_gt_atTop C))).exists
  obtain ⟨hn₁, hnδ⟩ := max_lt_iff.mp hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  obtain ⟨u, v, hu, hv, _, he, hen, hpos, hle, hdist, _⟩ := sharp_family hn₀
  refine ⟨(n : ℝ) ^ 2, u, v, by positivity, hu, hv, he, hen, hpos,
    small_gap hδ hn₁ hnδ, ?_⟩
  rw [hdist]
  change C < (n : ℝ) ^ (4 * p - 1) at hC
  have hr := Real.rpow_pos_of_pos hn₀ (4 * p)
  calc
    _ < (n : ℝ) ^ (4 * p - 1) * gap ((n : ℝ) ^ 2) ((n : ℝ) ^ 2 + 1) ^ p :=
      mul_lt_mul_of_pos_right hC (Real.rpow_pos_of_pos hpos _)
    _ ≤ (n : ℝ) ^ (4 * p - 1) * (1 / (n : ℝ) ^ (4 * p)) :=
      mul_le_mul_of_nonneg_left (power_le hn₀ hpos.le hle (by linarith)) (by positivity)
    _ = 1 / (n : ℝ) := by rw [Real.rpow_sub hn₀, Real.rpow_one]; field_simp
    _ < 2 / (n : ℝ) := by gcongr; norm_num

/-- Unit mass norm alone admits no vanishing modulus of continuity. -/
theorem unit_norm_fails {δ : ℝ} (hδ : 0 < δ) :
    ∃ (a : ℝ) (u v : ℝ → ℂ), 0 < a ∧
      Flow (op a).toLinearMap 1 u ∧ Flow (op (a + 1)).toLinearMap 1 v ∧
      v 0 = u 0 ∧ ‖u 0‖ = 1 ∧ 0 < gap a (a + 1) ∧ gap a (a + 1) < δ ∧
      ‖u π - v π‖ = 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (1 / δ))
  obtain ⟨hn₁, hnδ⟩ := max_lt_iff.mp hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  refine ⟨(n : ℝ) ^ 2, wave _ 1, wave _ 1, by positivity, wave_flow _ _, wave_flow _ _,
    by simp, by simp, (inverse_shift hn₀).1, small_gap hδ hn₁ hnδ, ?_⟩
  simp [separation]

/-- A positive odd eigenvalue in place of a zero mode defeats every
reference-energy bound, even with arbitrarily close pseudoinverses. -/
theorem missing_kernel_fails {δ : ℝ} (hδ : 0 < δ) :
    ∃ (b : ℝ) (u v : ℝ → ℂ), 0 < b ∧
      Flow (op 0).toLinearMap 1 u ∧ Flow (op b).toLinearMap 1 v ∧
      u 0 = 1 ∧ v 0 = u 0 ∧ energy 0 (u 0) = 0 ∧
      0 < gap 0 b ∧ gap 0 b < δ ∧ ‖u π - v π‖ = 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  let b : ℝ := 2 * n + 1
  have hb : 0 < b := by unfold b; positivity
  have hg : gap 0 b = 1 / b := by
    rw [gap_eq, div_zero, zero_sub, abs_neg, abs_of_pos (by positivity)]
  have hv : wave b 1 π = -1 := by
    have he : (↑(b * π) : ℂ) * Complex.I =
        (n : ℂ) * (2 * π * Complex.I) + π * Complex.I := by
      unfold b
      push_cast
      ring
    rw [wave, he, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I,
      Complex.exp_pi_mul_I, one_pow, one_mul, mul_one]
  refine ⟨b, wave 0 1, wave b 1, hb, wave_flow _ _, wave_flow _ _, by simp, by simp,
    by simp [energy_eq], ?_, ?_, ?_⟩
  · rw [hg]
    positivity
  · rw [hg, one_div_lt hb hδ]
    unfold b
    linarith
  · rw [hv, show wave 0 1 π = 1 by simp [wave], sub_neg_eq_add, one_add_one_eq_two,
      Complex.norm_two]

end

end Mhd.HallLayer.CutoffSharpness
