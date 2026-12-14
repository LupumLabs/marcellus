import Mhd.Hall.Layer.CutoffSharpness
import Mhd.Hall.Layer.InverseTransfer
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Sharpness for matching midpoint steps

At fixed frequencies the Cayley powers converge to the two exact flows.
Each strict separation persists on every sufficiently fine partition.
-/

namespace Mhd.HallLayer.MidpointSharpness

open CutoffSharpness Filter Propagation
open scoped Real Topology

noncomputable section

variable {a b : ℝ}

private theorem injective (ha : 0 < a) : Function.Injective (op a) :=
  Function.LeftInverse.injective (g := op a⁻¹) fun x ↦ (reciprocal ha.ne' x).1

private theorem nonnegative (ha : 0 < a) : (op a).toLinearMap.IsPositive := by
  refine ⟨symmetric a, fun x ↦ ?_⟩
  rw [symmetric a x x]
  change 0 ≤ energy a x
  rw [energy_eq]
  positivity

theorem inverse_eq (ha : 0 < a) (hA : (op a).toLinearMap.IsPositive) (x : ℂ) :
    SpectralCut.inverse hA x = op a⁻¹ x := by
  have h := SpectralCut.reinvert hA (op a⁻¹ x)
  apply injective ha
  simpa only [ContinuousLinearMap.coe_coe, (reciprocal ha.ne' x).2] using h

/-- The scalar operator norm is admissible in the spectral comparison. -/
theorem comparison (ha : 0 < a) (hb : 0 < b) :
    SpectralCut.Comparison (op a).toLinearMap (op b).toLinearMap (gap a b) := by
  refine ⟨nonnegative ha, nonnegative hb, ?_, norm_nonneg _, fun x ↦ ?_⟩
  · exact (LinearMap.ker_eq_bot.mpr (injective ha)).trans
      (LinearMap.ker_eq_bot.mpr (injective hb)).symm
  · rw [LinearMap.sub_apply, inverse_eq hb, inverse_eq ha]
    exact (op b⁻¹ - op a⁻¹).le_opNorm x

def cayley (a h : ℝ) (x : ℂ) (n : ℕ) : ℂ :=
  ((1 + ↑(a * h / 2) * Complex.I) / (1 - ↑(a * h / 2) * Complex.I)) ^ n * x

private theorem denom (r : ℝ) : 1 - (r : ℂ) * Complex.I ≠ 0 := by
  intro h
  simpa using congrArg Complex.re h

theorem cayley_steps (a h : ℝ) (x : ℂ) : Steps (op a).toLinearMap h (cayley a h x) := by
  intro n
  let z := (↑(a * h / 2) : ℂ) * Complex.I
  have hd : 1 - z ≠ 0 := denom _
  have he : cayley a h x (n + 1) = (1 + z) / (1 - z) * cayley a h x n := by
    rw [cayley, pow_succ', mul_assoc]
    rfl
  rw [he]
  change _ = Complex.I * h * (a * ((2 : ℂ)⁻¹ * _))
  have hz : z = Complex.I * h * a / 2 := by unfold z; push_cast; ring
  field_simp
  rw [hz]
  ring

@[simp] theorem cayley_zero (a h : ℝ) (x : ℂ) : cayley a h x 0 = x := by
  simp [cayley]

theorem cayley_limit (a t : ℝ) (x : ℂ) :
    Tendsto (fun n : ℕ ↦ cayley a (t / n) x n) atTop (𝓝 (wave a x t)) := by
  let z := (↑(a * t / 2) : ℂ) * Complex.I
  have h := ((Complex.tendsto_one_add_div_pow_exp z).div
    (Complex.tendsto_one_add_div_pow_exp (-z)) (Complex.exp_ne_zero _)).mul_const x
  have he : z - -z = ↑(a * t) * Complex.I := by unfold z; push_cast; ring
  rw [← Complex.exp_sub, he] at h
  refine h.congr fun n ↦ ?_
  have hz : z / n = ↑(a * (t / n) / 2) * Complex.I := by
    unfold z
    push_cast
    ring
  rw [Pi.div_apply, cayley, div_pow, neg_div, hz, sub_eq_add_neg]

private theorem flow_value {u : ℝ → ℂ} (hu : Flow (op a).toLinearMap 1 u) (t : ℝ) :
    wave a (u 0) t = u t := by
  have h : Flow (op a).toLinearMap 1 (fun s ↦ wave a (u 0) s - u s) := by
    intro s
    rw [map_sub, smul_sub]
    exact (wave_flow a (u 0) s).sub (hu s)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by simpa using h.norm_eq (symmetric a) t))

/-- Both trajectories start at x and take the same n steps to time π. -/
def Exceeds (a b : ℝ) (x : ℂ) (L : ℝ) (n : ℕ) : Prop :=
  ∃ (h : ℝ) (u v : ℕ → ℂ), 0 < h ∧ n * h = π ∧
    Steps (op a).toLinearMap h u ∧ Steps (op b).toLinearMap h v ∧
    u 0 = x ∧ v 0 = x ∧ L < ‖u n - v n‖

theorem eventual_excess {u v : ℝ → ℂ} {L : ℝ}
    (hu : Flow (op a).toLinearMap 1 u) (hv : Flow (op b).toLinearMap 1 v)
    (he : v 0 = u 0) (hL : L < ‖u π - v π‖) :
    ∀ᶠ n in atTop, Exceeds a b (u 0) L n := by
  have ht := ((cayley_limit a π (u 0)).sub (cayley_limit b π (v 0))).norm
  rw [flow_value hu, flow_value hv] at ht
  filter_upwards [eventually_gt_atTop 0, ht.eventually_const_lt hL] with n hn hd
  refine ⟨π / n, cayley _ _ (u 0), cayley _ _ (v 0), by positivity, ?_,
    cayley_steps _ _ _, cayley_steps _ _ _, by simp, by simp [he], hd⟩
  exact mul_div_cancel₀ π (by positivity)

/-- Even with unit form energy and the common-kernel comparison, any larger
power fails for all sufficiently large step counts on a fixed pair of modes. -/
theorem larger_power_fails {p δ : ℝ} (hp : 1 / 4 < p) (hδ : 0 < δ) (C : ℝ) :
    ∃ (a : ℝ) (x : ℂ), 0 < a ∧
      SpectralCut.Comparison (op a).toLinearMap (op (a + 1)).toLinearMap (gap a (a + 1)) ∧
      SpectralCut.energy (op a).toLinearMap x = 1 ∧ 0 < gap a (a + 1) ∧ gap a (a + 1) < δ ∧
      ∀ᶠ n in atTop, Exceeds a (a + 1) x (C * gap a (a + 1) ^ p) n := by
  obtain ⟨a, u, v, ha, hu, hv, he, hen, hpos, hlt, hd⟩ :=
    CutoffSharpness.larger_power_fails hp hδ C
  exact ⟨a, u 0, ha, comparison ha (by positivity), hen, hpos, hlt, eventual_excess hu hv he hd⟩

theorem unit_norm_fails {δ L : ℝ} (hδ : 0 < δ) (hL : L < 2) :
    ∃ (a : ℝ) (x : ℂ), 0 < a ∧ ‖x‖ = 1 ∧ 0 < gap a (a + 1) ∧ gap a (a + 1) < δ ∧
      ∀ᶠ n in atTop, Exceeds a (a + 1) x L n := by
  obtain ⟨a, u, v, ha, hu, hv, he, hn, hpos, hlt, hd⟩ := CutoffSharpness.unit_norm_fails hδ
  exact ⟨a, u 0, ha, hn, hpos, hlt, eventual_excess hu hv he (hL.trans_eq hd.symm)⟩

theorem missing_kernel_fails {δ L : ℝ} (hδ : 0 < δ) (hL : L < 2) :
    ∃ (b : ℝ) (x : ℂ), 0 < b ∧ x = 1 ∧ energy 0 x = 0 ∧ 0 < gap 0 b ∧ gap 0 b < δ ∧
      ∀ᶠ n in atTop, Exceeds 0 b x L n := by
  obtain ⟨b, u, v, hb, hu, hv, hx, he, hen, hpos, hlt, hd⟩ :=
    CutoffSharpness.missing_kernel_fails hδ
  exact ⟨b, u 0, hb, hx, hen, hpos, hlt, eventual_excess hu hv he (hL.trans_eq hd.symm)⟩

private theorem denom_bound (r : ℝ) : r ≤ ‖1 - (r : ℂ) * Complex.I‖ := by
  refine (le_abs_self r).trans ?_
  simpa using Complex.abs_im_le_norm (1 - (r : ℂ) * Complex.I)

/-- One step to the same horizon compresses the separation to at most
a linear function of the inverse gap. -/
theorem stiff_step (ha : 0 < a) :
    ‖wave a 1 π - wave (a + 1) 1 π‖ = 2 ∧
    ‖cayley a π 1 1 - cayley (a + 1) π 1 1‖ ≤ 4 / π * gap a (a + 1) := by
  refine ⟨by simp [separation], ?_⟩
  let d (b : ℝ) : ℂ := 1 - ↑(b * π / 2) * Complex.I
  have he : cayley a π 1 1 - cayley (a + 1) π 1 1 =
      -(π * Complex.I) / (d a * d (a + 1)) := by
    simp only [cayley, d, pow_one, mul_one]
    rw [div_sub_div _ _ (denom _) (denom _)]
    congr 1
    push_cast
    ring
  rw [he, norm_div, norm_neg, norm_mul, Complex.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_I, mul_one, norm_mul]
  calc
    _ ≤ π / ((a * π / 2) * ((a + 1) * π / 2)) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
        (mul_le_mul (denom_bound _) (denom_bound _) (by positivity) (norm_nonneg _))
    _ = 4 / π * gap a (a + 1) := by
      rw [gap_eq, abs_of_pos (sub_pos.mpr
        (one_div_lt_one_div_of_lt ha (by linarith : a < a + 1)))]
      field_simp
      ring

end

end Mhd.HallLayer.MidpointSharpness
