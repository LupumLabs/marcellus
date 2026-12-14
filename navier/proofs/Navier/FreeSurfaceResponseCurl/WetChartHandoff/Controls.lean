import Navier.FreeSurfaceResponseCurl.WetChartHandoff.Temporal
import Navier.Semantics.FreeSurfaceHorizontalRealization
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Periodic unit-column controls for two-node Radau trace work. -/

namespace Navier.FreeSurfaceResponseCurl.WetChartHandoff.Controls

open Real Set Filter
open scoped BigOperators Interval ContDiff Topology

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Navier.Semantics.FreeSurfaceHorizontalRealization (period period_pos patchMean Horizontal)

/-- A horizontal period mean for fields independent of the second coordinate. -/
def meanX (f : ℝ → ℝ) : ℝ := period⁻¹ * ∫ x in (0 : ℝ)..period, f x

theorem patchMean_of_x (f : ℝ → ℝ) : patchMean (fun x : Horizontal => f (x 0)) = meanX f := by
  have each (u : ℝ) : (period⁻¹ * ∫ v in (0 : ℝ)..period, f (![u, v] 0)) = f u := by
    simp [intervalIntegral.integral_const, smul_eq_mul, period_pos.ne']
  unfold patchMean meanX
  simp_rw [each]

theorem meanX_mul (c : ℝ) (f : ℝ → ℝ) :
    meanX (fun x => c * f x) = c * meanX f := by
  unfold meanX
  rw [intervalIntegral.integral_const_mul]
  ring

theorem meanX_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    meanX (fun x => f x - g x) = meanX f - meanX g := by
  unfold meanX
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), mul_sub]

theorem meanX_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    meanX (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, meanX (f i) := by
  unfold meanX
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hf i).intervalIntegrable _ _), Finset.mul_sum]

def cosMoment (n : ℕ) : ℝ := meanX (fun x => cos x ^ n)

theorem cosMoment_zero : cosMoment 0 = 1 := by
  simp [cosMoment, meanX, intervalIntegral.integral_const, period_pos.ne']

theorem cosMoment_one : cosMoment 1 = 0 := by
  simp [cosMoment, meanX, period, integral_cos]

theorem cosMoment_reduce (n : ℕ) :
    cosMoment (n + 2) = ((n + 1 : ℝ) / (n + 2)) * cosMoment n := by
  unfold cosMoment meanX
  rw [integral_cos_pow n]
  simp [period]
  ring

theorem cosMoment_two : cosMoment 2 = 1 / 2 := by
  rw [show 2 = 0 + 2 by decide, cosMoment_reduce, cosMoment_zero]
  norm_num

theorem cosMoment_three : cosMoment 3 = 0 := by
  rw [show 3 = 1 + 2 by decide, cosMoment_reduce, cosMoment_one, mul_zero]

theorem cosMoment_four : cosMoment 4 = 3 / 8 := by
  rw [show 4 = 2 + 2 by decide, cosMoment_reduce, cosMoment_two]
  norm_num

theorem cosMoment_five : cosMoment 5 = 0 := by
  rw [show 5 = 3 + 2 by decide, cosMoment_reduce, cosMoment_three, mul_zero]

theorem binomial_mean (n k : ℕ) (c : ℝ) :
    meanX (fun x => (1 + c * cos x) ^ n * cos x ^ k) =
      ∑ i ∈ Finset.range (n + 1), (c ^ i * (n.choose i : ℝ)) * cosMoment (i + k) := by
  have pointwise (x : ℝ) : (1 + c * cos x) ^ n * cos x ^ k =
      ∑ i ∈ Finset.range (n + 1), (c ^ i * (n.choose i : ℝ)) * cos x ^ (i + k) := by
    rw [add_comm 1 (c * cos x), add_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [one_pow, mul_one, mul_pow, pow_add]
    ring
  rw [funext pointwise]
  rw [meanX_sum _ _ (fun i => by fun_prop)]
  simp_rw [meanX_mul, cosMoment]

/-- The graph has no change in volume, because its horizontal mean vanishes. -/
def graph (t x : ℝ) : ℝ := (t / 2) * cos x

def graphRate (x : ℝ) : ℝ := cos x / 2

theorem graph_zero_mean (t : ℝ) : meanX (graph t) = 0 := by
  unfold graph
  rw [meanX_mul]
  have h : meanX cos = cosMoment 1 := by simp [cosMoment]
  rw [h, cosMoment_one, mul_zero]

theorem graph_rate (t x : ℝ) : HasDerivAt (fun q => graph q x) (graphRate x) t := by
  simpa [graph, graphRate, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using
    (((hasDerivAt_id t).div_const 2).mul_const (cos x))

theorem graph_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    graph t x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  unfold graph
  constructor
  · calc
      -(1 / 2 : ℝ) ≤ (t / 2) * (-1) := by linarith [ht.2]
      _ ≤ (t / 2) * cos x := mul_le_mul_of_nonneg_left (neg_one_le_cos x) (by linarith [ht.1])
  · calc
      (t / 2) * cos x ≤ (t / 2) * 1 := mul_le_mul_of_nonneg_left (cos_le_one x) (by linarith [ht.1])
      _ ≤ 1 / 2 := by linarith [ht.2]

/-- Kinetic density for a transverse shear with y velocity (1+z)^n. -/
def shearDensity (n : ℕ) (z : ℝ) : ℝ := (1 / 2) * (1 + z) ^ (2 * n)

def shearEnergy (n : ℕ) (t : ℝ) : ℝ :=
  meanX (fun x => ∫ z in (-1 : ℝ)..graph t x, shearDensity n z)

def shearTrace (n : ℕ) (t : ℝ) : ℝ :=
  meanX (fun x => shearDensity n (graph t x) * graphRate x)

private theorem shear_column (n : ℕ) (η : ℝ) :
    (∫ z in (-1 : ℝ)..η, shearDensity n z) =
      (1 / (2 * (2 * n + 1)) : ℝ) * (1 + η) ^ (2 * n + 1) := by
  unfold shearDensity
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_left (f := fun r : ℝ => r ^ (2 * n)) 1, integral_pow]
  simp only [add_neg_cancel, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_mul,
    Nat.cast_ofNat]
  have h : (2 : ℝ) * n + 1 ≠ 0 := by positivity
  field_simp

theorem shearEnergy_moments (n : ℕ) (t : ℝ) :
    shearEnergy n t = (1 / (2 * (2 * n + 1)) : ℝ) *
      ∑ i ∈ Finset.range (2 * n + 2),
        ((t / 2) ^ i * ((2 * n + 1).choose i : ℝ)) * cosMoment i := by
  unfold shearEnergy
  simp_rw [shear_column]
  rw [meanX_mul]
  have expansion := binomial_mean (2 * n + 1) 0 (t / 2)
  simp only [pow_zero, mul_one, add_zero] at expansion
  exact congrArg ((1 / (2 * (2 * n + 1)) : ℝ) * ·) expansion

theorem shearTrace_moments (n : ℕ) (t : ℝ) :
    shearTrace n t = (1 / 4 : ℝ) *
      ∑ i ∈ Finset.range (2 * n + 1),
        ((t / 2) ^ i * ((2 * n).choose i : ℝ)) * cosMoment (i + 1) := by
  unfold shearTrace
  have f (x : ℝ) : shearDensity n (graph t x) * graphRate x =
      (1 / 4 : ℝ) * ((1 + (t / 2) * cos x) ^ (2 * n) * cos x ^ 1) := by
    simp only [shearDensity, graph, graphRate, pow_one]
    ring
  rw [funext f, meanX_mul, binomial_mean]

theorem shearEnergy_linear (t : ℝ) : shearEnergy 1 t = 1 / 6 + t ^ 2 / 16 := by
  rw [shearEnergy_moments]
  norm_num [Finset.sum_range_succ, cosMoment_zero, cosMoment_one, cosMoment_two, cosMoment_three,
    Nat.choose]; ring

theorem shearEnergy_quadratic (t : ℝ) :
    shearEnergy 2 t = 1 / 10 + t ^ 2 / 8 + 3 * t ^ 4 / 256 := by
  rw [shearEnergy_moments]
  norm_num [Finset.sum_range_succ, cosMoment_zero, cosMoment_one, cosMoment_two, cosMoment_three,
    cosMoment_four, cosMoment_five, Nat.choose]; ring

theorem shearTrace_linear (t : ℝ) : shearTrace 1 t = t / 8 := by
  rw [shearTrace_moments]
  norm_num [Finset.sum_range_succ, cosMoment_one, cosMoment_two, cosMoment_three, Nat.choose]; ring

theorem shearTrace_quadratic (t : ℝ) :
    shearTrace 2 t = t / 4 + 3 * t ^ 3 / 64 := by
  rw [shearTrace_moments]
  norm_num [Finset.sum_range_succ, cosMoment_one, cosMoment_two, cosMoment_three, cosMoment_four,
    cosMoment_five, Nat.choose]; ring

theorem linear_shear_control :
    radau (shearTrace 1) = 1 / 16 ∧ shearEnergy 1 1 - shearEnergy 1 0 = 1 / 16 := by
  simp only [radau, shearTrace_linear, shearEnergy_linear]
  norm_num

theorem quadratic_shear_excess :
    radau (shearTrace 2) = 53 / 384 ∧
      shearEnergy 2 1 - shearEnergy 2 0 = 35 / 256 ∧
      radau (shearTrace 2) - (shearEnergy 2 1 - shearEnergy 2 0) = 1 / 768 := by
  simp only [radau, shearTrace_quadratic, shearEnergy_quadratic]
  norm_num

end
end Navier.FreeSurfaceResponseCurl.WetChartHandoff.Controls
