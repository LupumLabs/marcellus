import Navier.Semantics.DriftAffineSpectralKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Transfer finite Fourier mass and moment integrals to their limits on the unit slab. -/

namespace Navier.Semantics.DriftAffineSpectralIntegrals

open Filter Finset MeasureTheory Set
open DriftAffineSpectralCertificate DriftAffineSpectralKernel
open scoped Topology

set_option autoImplicit false

noncomputable section

def eigenvalue (n : ℕ) : ℝ := ((n : ℝ) + 1 / 2) * Real.pi

theorem factor_mode (s : ℝ) (n : ℕ) :
    Real.exp (-(eigenvalue n ^ 2 * s)) =
      let w := Real.exp (-(Real.pi ^ 2 * s / 4))
      w * (w ^ 8) ^ triangular n := by
  dsimp only
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  unfold eigenvalue
  have doubled : (2 : ℝ) * triangular n = (n : ℝ) * ((n : ℝ) + 1) := by
    have doubledNat := triangular_twice n
    exact_mod_cast (by omega : 2 * triangular n = n * (n + 1))
  linear_combination (Real.pi ^ 2 * s) * doubled

def column (w x : ℝ) (n : ℕ) : ℝ :=
  Real.cos (eigenvalue n * x) * (w ^ 8) ^ triangular n

def partialColumn (w : ℝ) (count : ℕ) (x : ℝ) : ℝ :=
  2 * w * ∑ n ∈ range count, column w x n

private theorem column_continuous (w : ℝ) (n : ℕ) : Continuous (fun x => column w x n) := by
  unfold column
  fun_prop

private theorem partial_continuous (w : ℝ) (count : ℕ) : Continuous (partialColumn w count) := by
  unfold partialColumn
  exact continuous_const.mul (continuous_finsetSum _ fun n _ => column_continuous w n)

private theorem column_norm_le {w : ℝ} (nonneg : 0 ≤ w) (upper : w ≤ 9 / 10) (x : ℝ) (n : ℕ) :
    ‖column w x n‖ ≤ (9 / 20 : ℝ) ^ n := by
  have z₀ : 0 ≤ w ^ 8 := pow_nonneg nonneg _
  have z₁ := DriftAffineSpectralTail.spectral_parameter_le nonneg upper
  have index : n ≤ triangular n := by
    have monotone : n + n ≤ n * (n + 1) := by
      cases n with
      | zero => simp
      | succ n => nlinarith
    rw [← DriftAffineSpectralKernel.triangular_twice] at monotone
    omega
  rw [column, norm_mul, Real.norm_of_nonneg (pow_nonneg z₀ _)]
  exact (mul_le_of_le_one_left (pow_nonneg z₀ _) (Real.abs_cos_le_one _)).trans
    ((pow_le_pow_left₀ z₀ z₁ _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) index))

theorem column_summable {w : ℝ} (nonneg : 0 ≤ w) (upper : w ≤ 9 / 10) (x : ℝ) :
    Summable (column w x) :=
  Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 20) (by norm_num))
    (column_norm_le nonneg upper x)

private theorem partial_norm_le {w : ℝ} (nonneg : 0 ≤ w) (upper : w ≤ 9 / 10)
    (count : ℕ) (x : ℝ) : ‖partialColumn w count x‖ ≤ 4 := by
  have sums := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 20) (by norm_num))
  have bound : ‖∑ n ∈ range count, column w x n‖ ≤ (1 - 9 / 20 : ℝ)⁻¹ := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun n _ => column_norm_le nonneg upper x n).trans ?_)
    rw [← tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 20) (by norm_num)]
    exact sums.sum_le_tsum _ fun _ _ => by positivity
  rw [partialColumn, norm_mul, Real.norm_of_nonneg (show 0 ≤ 2 * w by positivity)]
  calc
    _ ≤ (2 * w) * (1 - 9 / 20 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left bound (by positivity)
    _ ≤ _ := by norm_num; linarith

theorem partial_mass (w : ℝ) (count : ℕ) :
    (∫ x in (0 : ℝ)..1, partialColumn w count x) =
      (4 / Real.pi) * w * ∑ n ∈ range count, (-1 : ℝ) ^ n * alternatingTerm (w ^ 8) n := by
  unfold partialColumn
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (fun n _ => (column_continuous w n).intervalIntegrable 0 1)]
  simp only [column, intervalIntegral.integral_mul_const, eigenvalue,
    DriftAffineCosineIntegrals.cosine_mass, mul_sum]
  apply sum_congr rfl
  intro i _
  unfold alternatingTerm
  ring

theorem partial_moment (w : ℝ) (count : ℕ) :
    (∫ x in (0 : ℝ)..1, x * partialColumn w count x ^ 2) =
      4 * w ^ 2 * gramRect Real.pi count (w ^ 8) := by
  have integrable (m n : ℕ) : IntervalIntegrable (fun x => x * column w x m * column w x n) volume 0 1 :=
    ((continuous_id.mul (column_continuous w m)).mul (column_continuous w n)).intervalIntegrable 0 1
  have expanded (x : ℝ) : x * partialColumn w count x ^ 2 =
      (4 * w ^ 2) * ∑ m ∈ range count, ∑ n ∈ range count, x * column w x m * column w x n := by
    simp only [partialColumn, mul_sum, sum_mul, pow_two]
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro n _
    ring
  simp only [expanded, intervalIntegral.integral_const_mul]
  congr 1
  rw [intervalIntegral.integral_finsetSum]
  · unfold gramRect
    apply sum_congr rfl
    intro m _
    rw [intervalIntegral.integral_finsetSum (fun n _ => integrable m n)]
    apply sum_congr rfl
    intro n _
    have reshape (x : ℝ) : x * column w x m * column w x n =
        (x * Real.cos (eigenvalue m * x) * Real.cos (eigenvalue n * x)) *
          (w ^ 8) ^ (triangular m + triangular n) := by
      simp only [column, pow_add]
      ring
    simp only [reshape, intervalIntegral.integral_mul_const, eigenvalue, gram_integral]
  · intro m _
    have continuous : Continuous (fun x : ℝ =>
        ∑ n ∈ range count, x * column w x m * column w x n) :=
      continuous_finsetSum _ fun n _ =>
        (continuous_id.mul (column_continuous w m)).mul (column_continuous w n)
    exact continuous.intervalIntegrable 0 1

/-- The spectral column cap uses the mass and weighted moment of the same profile. -/
theorem affine_of_spectral_column {g : ℝ → ℝ} {w : ℝ}
    (nonneg : 0 ≤ w) (upper : w ≤ 9 / 10)
    (represented : ∀ x ∈ Icc (0 : ℝ) 1, g x = 2 * w * ∑' n, column w x n) :
    Real.sqrt (∫ x in (0 : ℝ)..1, x * g x ^ 2) ≤
      (intercept : ℝ) + (slope : ℝ) * ∫ x in (0 : ℝ)..1, g x := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have inside : ∀ᵐ x ∂μ, x ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have conv : ∀ᵐ x ∂μ, Tendsto (fun n => partialColumn w n x) atTop (𝓝 (g x)) := by
    filter_upwards [inside] with x hx
    rw [represented x ⟨hx.1.le, hx.2⟩]
    exact (column_summable nonneg upper x).hasSum.tendsto_sum_nat.const_mul _
  have massConv := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (4 : ℝ))
    (fun n => (partial_continuous w n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (partial_norm_le nonneg upper n)) conv
  have weighted_conv : ∀ᵐ x ∂μ,
      Tendsto (fun n => x * partialColumn w n x ^ 2) atTop (𝓝 (x * g x ^ 2)) :=
    conv.mono fun x hx => (hx.pow 2).const_mul x
  have weighted_cont (n : ℕ) : Continuous (fun x => x * partialColumn w n x ^ 2) :=
    continuous_id.mul ((partial_continuous w n).pow 2)
  have weighted_le (n : ℕ) : ∀ᵐ x ∂μ, ‖x * partialColumn w n x ^ 2‖ ≤ 16 := by
    filter_upwards [inside] with x hx
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hx.1.le]
    exact (mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)).trans
      (by simpa [show (4 : ℝ) ^ 2 = 16 by norm_num] using
        pow_le_pow_left₀ (norm_nonneg _) (partial_norm_le nonneg upper n x) 2)
  have momentConv := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (16 : ℝ))
    (fun n => (weighted_cont n).aestronglyMeasurable) (integrable_const _) weighted_le weighted_conv
  simp only [μ, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    partial_mass, partial_moment] at massConv momentConv
  have shifted : Tendsto (fun n : ℕ => 4 + n) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat 4
  exact sqrt_moment_le_affine nonneg upper massConv (momentConv.comp shifted)

end

end Navier.Semantics.DriftAffineSpectralIntegrals

/-- info: 'Navier.Semantics.DriftAffineSpectralIntegrals.affine_of_spectral_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineSpectralIntegrals.affine_of_spectral_column
