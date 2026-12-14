import Mhd.Hall.Layer.Reconstruction

/-!
# A periodic wave invisible to cell averages

One full turn per cell makes every left sample one. The continuum mean vanishes,
so subtracting the sampled mean removes the complete sampled field.
-/

noncomputable section

namespace Mhd.HallLayer.CellAlias

open Cell MeasureTheory Filter
open scoped Real

private def rate (N : ℕ) : ℂ := ((2 * π * N : ℝ) : ℂ) * Complex.I

def wave (N : ℕ) (x : ℝ) : ℂ := Complex.exp (rate N * x)

def velocity (N : ℕ) (x : ℝ) : ℂ := rate N * wave N x

variable {N : ℕ}

private theorem phase (N : ℕ) (x : ℝ) :
    rate N * x = ((2 * π * (N * x) : ℝ) : ℂ) * Complex.I := by
  simp only [rate, Complex.ofReal_mul]
  ring

private theorem turns {x : ℝ} (k : ℕ) (hx : N * x = (k : ℝ)) : wave N x = 1 := by
  rw [wave, phase, hx]
  convert Complex.exp_nat_mul_two_pi_mul_I k using 2
  push_cast
  ring

private theorem periodic (N : ℕ) : Function.Periodic (wave N) 1 := by
  intro x
  have h : wave N 1 = 1 := turns N (mul_one _)
  rw [wave, Complex.ofReal_add, mul_add, Complex.exp_add]
  change wave N x * wave N 1 = wave N x
  rw [h, mul_one]

theorem derivative (N : ℕ) (x : ℝ) : HasDerivAt (wave N) (velocity N x) x := by
  have h := ((hasDerivAt_id' x).ofReal_comp.const_mul (rate N)).cexp
  simpa only [wave, velocity, Complex.ofReal_one, mul_one, mul_comm (rate N)
    (Complex.exp _)] using! h

theorem periodicH1 (N : ℕ) : PeriodicH1 1 (wave N) (velocity N) := by
  have hf : Continuous (wave N) := continuous_iff_continuousAt.mpr fun x ↦
    (derivative N x).continuousAt
  have hv : Continuous (velocity N) := continuous_const.mul hf
  refine ⟨hf, periodic N, fun x ↦ congrArg (rate N * ·) (periodic N x),
    hv.intervalIntegrable, (hv.norm.pow 2).intervalIntegrable, fun a b ↦ ?_⟩
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ derivative N x) (hv.intervalIntegrable a b)).symm

theorem unit_norm (N : ℕ) (x : ℝ) : ‖wave N x‖ = 1 := by
  rw [wave, phase, Complex.norm_exp_ofReal_mul_I]

theorem mass (N : ℕ) : (∫ x in (0 : ℝ)..1, ‖wave N x‖ ^ 2) = 1 := by
  simp [unit_norm]

theorem velocity_energy (N : ℕ) :
    (∫ x in (0 : ℝ)..1, ‖velocity N x‖ ^ 2) = (2 * π * N) ^ 2 := by
  simp [velocity, unit_norm, rate, abs_of_pos Real.pi_pos]

private theorem integral_eq_zero (hN : 0 < N) {a b : ℝ} (hab : wave N b = wave N a) :
    (∫ x in a..b, wave N x) = 0 := by
  have h : 0 < 2 * π * N := by positivity
  have hn : rate N ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr h.ne') Complex.I_ne_zero
  unfold wave at hab ⊢
  rw [integral_exp_mul_complex hn, hab, sub_self, zero_div]

theorem mean_zero (hN : 0 < N) : (∫ x in (0 : ℝ)..1, wave N x) = 0 := by
  apply integral_eq_zero hN
  simpa using periodic N 0

private theorem endpoint (hN : 0 < N) (k : ℕ) : wave N (k * (N : ℝ)⁻¹) = 1 := by
  apply turns k
  field_simp

theorem sample_eq_one (hN : 0 < N) (i : Fin N) :
    samples N (N : ℝ)⁻¹ (wave N) i = 1 := endpoint hN i.val

theorem average_eq_zero (hN : 0 < N) (i : Fin N) :
    averages N (N : ℝ)⁻¹ (wave N) i = 0 := by
  have right : wave N (((i.val : ℝ) + 1) * (N : ℝ)⁻¹) = 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using endpoint hN (i.val + 1)
  rw [averages, integral_eq_zero hN (right.trans (endpoint hN i.val).symm), smul_zero]

theorem sample_mean (hN : 0 < N) :
    (N : ℝ)⁻¹ • (∑ i, samples N (N : ℝ)⁻¹ (wave N) i) = (1 : ℂ) := by
  simp [sample_eq_one hN, Complex.real_smul, hN.ne']

theorem recenter_zero (hN : 0 < N) (i : Fin N) :
    samples N (N : ℝ)⁻¹ (wave N) i -
      (N : ℝ)⁻¹ • (∑ j, samples N (N : ℝ)⁻¹ (wave N) j) = 0 := by
  rw [sample_mean hN, sample_eq_one hN, sub_self]

/-- Replacing the sample mean by the continuum mean costs the entire mass norm. -/
theorem mean_gap (hN : 0 < N) :
    ‖(N : ℝ)⁻¹ • (∑ i, samples N (N : ℝ)⁻¹ (wave N) i) -
      (∫ x in (0 : ℝ)..1, wave N x)‖ = 1 := by
  rw [mean_zero hN, sample_mean hN, sub_zero, norm_one]

theorem half_cell (hN : 0 < N) (x : ℝ) :
    wave N (x - (N : ℝ)⁻¹ / 2) = -wave N x := by
  have h : 2 * π * (N * ((N : ℝ)⁻¹ / 2)) = π := by field_simp
  rw [wave, Complex.ofReal_sub, mul_sub, Complex.exp_sub, phase N ((N : ℝ)⁻¹ / 2), h,
    Complex.exp_pi_mul_I, div_neg, div_one]
  rfl

/-- The half-cell translation gives the maximal distance between unit fields. -/
theorem half_cell_error (hN : 0 < N) :
    (∫ x in (0 : ℝ)..1, ‖wave N x - wave N (x - (N : ℝ)⁻¹ / 2)‖ ^ 2) = 4 := by
  have dist (x : ℝ) : ‖wave N x - wave N (x - (N : ℝ)⁻¹ / 2)‖ = 2 := by
    rw [half_cell hN, sub_neg_eq_add, ← two_mul, norm_mul, unit_norm]
    norm_num
  simp_rw [dist]
  norm_num

/-- Even at initialization the full centered error sees both the spurious
constant and the unresolved physical wave, each with unit squared norm. -/
theorem centered_error (hN : 0 < N) :
    errorSq (N : ℝ)⁻¹ (samples N (N : ℝ)⁻¹ (wave N)) (wave N) ((N : ℝ)⁻¹ / 2) = 2 := by
  have pos : 0 < (N : ℝ)⁻¹ := by positivity
  let f := fun x ↦ -wave N x
  have hf : Continuous f := (periodicH1 N).continuous.neg
  have ha (i : Fin N) : averages N (N : ℝ)⁻¹ f i = 0 := by
    have h := average_eq_zero hN i
    unfold averages at h
    simp only [f, averages, intervalIntegral.integral_neg, smul_neg, h, neg_zero]
  have proj := projection_error (N := N) pos hf
  have hlen : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hp : errorSq (N : ℝ)⁻¹ (averages N (N : ℝ)⁻¹ f) f 0 = 1 := by
    rw [hlen] at proj
    simpa only [ha, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
      mul_zero, add_zero, f, norm_neg, unit_norm, one_pow, intervalIntegral.integral_const,
      sub_zero, one_smul] using proj
  have heq : errorSq (N : ℝ)⁻¹ (samples N (N : ℝ)⁻¹ (wave N)) (wave N) ((N : ℝ)⁻¹ / 2) =
      errorSq (N : ℝ)⁻¹ (samples N (N : ℝ)⁻¹ (wave N)) f 0 := by
    simp only [errorSq, sub_zero, half_cell hN, f]
  rw [heq, edge_error pos hf, hp]
  simp [ha, sample_eq_one hN, hN.ne', one_add_one_eq_two]

/-- The uniform mass norm of the sample discrepancy on the unit circuit. -/
def discrepancy (N : ℕ) (f : ℝ → ℂ) : ℝ :=
  √((N : ℝ)⁻¹ * ∑ i, ‖samples N (N : ℝ)⁻¹ f i - averages N (N : ℝ)⁻¹ f i‖ ^ 2)

theorem discrepancy_eq_one (hN : 0 < N) : discrepancy N (wave N) = 1 := by
  simp [discrepancy, sample_eq_one hN, average_eq_zero hN, hN.ne']

/-- The linear order in the cell width is attained at every resolution. -/
theorem sampling_sharp (hN : 0 < N) :
    discrepancy N (wave N) =
      (N : ℝ)⁻¹ / (2 * π) * √(∫ x in (0 : ℝ)..1, ‖velocity N x‖ ^ 2) := by
  rw [discrepancy_eq_one hN, velocity_energy, Real.sqrt_sq (by positivity)]
  field_simp

/-- No higher power of the cell width can hold uniformly over periodic H¹ data. -/
theorem larger_power_fails {p : ℝ} (hp : 1 < p) (C : ℝ) (N₀ : ℕ) :
    ∃ (N : ℕ) (f v : ℝ → ℂ), N₀ < N ∧ PeriodicH1 1 f v ∧
      (∫ x in (0 : ℝ)..1, f x) = 0 ∧
      C * ((N : ℝ)⁻¹) ^ p * √(∫ x in (0 : ℝ)..1, ‖v x‖ ^ 2) < discrepancy N f := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hp)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hC⟩ := ((eventually_gt_atTop N₀).and
    (ht.eventually (eventually_gt_atTop (C * (2 * π))))).exists
  have hN : 0 < n := (Nat.zero_le _).trans_lt hn
  have hn' : 0 < (n : ℝ) := by positivity
  refine ⟨n, wave n, velocity n, hn, periodicH1 n, mean_zero hN, ?_⟩
  change C * (2 * π) < (n : ℝ) ^ (p - 1) at hC
  rw [Real.rpow_sub_one hn'.ne', ← mul_assoc C] at hC
  rw [velocity_energy, Real.sqrt_sq (by positivity), discrepancy_eq_one hN,
    Real.inv_rpow hn'.le]
  have hpow := Real.rpow_pos_of_pos hn' p
  field_simp
  exact (lt_div_iff₀ hn').mp hC

end Mhd.HallLayer.CellAlias
