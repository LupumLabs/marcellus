import Navier.Semantics.MultirateWork
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! A missing current-window row in the ratio-two Radau schedule forces a
positive first moment for a contractive analytic transfer with unit DC gain.
The matrix theorem takes weighted disk contraction as its frequency-domain
hypothesis. The ramp calculation uses a settled history and convergent
impulse moments at a fixed macro length. -/

namespace Navier.Semantics.PassiveRadauPhase

set_option autoImplicit false

open Filter Metric Set
open scoped Topology

/-- Weighted mean on the two Radau half-steps, in order of nominal stage time. -/
def fineMean {K : Type*} [Field K] (y : Fin 4 → K) : K :=
  (3 * y 0 + y 1 + 3 * y 2 + y 3) / 8

/-- Weighted mean on a single two-stage Radau step. -/
def coarseMean {K : Type*} [Field K] (x : Fin 2 → K) : K := (3 * x 0 + x 1) / 4

/-- On a unit constant coarse input, the source energy is one. The unavailable
first fine row removes its weight even if all remaining outputs are signed. -/
theorem missing_row_mean_sq {y : Fin 4 → ℝ} (missing : y 0 = 0)
    (energy : fineMean (fun i => (y i) ^ 2) ≤ 1) : (fineMean y) ^ 2 ≤ 5 / 8 := by
  simp only [fineMean, missing, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at *
  nlinarith only [energy, sq_nonneg (y 1 - y 2), sq_nonneg (y 1 - y 3),
    sq_nonneg (y 2 - y 3)]

private theorem denominator_pos {a r : ℝ} (ha : -1 < a) (hr : r ∈ Ioo 0 1) :
    0 < 1 + a * r := by
  nlinarith only [hr.2, mul_pos (show 0 < a + 1 by linarith only [ha]) hr.1]

/-- Left-hand comparison at the regular boundary point. Multiplying the
interior majorant by its positive denominator gives a function with
nonnegative values on the left and zero value at one. -/
theorem derivative_lower_of_schwarz {f : ℝ → ℝ} {a δ : ℝ} (ha : -1 < a)
    (majorant : ∀ r ∈ Ioo (0 : ℝ) 1, f r ≤ (a + r) / (1 + a * r))
    (dc : f 1 = 1) (regular : HasDerivAt f δ 1) : (1 - a) / (1 + a) ≤ δ := by
  let p (r : ℝ) := a + r - f r * (1 + a * r)
  have hp : HasDerivAt p (1 - (δ * (1 + a) + a)) 1 := by
    have d := ((hasDerivAt_id (1 : ℝ)).const_add a).sub
      (regular.mul (((hasDerivAt_id (1 : ℝ)).const_mul a).const_add 1))
    change HasDerivAt p (1 - (δ * (1 + a * 1) + f 1 * (a * 1))) 1 at d
    simpa only [mul_one, dc, one_mul] using d
  have hleft := (hasDerivAt_iff_tendsto_slope_left_right.mp hp).1
  have derivative_sign : 1 - (δ * (1 + a) + a) ≤ 0 := by
    apply le_of_tendsto hleft
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    rw [slope_def_field, show p 1 = 0 by simp [p, dc, add_comm], sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr ((le_div_iff₀ (denominator_pos ha hr)).mp (majorant r hr)))
      (sub_nonpos.mpr hr.2.le)
  apply (div_le_iff₀ (by linarith only [ha])).mpr
  linarith only [derivative_sign]

/-- First-moment lower bound from the scalar Schwarz comparison with missing weight `3/8`. -/
noncomputable def phaseFloor : ℝ := (13 - 4 * Real.sqrt 10) / 3

private theorem abs_le_sqrt_quarter {a : ℝ} (ha : a ^ 2 ≤ 5 / 8) :
    |a| ≤ Real.sqrt 10 / 4 := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  nlinarith only [ha, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]

private theorem sqrt_quarter_lt_one : Real.sqrt 10 / 4 < 1 := by
  apply (sq_lt_sq₀ (by positivity) (by norm_num)).mp
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]

theorem phaseFloor_eq_ratio :
    phaseFloor = (1 - Real.sqrt (5 / 8)) / (1 + Real.sqrt (5 / 8)) := by
  have hs : Real.sqrt (5 / 8) = Real.sqrt 10 / 4 := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 8)]
  rw [hs, eq_div_iff (by positivity)]
  unfold phaseFloor
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]

theorem one_ninth_lt_phaseFloor : (1 : ℝ) / 9 < phaseFloor := by
  have hs : Real.sqrt 10 < 19 / 6 := by
    apply (sq_lt_sq₀ (by positivity) (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  unfold phaseFloor
  linarith only [hs]

/-- The scalar Schwarz comparison gives the lower bound `phaseFloor` for the boundary derivative. -/
theorem phase_floor_of_schwarz {f : ℝ → ℝ} {δ : ℝ}
    (missing : f 0 ^ 2 ≤ 5 / 8)
    (majorant : ∀ r ∈ Ioo (0 : ℝ) 1, f r ≤ (f 0 + r) / (1 + f 0 * r))
    (dc : f 1 = 1) (regular : HasDerivAt f δ 1) : phaseFloor ≤ δ := by
  have upper := abs_le_sqrt_quarter missing
  have ha := (abs_lt.mp (upper.trans_lt sqrt_quarter_lt_one)).1
  refine le_trans ?_ (derivative_lower_of_schwarz ha majorant dc regular)
  have hs : 0 < 1 + Real.sqrt 10 / 4 := by positivity
  have heq : phaseFloor = (1 - Real.sqrt 10 / 4) / (1 + Real.sqrt 10 / 4) := by
    rw [eq_div_iff hs.ne']
    unfold phaseFloor
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  rw [heq, div_le_div_iff₀ hs (by linarith only [ha])]
  nlinarith only [(le_abs_self (f 0)).trans upper]

private theorem mobius_norm_le {a : ℝ} {z : ℂ} (ha : |a| < 1) (hz : ‖z‖ ≤ 1) :
    ‖z - (a : ℂ)‖ ≤ ‖1 - (a : ℂ) * z‖ := by
  have ha' : a ^ 2 ≤ 1 := by
    have := mul_self_le_mul_self (abs_nonneg a) ha.le
    simpa [← sq] using this
  have hz' : ‖z‖ ^ 2 ≤ 1 := by
    simpa [← sq] using mul_self_le_mul_self (norm_nonneg z) hz
  have diff := mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hz')
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [Complex.sq_norm, Complex.normSq_apply] at diff ⊢
  nlinarith only [diff]

/-- The real interior majorant follows from Schwarz's lemma on the transformed
complex disk map. Only the restriction to the real radius needs real values. -/
theorem schwarz_upper_of_disk {F : ℂ → ℂ} {a r v : ℝ}
    (analytic : DifferentiableOn ℂ F (ball 0 1))
    (disk : ∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ ≤ 1)
    (atZero : F 0 = (a : ℂ)) (ha : |a| < 1) (hr : r ∈ Ioo 0 1)
    (atRadius : F (r : ℂ) = (v : ℂ)) : v ≤ (a + r) / (1 + a * r) := by
  let g (z : ℂ) := (F z - a) / (1 - a * F z)
  have product (z : ℂ) (hz : z ∈ ball 0 1) : ‖(a : ℂ) * F z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg a) (disk z hz)).trans_lt ha
  have denom (z : ℂ) (hz : z ∈ ball 0 1) : 1 - (a : ℂ) * F z ≠ 0 := by
    intro hn
    simpa [(sub_eq_zero.mp hn).symm] using product z hz
  have hg : DifferentiableOn ℂ g (ball 0 1) :=
    (analytic.sub_const _).div ((analytic.const_mul _).const_sub _) denom
  have maps : MapsTo g (ball 0 1) (closedBall 0 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    change ‖(F z - ↑a) / (1 - ↑a * F z)‖ ≤ 1
    rw [norm_div]
    exact div_le_one_of_le₀ (mobius_norm_le ha (disk z hz)) (norm_nonneg _)
  have real_norm : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr.1]
  have mem : (r : ℂ) ∈ ball 0 1 := mem_ball_zero_iff.mpr (real_norm.trans_lt hr.2)
  have hg0 : g 0 = 0 := by simp [g, atZero]
  have schwarz := Complex.norm_le_norm_of_mapsTo_ball hg maps hg0 (mem_ball_zero_iff.mp mem)
  have one_minus_pos : 0 < 1 - a * v := by
    have hprod := product r mem
    rw [atRadius, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] at hprod
    exact sub_pos.mpr ((le_abs_self _).trans_lt hprod)
  have upper : (v - a) / (1 - a * v) ≤ r := by
    have lift : g (r : ℂ) = (((v - a) / (1 - a * v) : ℝ) : ℂ) := by
      simp [g, atRadius]
    rw [lift, Complex.norm_real, Real.norm_eq_abs, real_norm] at schwarz
    exact (le_abs_self _).trans schwarz
  apply (le_div_iff₀ (denominator_pos (abs_lt.mp ha).1 hr)).mpr
  nlinarith only [(div_le_iff₀ one_minus_pos).mp upper]

private theorem norm_fineMean_le (y : Fin 4 → ℂ) :
    ‖fineMean y‖ ≤ fineMean (fun i => ‖y i‖) := by
  have bound := calc
    ‖3 * y 0 + y 1 + 3 * y 2 + y 3‖ ≤ ‖3 * y 0 + y 1 + 3 * y 2‖ + ‖y 3‖ :=
      norm_add_le _ _
    _ ≤ (‖3 * y 0 + y 1‖ + ‖3 * y 2‖) + ‖y 3‖ := by grw [norm_add_le]
    _ ≤ (‖3 * y 0‖ + ‖y 1‖ + ‖3 * y 2‖) + ‖y 3‖ := by grw [norm_add_le]
  simpa [fineMean, norm_div, norm_mul] using div_le_div_of_nonneg_right bound
    (by norm_num : (0 : ℝ) ≤ 8)

private theorem fineMean_of_unit_energy {y : Fin 4 → ℂ}
    (energy : fineMean (fun i => ‖y i‖ ^ 2) ≤ 1) : ‖fineMean y‖ ≤ 1 := by
  refine (norm_fineMean_le y).trans ?_
  unfold fineMean at *
  nlinarith only [energy, sq_nonneg (‖y 0‖ - 1), sq_nonneg (‖y 1‖ - 1),
    sq_nonneg (‖y 2‖ - 1), sq_nonneg (‖y 3‖ - 1)]

/-- The transfer is tested on the constant coarse input, whose normalized
source energy is one. The passive disk estimate, analytic rows, chronological
zero row at zero delay, DC reproduction, and boundary derivative yield the
quantitative obstruction for the real scalar compression. -/
theorem missing_row_phase_bound {Y : ℂ → Fin 4 → ℂ} {f : ℝ → ℝ} {δ : ℝ}
    (analytic : ∀ i, DifferentiableOn ℂ (fun z => Y z i) (ball 0 1))
    (disk : ∀ z ∈ ball (0 : ℂ) 1, fineMean (fun i => ‖Y z i‖ ^ 2) ≤ 1)
    (missing : Y 0 0 = 0) (dc : Y 1 = 1)
    (realAxis : ∀ r ∈ Icc (0 : ℝ) 1, fineMean (Y (r : ℂ)) = (f r : ℂ))
    (regular : HasDerivAt f δ 1) : phaseFloor ≤ δ := by
  let F (z : ℂ) := fineMean (Y z)
  have atZero : F 0 = (f 0 : ℂ) := by simpa [F] using realAxis 0 (by simp)
  have zero_energy := disk 0 (mem_ball_self (by norm_num))
  have mean_sq := missing_row_mean_sq (y := fun i => ‖Y 0 i‖) (by simp [missing]) zero_energy
  have zero_bound := (sq_le_sq₀ (norm_nonneg _)
    ((norm_nonneg _).trans (norm_fineMean_le (Y 0)))).mpr (norm_fineMean_le (Y 0))
  have origin : f 0 ^ 2 ≤ 5 / 8 := by
    change ‖F 0‖ ^ 2 ≤ _ at zero_bound
    rw [atZero, Complex.norm_real, Real.norm_eq_abs, sq_abs] at zero_bound
    exact zero_bound.trans mean_sq
  apply phase_floor_of_schwarz origin _ _ regular
  · intro r hr
    apply schwarz_upper_of_disk (F := F) _ (fun z hz => fineMean_of_unit_energy (disk z hz))
      atZero ((abs_le_sqrt_quarter origin).trans_lt sqrt_quarter_lt_one) hr
      (realAxis r ⟨hr.1.le, hr.2.le⟩)
    exact (((((analytic 0).const_mul 3).add (analytic 1)).add
      ((analytic 2).const_mul 3)).add (analytic 3)).div_const 8
  · have h := realAxis 1 (by simp)
    norm_num [fineMean, dc] at h
    exact_mod_cast h.symm

open MultirateWork

/-- A matrix transfer on arbitrary complex coarse amplitudes gives the scalar
bound. Chronology is tested against the Radau publication clocks themselves. -/
theorem causal_transfer_phase_bound {H : ℂ → Matrix (Fin 4) (Fin 2) ℂ}
    {f : ℝ → ℝ} {δ : ℝ}
    (analytic : ∀ j i, DifferentiableOn ℂ (fun z => H z j i) (ball 0 1))
    (disk : ∀ z ∈ ball (0 : ℂ) 1, ∀ x : Fin 2 → ℂ,
      fineMean (fun j => ‖(H z).mulVec x j‖ ^ 2) ≤ coarseMean (fun i => ‖x i‖ ^ 2))
    (read : ∀ j i, radauHalvesAtNodes.time j < radauFullAtNodes.time i → H 0 j i = 0)
    (dc : (H 1).mulVec 1 = 1)
    (realAxis : ∀ r ∈ Icc (0 : ℝ) 1, fineMean ((H (r : ℂ)).mulVec 1) = (f r : ℂ))
    (regular : HasDerivAt f δ 1) : phaseFloor ≤ δ := by
  apply missing_row_phase_bound (Y := fun z => (H z).mulVec 1) _ _ _ dc realAxis regular
  · intro j
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_def] using
      (analytic j 0).add (analytic j 1)
  · intro z hz
    convert disk z hz 1 using 1
    norm_num [coarseMean]
  · change (∑ i : Fin 2, H 0 0 i * (1 : Fin 2 → ℂ) i) = 0
    apply Finset.sum_eq_zero
    intro i _
    rw [read 0 i (by fin_cases i <;> decide +kernel), zero_mul]

section Ramp

/-- For a real transfer represented by its impulse series up to the boundary,
an absolutely summable first impulse moment gives the regular derivative
there. The slopes of the individual powers are finite geometric sums. -/
theorem derivative_eq_first_moment {b : ℕ → ℝ} {f : ℝ → ℝ} {δ : ℝ}
    (response : ∀ r ∈ Icc (0 : ℝ) 1, HasSum (fun k => b k * r ^ k) (f r))
    (moment : Summable (fun k : ℕ => |b k| * k)) (regular : HasDerivAt f δ 1) :
    δ = ∑' k : ℕ, b k * k := by
  let g (r : ℝ) (k : ℕ) := b k * ∑ j ∈ Finset.range k, r ^ j
  have limit (k : ℕ) : Tendsto (fun r => g r k) (𝓝[<] 1) (𝓝 (b k * k)) := by
    have hc : Continuous (fun r => g r k) := by unfold g; fun_prop
    simpa [ContinuousWithinAt, g] using
      (hc.continuousWithinAt : ContinuousWithinAt (fun r => g r k) (Iio 1) 1)
  have bound : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ k, ‖g r k‖ ≤ |b k| * k := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr k
    have hsum : (∑ j ∈ Finset.range k, r ^ j) ≤ k := by
      calc _ ≤ ∑ _j ∈ Finset.range k, (1 : ℝ) :=
               Finset.sum_le_sum fun j _ => pow_le_one₀ hr.1.le hr.2.le
           _ = _ := by simp
    have pos : 0 ≤ ∑ j ∈ Finset.range k, r ^ j :=
      Finset.sum_nonneg fun j _ => pow_nonneg hr.1.le j
    simpa [g, Real.norm_eq_abs, abs_of_nonneg pos] using
      mul_le_mul_of_nonneg_left hsum (abs_nonneg (b k))
  have dominated := tendsto_tsum_of_dominated_convergence moment limit bound
  have dc : HasSum b (f 1) := by simpa using response 1 (by simp)
  have left : Tendsto (slope f 1) (𝓝[<] 1) (𝓝 (∑' k : ℕ, b k * k)) := by
    apply dominated.congr'
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    rw [slope_def_field]
    apply HasSum.tsum_eq
    apply (((response r ⟨hr.1.le, hr.2.le⟩).sub dc).div_const (r - 1)).congr_fun
    intro k
    dsimp only [g]
    rw [geom_sum_eq hr.2.ne]
    ring
  exact tendsto_nhds_unique (hasDerivAt_iff_tendsto_slope_left_right.mp regular).1 left

/-- The real DC map preserves the weighted mean of every source vector when
it contracts energy and reproduces constants. Test the energy inequality after
adding an arbitrary constant to the input. -/
theorem dc_preserves_mean (B : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (contract : ∀ x, fineMean (fun i => (B x i) ^ 2) ≤ coarseMean (fun j => x j ^ 2))
    (dc : B 1 = 1) (x : Fin 2 → ℝ) : fineMean (B x) = coarseMean x := by
  have slope_le (t : ℝ) :
      2 * t * (fineMean (B x) - coarseMean x) ≤
        coarseMean (fun j => x j ^ 2) - fineMean (fun i => (B x i) ^ 2) := by
    have h := contract (x + t • 1)
    rw [map_add, map_smul, dc] at h
    unfold fineMean coarseMean at *
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h
    linarith only [h]
  by_contra unequal
  let d := fineMean (B x) - coarseMean x
  let e := coarseMean (fun j => x j ^ 2) - fineMean (fun i => (B x i) ^ 2)
  have hd : d ≠ 0 := sub_ne_zero.mpr unequal
  have h := slope_le ((e + 1) / (2 * d))
  change 2 * ((e + 1) / (2 * d)) * d ≤ e at h
  have heq : 2 * ((e + 1) / (2 * d)) * d = e + 1 := by field_simp
  linarith only [h, heq]

/-- Dimensionless nominal stage times in the current coarse window. -/
noncomputable def coarseNodes (i : Fin 2) : ℝ := (radauFullAtNodes.time i : ℝ)

noncomputable def fineNodes (i : Fin 4) : ℝ := (radauHalvesAtNodes.time i : ℝ)

theorem radau_centroids : coarseMean coarseNodes = 1 / 2 ∧ fineMean fineNodes = 1 / 2 := by
  have hc : coarseMean radauFullAtNodes.time = 1 / 2 := by decide +kernel
  have hf : fineMean radauHalvesAtNodes.time = 1 / 2 := by decide +kernel
  constructor
  · simpa [coarseMean, coarseNodes] using congrArg ((↑) : ℚ → ℝ) hc
  · simpa [fineMean, fineNodes] using congrArg ((↑) : ℚ → ℝ) hf

/-- The ramp at window `n` includes its settled prehistory in every impulse
tap, including taps with delay greater than `n`. -/
noncomputable def settledRamp (H : ℕ → (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (h : ℝ) (n : ℕ) : Fin 4 → ℝ :=
  ∑' k : ℕ, H k (h • (((n : ℝ) - k) • 1 + coarseNodes))

/-- A convergent zeroth and first impulse moment gives the exact settled
weighted ramp lag. When the scalar transfer derivative equals `fineMean m`,
this quantity is `-h * f'(1)` for each window. -/
theorem settled_ramp_lag (H : ℕ → (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (B : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (m : Fin 4 → ℝ)
    (zeroth : ∀ x, HasSum (fun k => H k x) (B x))
    (first : HasSum (fun k : ℕ => (k : ℝ) • H k 1) m)
    (contract : ∀ x, fineMean (fun i => (B x i) ^ 2) ≤ coarseMean (fun j => x j ^ 2))
    (dc : B 1 = 1) (h : ℝ) (n : ℕ) :
    fineMean (settledRamp H h n - h • ((n : ℝ) • 1 + fineNodes)) = -h * fineMean m := by
  have hs := ((((zeroth 1).const_smul (n : ℝ)).sub first).add
    (zeroth coarseNodes)).const_smul h
  have output : settledRamp H h n = h • (((n : ℝ) • B 1 - m) + B coarseNodes) := by
    convert hs.tsum_eq using 1
    unfold settledRamp
    apply tsum_congr
    intro k
    simp [map_smul, sub_smul]
  have centroid := (dc_preserves_mean B contract dc coarseNodes).trans radau_centroids.1
  have target := radau_centroids.2
  rw [output, dc]
  unfold fineMean at centroid target ⊢
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.one_apply, smul_eq_mul, mul_one]
  linear_combination h * centroid - h * target

/-- If the real frequency response is the weighted impulse series, the
settled stage error is exactly minus the macro length times its derivative.
The convergent vector first moment supplies absolute convergence of the real
compressed first moment. -/
theorem settled_ramp_derivative_lag (H : ℕ → (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (B : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (m : Fin 4 → ℝ) {f : ℝ → ℝ} {δ : ℝ}
    (zeroth : ∀ x, HasSum (fun k => H k x) (B x))
    (first : HasSum (fun k : ℕ => (k : ℝ) • H k 1) m)
    (response : ∀ r ∈ Icc (0 : ℝ) 1, HasSum (fun k => fineMean (H k 1) * r ^ k) (f r))
    (regular : HasDerivAt f δ 1)
    (contract : ∀ x, fineMean (fun i => (B x i) ^ 2) ≤ coarseMean (fun j => x j ^ 2))
    (dc : B 1 = 1) (h : ℝ) (n : ℕ) :
    fineMean (settledRamp H h n - h • ((n : ℝ) • 1 + fineNodes)) = -h * δ := by
  have row (i : Fin 4) : HasSum (fun k : ℕ => (k : ℝ) * H k 1 i) (m i) :=
    Pi.hasSum.mp first i
  have weighted := (((((row 0).mul_left 3).add (row 1)).add
    ((row 2).mul_left 3)).add (row 3)).div_const 8
  have scalar : HasSum (fun k : ℕ => fineMean (H k 1) * k) (fineMean m) := by
    apply weighted.congr_fun
    intro k
    unfold fineMean
    ring
  have absolute : Summable (fun k : ℕ => |fineMean (H k 1)| * k) := by
    simpa using scalar.summable.abs
  rw [settled_ramp_lag H B m zeroth first contract dc,
    derivative_eq_first_moment response absolute regular, scalar.tsum_eq]

/-- At least one fine stage incurs the magnitude of the aggregate lag. -/
theorem exists_stage_error {e : Fin 4 → ℝ} {h δ : ℝ}
    (lag : fineMean e = -h * δ) : ∃ i, h * δ ≤ |e i| := by
  by_contra! small
  have lower (i : Fin 4) : -(h * δ) < e i :=
    (neg_lt_neg (small i)).trans_le (neg_abs_le _)
  unfold fineMean at lag
  linarith only [lag, lower 0, lower 1, lower 2, lower 3]

/-- The resulting error occurs at a nominal fine stage for each positive
macro length. A finite-horizon ODE endpoint estimate would also require a
plant, startup data, and uniform impulse-tail estimates. -/
theorem stage_phase_barrier {e : Fin 4 → ℝ} {h δ : ℝ} (hh : 0 < h)
    (floor : phaseFloor ≤ δ) (lag : fineMean e = -h * δ) :
    ∃ i, h / 9 < h * phaseFloor ∧ h * phaseFloor ≤ |e i| := by
  obtain ⟨i, hi⟩ := exists_stage_error lag
  refine ⟨i, ?_, (mul_le_mul_of_nonneg_left floor hh.le).trans hi⟩
  simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left one_ninth_lt_phaseFloor hh

end Ramp

section Extrapolation

open MultirateWork.Allocation

/-- The extrapolating coefficients use the stored endpoint and the first
published coarse stage. -/
def affineHalf (old first : ℚ) : ℚ := (-old + 3 * first) / 2

def affineTwoThirds (old first : ℚ) : ℚ := -old + 2 * first

theorem affine_rows_reproduce (offset slope h : ℚ) :
    affineHalf offset (offset + slope * (h / 3)) = offset + slope * (h / 2) ∧
    affineTwoThirds offset (offset + slope * (h / 3)) = offset + slope * (2 * h / 3) := by
  constructor
  · unfold affineHalf
    ring
  · unfold affineTwoThirds
    ring

/-- Zero history, unit first coarse amplitude, zero final amplitude. -/
def affineControlInput : Fin 2 → ℚ := ![1, 0]

def affineControlOutput : Fin 4 → ℚ :=
  ![0, affineHalf 0 (affineControlInput 0), affineTwoThirds 0 (affineControlInput 0), 0]

/-- At the actual `2/3` publication cutoff the two extrapolated emissions spend
`57/32` against the received `3/4`. The later endpoint cannot pay this prefix. -/
theorem affine_prefix_deficit :
    energy radauFullAtNodes (2 / 3) affineControlInput = 3 / 4 ∧
    energy radauHalvesAtNodes (2 / 3) affineControlOutput = 57 / 32 ∧
    energy radauHalvesAtNodes (2 / 3) affineControlOutput -
      energy radauFullAtNodes (2 / 3) affineControlInput = 33 / 32 := by
  decide +kernel

/-- Scaling the normalized work by the macro length gives the exact reserve
needed by this one accepted prefix. -/
theorem affine_prefix_reserve (h reserve : ℚ) :
    h * energy radauHalvesAtNodes (2 / 3) affineControlOutput ≤
        reserve + h * energy radauFullAtNodes (2 / 3) affineControlInput ↔
      33 * h / 32 ≤ reserve := by
  rw [affine_prefix_deficit.1, affine_prefix_deficit.2.1]
  constructor <;> intro hbound <;> linarith only [hbound]

end Extrapolation

end Navier.Semantics.PassiveRadauPhase
