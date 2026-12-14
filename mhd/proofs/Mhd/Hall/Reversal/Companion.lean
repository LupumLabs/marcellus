import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Passive evolution of a Hall mode and its companion

The first coordinate is the visible amplitude. The second uses a unit-mass
primitive, so ordinary Euclidean norm measures the total retained field.
The real parameters are signed frequency, damping and detuning, in that order.
-/

namespace Mhd.HallReversal

open scoped InnerProductSpace
open NormedSpace

noncomputable section

abbrev PairState := EuclideanSpace ℂ (Fin 2)

/-- The normalized two-field generator. The imaginary diagonal changes phase only. -/
def companionGenerator (ω d h : ℝ) : PairState →L[ℂ] PairState :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ !₂[(ω : ℂ) * z 1, -(ω : ℂ) * z 0 - (d + Complex.I * h) * z 1]
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp <;> ring }

variable {ω d h t : ℝ} {z w : ℝ → PairState}

@[simp] theorem companionGenerator_zero (ω d h : ℝ) (x : PairState) :
    companionGenerator ω d h x 0 = (ω : ℂ) * x 1 := rfl

@[simp] theorem companionGenerator_one (ω d h : ℝ) (x : PairState) :
    companionGenerator ω d h x 1 = -(ω : ℂ) * x 0 - (d + Complex.I * h) * x 1 := rfl

def CompanionFlow (ω d h : ℝ) (z : ℝ → PairState) : Prop :=
  ∀ t, HasDerivAt z (companionGenerator ω d h (z t)) t

/-- The operator exponential works for all parameters, including a repeated root. -/
theorem exists_companionFlow (ω d h : ℝ) (x : PairState) :
    ∃ z, CompanionFlow ω d h z ∧ z 0 = x := by
  let G := (companionGenerator ω d h).restrictScalars ℝ
  refine ⟨fun t : ℝ ↦ exp (t • G) x, fun t ↦ ?_, by dsimp only; rw [zero_smul ℝ G, exp_zero]; rfl⟩
  simpa only [map_zero, add_zero] using!
    (hasDerivAt_exp_smul_const' G t).clm_apply (hasDerivAt_const t x)

theorem companionGenerator_power (ω d h : ℝ) (x : PairState) :
    (⟪x, companionGenerator ω d h x⟫_ℂ).re = -d * ‖x 1‖ ^ 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem CompanionFlow.energy_deriv (hz : CompanionFlow ω d h z) (t : ℝ) :
    HasDerivAt (fun s ↦ ‖z s‖ ^ 2) (-(2 * d) * ‖z t 1‖ ^ 2) t := by
  letI := InnerProductSpace.complexToReal (G := PairState)
  refine (hz t).norm_sq.congr_deriv ?_
  change 2 * (⟪z t, companionGenerator ω d h (z t)⟫_ℂ).re = _
  rw [companionGenerator_power]
  ring

private theorem CompanionFlow.companion_continuous (hz : CompanionFlow ω d h z) :
    Continuous (fun s ↦ z s 1) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 1).comp
    (continuous_iff_continuousAt.mpr fun s ↦ (hz s).continuousAt)

theorem CompanionFlow.loss (hz : CompanionFlow ω d h z) (t : ℝ) :
    ‖z 0‖ ^ 2 - ‖z t‖ ^ 2 = 2 * d * ∫ s in (0 : ℝ)..t, ‖z s 1‖ ^ 2 := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (f' := fun s ↦ -(2 * d) * ‖z s 1‖ ^ 2) (fun s _ ↦ hz.energy_deriv s)
    ((continuous_const.mul (hz.companion_continuous.norm.pow 2)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, neg_mul] at hi
  exact (neg_inj.mp (by rw [neg_sub, hi]))

theorem CompanionFlow.norm_le (hz : CompanionFlow ω d h z) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    ‖z t‖ ≤ ‖z 0‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonneg.mp ?_)
  rw [hz.loss]
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _)

/-- Contraction also controls separation, so the forward trajectory is unique. -/
theorem CompanionFlow.sub_norm_le (hz : CompanionFlow ω d h z) (hw : CompanionFlow ω d h w)
    (hd : 0 ≤ d) (ht : 0 ≤ t) : ‖z t - w t‖ ≤ ‖z 0 - w 0‖ := by
  have hsub : CompanionFlow ω d h (fun s ↦ z s - w s) := fun s ↦ by
    rw [map_sub]
    exact (hz s).sub (hw s)
  exact hsub.norm_le hd ht

theorem CompanionFlow.coord_deriv (hz : CompanionFlow ω d h z) (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun s ↦ z s i) (companionGenerator ω d h (z t) i) t :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℂ) i).hasFDerivAt.comp_hasDerivAt t (hz t)

theorem CompanionFlow.visible_deriv (hz : CompanionFlow ω d h z) (t : ℝ) :
    deriv (fun s ↦ z s 0) t = (ω : ℂ) * z t 1 :=
  (hz.coord_deriv 0 t).deriv

/-- Eliminating the companion gives the scalar damped wave with complex detuning. -/
theorem CompanionFlow.visible_wave (hz : CompanionFlow ω d h z) (t : ℝ) :
    deriv (deriv (fun s ↦ z s 0)) t =
      -(ω : ℂ) ^ 2 * z t 0 - (d + Complex.I * h) * deriv (fun s ↦ z s 0) t := by
  rw [show deriv (fun s ↦ z s 0) = fun s ↦ (ω : ℂ) * z s 1 from funext hz.visible_deriv,
    ((hz.coord_deriv 1 t).const_mul (ω : ℂ)).deriv, companionGenerator_one]
  ring

/-- Positive damping removes a strictly positive amount of mass on every
positive window for nonzero frequency and nontrivial initial state. -/
theorem CompanionFlow.loss_pos (hz : CompanionFlow ω d h z) (hd : 0 < d) (hω : ω ≠ 0)
    (hx : z 0 ≠ 0) (ht : 0 < t) : 0 < ‖z 0‖ ^ 2 - ‖z t‖ ^ 2 := by
  rw [hz.loss]
  refine mul_pos (by positivity) (intervalIntegral.integral_pos ht
    (hz.companion_continuous.norm.pow 2).continuousOn (fun _ _ ↦ sq_nonneg _) ?_)
  by_contra! hvanish
  have hv (s : ℝ) (hs : s ∈ Set.Icc 0 t) : z s 1 = 0 := by
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hvanish s hs) (sq_nonneg _)))
  have hzero : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht.le⟩
  have huniq := uniqueDiffOn_Icc ht 0 hzero
  have hconst : HasDerivWithinAt (fun s ↦ z s 1) 0 (Set.Icc 0 t) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℂ)).hasDerivWithinAt.congr_of_mem hv hzero
  have hder := ((hz.coord_deriv 1 0).hasDerivWithinAt.derivWithin huniq).symm.trans
    (hconst.derivWithin huniq)
  simp [hv 0 hzero, hω] at hder
  apply hx
  ext i
  fin_cases i
  · exact hder
  · exact hv 0 hzero

variable {g ξ σ : ℝ} {μ : ℂ}

/-- Full visible histories determine physical loss in the normalized two-field law
when the scaled reciprocal mean is known. The mass cancels from this formula. -/
theorem CompanionFlow.visible_loss
    (hz : CompanionFlow (g * ξ / σ) (-g * μ.im / σ ^ 2) (g * μ.re / σ ^ 2) z)
    (hg : g ≠ 0) (hξ : ξ ≠ 0) (t : ℝ) :
    ‖z 0‖ ^ 2 - ‖z t‖ ^ 2 =
      (-2 * μ.im / (g * ξ ^ 2)) * ∫ s in (0 : ℝ)..t, ‖deriv (fun r ↦ z r 0) s‖ ^ 2 := by
  have he (s : ℝ) : ‖deriv (fun r ↦ z r 0) s‖ ^ 2 =
      (g * ξ / σ) ^ 2 * ‖z s 1‖ ^ 2 := by
    rw [hz.visible_deriv, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, hz.loss, ← mul_assoc]
  congr 1
  rw [div_pow, mul_pow]
  field_simp

/-- Lift real solutions of the undetuned equations into complex Euclidean space. -/
private theorem real_flow {u v : ℝ → ℝ}
    (hu : ∀ t, HasDerivAt u (ω * v t) t)
    (hv : ∀ t, HasDerivAt v (-ω * u t - d * v t) t) :
    CompanionFlow ω d 0 (fun s ↦ !₂[(u s : ℂ), (v s : ℂ)]) := by
  intro t
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℂ)).symm
  have H : HasDerivAt (fun s ↦ ![(u s : ℂ), (v s : ℂ)])
      ![((ω * v t : ℝ) : ℂ), ((-ω * u t - d * v t : ℝ) : ℂ)] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact (hu t).ofReal_comp
    · exact (hv t).ofReal_comp
  refine (L.hasFDerivAt.comp_hasDerivAt t H).congr_deriv ?_
  ext i
  fin_cases i <;> simp [L]

/-- Unit incident preparation on the abrupt, lossless stack. -/
def abruptState (ω t : ℝ) : PairState :=
  !₂[(Real.cos (ω * t) : ℂ), ((-Real.sin (ω * t) : ℝ) : ℂ)]

private theorem phase_deriv (ω t : ℝ) : HasDerivAt (fun s ↦ ω * s) ω t := by
  simpa using (hasDerivAt_id' t).const_mul ω

theorem abruptState_flow (ω : ℝ) : CompanionFlow ω 0 0 (abruptState ω) := by
  apply real_flow (u := fun s ↦ Real.cos (ω * s)) (v := fun s ↦ -Real.sin (ω * s))
  · exact fun t ↦ (phase_deriv ω t).cos.congr_deriv (by ring)
  · exact fun t ↦ (phase_deriv ω t).sin.neg.congr_deriv (by ring)

/-- At a quarter period all the mass has moved to the companion. The original
amplitude returns with opposite sign at half a period, then with its initial sign. -/
theorem abruptState_recovery (hphase : ω * t = Real.pi / 2) :
    abruptState ω 0 = !₂[(1 : ℂ), 0] ∧
    abruptState ω t = !₂[(0 : ℂ), -1] ∧
    ‖abruptState ω 0‖ ^ 2 - ‖abruptState ω t‖ ^ 2 = 0 ∧
    abruptState ω (2 * t) 0 = -1 ∧ abruptState ω (4 * t) 0 = 1 := by
  have hπ : ω * (2 * t) = Real.pi := by linarith
  have h2π : ω * (4 * t) = 2 * Real.pi := by linarith
  rw [(abruptState_flow ω).loss]
  simp [abruptState, hphase, hπ, h2π]

/-- Regular formula at the repeated root with the same incident data. -/
def criticalState (ω t : ℝ) : PairState :=
  !₂[(((1 + ω * t) * Real.exp (-(ω * t)) : ℝ) : ℂ),
    ((-(ω * t) * Real.exp (-(ω * t)) : ℝ) : ℂ)]

theorem criticalState_flow (ω : ℝ) : CompanionFlow ω (2 * ω) 0 (criticalState ω) := by
  apply real_flow (u := fun s ↦ (1 + ω * s) * Real.exp (-(ω * s)))
    (v := fun s ↦ -(ω * s) * Real.exp (-(ω * s)))
  · intro t
    have hp := phase_deriv ω t
    exact ((hp.const_add 1).mul hp.neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring)
  · intro t
    have hp := phase_deriv ω t
    exact (hp.neg.mul hp.neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring)

/-- Unit-mass coordinates for a doubled primitive mass at fixed reciprocal mean. -/
def shelfState (ω t : ℝ) : PairState :=
  let x := ω / 2 * t
  !₂[(((Real.cos x + Real.sin x) * Real.exp (-x) : ℝ) : ℂ),
    ((-Real.sqrt 2 * Real.sin x * Real.exp (-x) : ℝ) : ℂ)]

theorem shelfState_flow (ω : ℝ) :
    CompanionFlow (ω / Real.sqrt 2) ω 0 (shelfState ω) := by
  apply real_flow
    (u := fun s ↦ (Real.cos (ω / 2 * s) + Real.sin (ω / 2 * s)) * Real.exp (-(ω / 2 * s)))
    (v := fun s ↦ -Real.sqrt 2 * Real.sin (ω / 2 * s) * Real.exp (-(ω / 2 * s)))
  · intro t
    have hp := phase_deriv (ω / 2) t
    refine ((hp.cos.add hp.sin).mul hp.neg.exp).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.add_apply]
    field_simp
    ring
  · intro t
    have hp := phase_deriv (ω / 2) t
    refine ((hp.sin.const_mul (-Real.sqrt 2)).mul hp.neg.exp).congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp
    ring_nf
    simp [Real.sq_sqrt]
    ring

theorem shelfState_quarter (hphase : ω * t = Real.pi / 2) :
    shelfState ω t = !₂[((Real.sqrt 2 * Real.exp (-(Real.pi / 4)) : ℝ) : ℂ),
      ((-Real.exp (-(Real.pi / 4)) : ℝ) : ℂ)] := by
  have hq : ω / 2 * t = Real.pi / 4 := by linarith
  have hs : -Real.sqrt 2 * (Real.sqrt 2 / 2) = -1 := by
    rw [neg_mul, ← mul_div_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simp [shelfState, hq, Real.sin_pi_div_four, Real.cos_pi_div_four, hs]

private theorem exp_separation {x : ℝ} (hx : 0 ≤ x) :
    (1 + 2 * x) * Real.exp (-(2 * x)) < Real.sqrt 2 * Real.exp (-x) := by
  have hs : 7 / 5 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hq : (x / 2 + 1) ^ 2 ≤ Real.exp x := by
    calc
      _ ≤ (Real.exp (x / 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) 2
      _ = _ := by rw [sq, ← Real.exp_add, add_halves]
  calc
    _ < Real.sqrt 2 * Real.exp x * Real.exp (-(2 * x)) := by
      apply mul_lt_mul_of_pos_right _ (Real.exp_pos _)
      calc
        _ < 7 / 5 * (x / 2 + 1) ^ 2 := by nlinarith [sq_nonneg (x - 6 / 7)]
        _ ≤ _ := mul_le_mul hs hq (sq_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_assoc, ← Real.exp_add, show x + -(2 * x) = -x by ring]

/-- For the same reciprocal coefficient, doubling the primitive mass changes the
visible signal already at the quarter turn. Both preparations are identical. -/
theorem matched_mean_distinct_visible
    (hω : g * ξ / σ = ω) (hd : -g * μ.im / σ ^ 2 = 2 * ω) (hh : μ.re = 0)
    (hphase : ω * t = Real.pi / 2) :
    (Real.sqrt 2 * σ) ^ 2 = 2 * σ ^ 2 ∧
    CompanionFlow (g * ξ / σ) (-g * μ.im / σ ^ 2) (g * μ.re / σ ^ 2) (criticalState ω) ∧
    CompanionFlow (g * ξ / (Real.sqrt 2 * σ)) (-g * μ.im / (Real.sqrt 2 * σ) ^ 2)
      (g * μ.re / (Real.sqrt 2 * σ) ^ 2) (shelfState ω) ∧
    criticalState ω 0 = !₂[(1 : ℂ), 0] ∧ shelfState ω 0 = !₂[(1 : ℂ), 0] ∧
    (criticalState ω t 0).re < (shelfState ω t 0).re := by
  have hmass : (Real.sqrt 2 * σ) ^ 2 = 2 * σ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨hmass, ?_, ?_, by simp [criticalState], by simp [shelfState], ?_⟩
  · rw [hω, hd, hh, mul_zero, zero_div]
    exact criticalState_flow ω
  · rw [hmass, div_mul_eq_div_div_swap, div_mul_eq_div_div_swap (-g * μ.im), hd, hω, hh,
      mul_zero, zero_div, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact shelfState_flow ω
  · rw [shelfState_quarter hphase]
    simp only [criticalState, hphase, WithLp.ofLp_toLp, Matrix.cons_val_zero, Complex.ofReal_re]
    rw [show Real.pi / 2 = 2 * (Real.pi / 4) by ring]
    exact exp_separation (by positivity)


/-- The exact square-stack scale and the critical ramp mean give a concrete
instance with two unequal signals. The zero of time is the same in both laws. -/
theorem square_shelf_calibration :
    let σ := 1 / Real.sqrt 48
    let μ := -Complex.I * ((Real.pi / Real.sqrt 3 : ℝ) : ℂ)
    let ξ := 2 * Real.pi
    let ω := ξ * Real.sqrt 48
    let t := 1 / (4 * Real.sqrt 48)
    σ ^ 2 = 1 / 48 ∧ (Real.sqrt 2 * σ) ^ 2 = 1 / 24 ∧ ω * t = Real.pi / 2 ∧
    CompanionFlow (ξ / σ) (-μ.im / σ ^ 2) 0 (criticalState ω) ∧
    CompanionFlow (ξ / (Real.sqrt 2 * σ)) (-μ.im / (Real.sqrt 2 * σ) ^ 2) 0 (shelfState ω) ∧
    (criticalState ω t 0).re < (shelfState ω t 0).re := by
  intro σ μ ξ ω t
  have hs : σ ^ 2 = 1 / 48 := by
    rw [show σ = 1 / Real.sqrt 48 from rfl, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hω : 1 * ξ / σ = ω := by simp [σ, ω]
  have ht : ω * t = Real.pi / 2 := by
    dsimp [ω, t, ξ]
    field_simp
    norm_num
  have hd : -1 * μ.im / σ ^ 2 = 2 * ω := by
    have hsqrt : Real.sqrt 48 = 4 * Real.sqrt 3 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
      nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [hs]
    simp [μ, ω, ξ, hsqrt]
    field_simp
    ring_nf
    simp [Real.sq_sqrt]
    ring
  have hh : μ.re = 0 := by simp [μ]
  obtain ⟨hm, hc, hw, _, _, hlt⟩ := matched_mean_distinct_visible hω hd hh ht
  refine ⟨hs, by rw [hm, hs]; norm_num, ht, ?_, ?_, hlt⟩
  · simpa only [one_mul, neg_mul, hh, zero_div] using hc
  · simpa only [one_mul, neg_mul, hh, zero_div] using hw

/-- The integrated loss at critical damping is regular at every time. -/
theorem criticalState_loss (ω t : ℝ) :
    2 * (2 * ω) * (∫ s in (0 : ℝ)..t, ‖criticalState ω s 1‖ ^ 2) =
      1 - Real.exp (-2 * ω * t) * ((1 + ω * t) ^ 2 + (ω * t) ^ 2) := by
  rw [← (criticalState_flow ω).loss]
  have hs : Real.exp (-(ω * t)) ^ 2 = Real.exp (-2 * ω * t) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, criticalState,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    mul_pow, neg_sq, hs]
  simp
  ring

/-- At a quarter turn the unobserved half of the companion mass is present in
the full norm despite its absence in the projection onto the outer companion. -/
theorem shelfState_partition (hphase : ω * t = Real.pi / 2) :
    ‖shelfState ω t‖ ^ 2 = 3 * Real.exp (-(Real.pi / 2)) ∧
    ‖shelfState ω t‖ ^ 2 - ‖shelfState ω t 0‖ ^ 2 -
      ‖shelfState ω t 1 / (Real.sqrt 2 : ℂ)‖ ^ 2 = Real.exp (-(Real.pi / 2)) / 2 := by
  rw [shelfState_quarter hphase]
  have hs : Real.exp (-(Real.pi / 4)) ^ 2 = Real.exp (-(Real.pi / 2)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, norm_div, Complex.norm_real, Real.norm_eq_abs,
    div_pow, sq_abs, mul_pow, neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hs]
  constructor <;> ring

end

end Mhd.HallReversal
