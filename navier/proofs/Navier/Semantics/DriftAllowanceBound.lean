import Navier.Semantics.DriftTube

/-! Thin-layer bound on the drift acting on a reference.

A form `C` is read through its curvatures `φ''` (the poloidal strain coordinates), slopes
`φ' = K φ''` and values `φ = K φ'`. With the values of the test moved to its slopes by `Kstar`,
the volume terms of the drift on `C` pair one slope density `Q` with the test slopes
(`driftVolume_slope_form`), so `‖driftChannel‖ ≤ |α| √(q ^ 2 h / ρ) ‖Q‖`. The layer split
`φ' s = φ' 1 - ∫_s^1 φ''`, `φ s = φ 1 - ∫_s^1 φ'` writes `Q` as
* `ω₁ W ⊗ (-J φ' 1) + ρ h V ⊗ (-J φ 1)`, `ω₁ = ρ / (q ^ 2 h)`, `W = U + h (1 - s) g`,
  `V = Kstar U + Kstar (U χ) + J_x / (q ^ 2 h)`: advection, shear and jet kept together in the
  top slope and the top value, bounded by the Gram form of `‖W‖ ^ 2`, `⟨W, V⟩`, `‖V‖ ^ 2`;
* the turned remainders `ω₁ (U Kstar φ'' + h g Kstar Kstar φ'')` and `ρ h Kstar (U Kstar φ')`,
  bounded through `(∫_s^1 f) ^ 2 ≤ (1 - s) ∫_s^1 f ^ 2` with the curvature read on `[s0, 1]`
  above the split level and on `[0, 1]` below it, and `‖Kstar f‖ ≤ ∫ |f|`;
* the lift `(ρ / q ^ 2) (C_r ⊗ (-J η) + C_i ⊗ η)`, of norm `(ρ / q ^ 2) ‖C‖ ‖η‖`.
`LayerAt` holds the one-sided profile words; no relation between the speed and the shear is
used. The tangential traction is at most `|α| √(μ q / 2) |U_s| ‖η‖` in the dissipation dual. -/

namespace Navier.Semantics.DriftAllowanceBound

open Set Filter MeasureTheory FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceCellCertificate
open FreeSurfaceModeFamily FreeSurfaceModeStateSpace FreeSurfaceModeTraction FreeSurfaceModeCrosswind
open DriftKernel DriftLoad DriftPort DriftTube
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### Tails of a depth profile -/

section Tails

private theorem interval_integrable (f : L2) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable f volume a b := by
  have whole : IntegrableOn f (Icc (0 : ℝ) 1) volume := (Lp.memLp f).integrable one_le_two
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
    (whole.mono_set (Icc_subset_Icc ha hb))

/-- The tail is the integral over the suffix: `tail f s = ∫_s^1 f`. -/
theorem tail_eq_integral (f : L2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    tail f s = ∫ σ in s..1, f σ := by
  unfold tail
  rw [trace_primitive, primitive_eq_interval f (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num),
    primitive_eq_interval f hs]
  exact intervalIntegral.integral_interval_sub_left (interval_integrable f le_rfl zero_le_one le_rfl)
    (interval_integrable f le_rfl hs.1 hs.2)

/-- `Kstar f` is the tail pointwise. -/
theorem Kstar_coe (f : L2) : Kstar f =ᵐ[unitMeasure] tail f := by
  change (trace f • one - K f : L2) =ᵐ[unitMeasure] _
  filter_upwards [Lp.coeFn_sub (trace f • one) (K f), Lp.coeFn_smul (trace f) one, one_coe,
    K_coe f] with s sub smul unit prim
  rw [sub, Pi.sub_apply, smul, Pi.smul_apply, unit, prim, smul_eq_mul, mul_one]
  rfl

private theorem tail_continuous (f : L2) : Continuous (tail f) :=
  continuous_const.sub (primitive_continuous f)

/-- The indicator of the upper depths `[s0, 1]`, essentially bounded. -/
def cutoff (s0 : ℝ) : Lp ℝ ∞ unitMeasure :=
  indicatorConstLp ∞ (measurableSet_Icc : MeasurableSet (Icc s0 (1 : ℝ))) (measure_ne_top _ _) (1 : ℝ)

/-- A profile restricted to the upper depths `[s0, 1]`. -/
def upper (s0 : ℝ) : L2 →L[ℝ] L2 := mulL (cutoff s0)

/-- The restriction is the indicator pointwise. -/
theorem upper_coe (s0 : ℝ) (f : L2) : upper s0 f =ᵐ[unitMeasure] (Icc s0 1).indicator f := by
  filter_upwards [mulL_coe (cutoff s0) f, indicatorConstLp_coeFn (p := ∞) (μ := unitMeasure)
    (s := Icc s0 (1 : ℝ)) (hs := measurableSet_Icc) (hμs := measure_ne_top _ _) (c := (1 : ℝ))]
    with σ product unit
  rw [upper, product, show (cutoff s0 : ℝ → ℝ) σ = _ from unit]
  by_cases inside : σ ∈ Icc s0 1
  · simp [indicator_of_mem inside]
  · simp [indicator_of_notMem inside]

/-- Above the level the tail reads only the restriction. -/
theorem tail_upper (f : L2) {s0 s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (level : s0 ≤ s) :
    tail (upper s0 f) s = tail f s := by
  rw [tail_eq_integral _ hs, tail_eq_integral _ hs]
  apply intervalIntegral.integral_congr_ae
  have pointwise := (ae_restrict_iff' measurableSet_Icc).mp (upper_coe s0 f)
  filter_upwards [pointwise] with σ same inside
  rw [uIoc_of_le hs.2] at inside
  rw [same ⟨hs.1.trans inside.1.le, inside.2⟩,
    indicator_of_mem (show σ ∈ Icc s0 1 from ⟨level.trans inside.1.le, inside.2⟩)]

/-- Suffix Cauchy-Schwarz above the level: `(∫_s^1 f) ^ 2 ≤ (1 - s) ‖f|[s0,1]‖ ^ 2`. -/
theorem tail_sq_le_upper (f : L2) {s0 s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (level : s0 ≤ s) :
    tail f s ^ 2 ≤ (1 - s) * ‖upper s0 f‖ ^ 2 := by
  rw [← tail_upper f hs level]
  exact tail_sq_le _ hs

/-- The double tail `Kstar Kstar f` from a weighted bound on the tail over the suffix:
`(∫_s^1 ∫_σ^1 f) ^ 2 ≤ (1 - s) ^ 3 / 2 N ^ 2`. -/
theorem tail_Kstar_sq_le (f : L2) {s N : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (bound : ∀ σ ∈ Icc s 1, tail f σ ^ 2 ≤ (1 - σ) * N ^ 2) :
    tail (Kstar f) s ^ 2 ≤ (1 - s) ^ 3 / 2 * N ^ 2 := by
  have value : tail (Kstar f) s = ∫ σ in s..1, tail f σ := by
    rw [tail_eq_integral _ hs]
    apply intervalIntegral.integral_congr_ae
    have pointwise := (ae_restrict_iff' measurableSet_Icc).mp (Kstar_coe f)
    filter_upwards [pointwise] with σ same inside
    rw [uIoc_of_le hs.2] at inside
    exact same ⟨hs.1.trans inside.1.le, inside.2⟩
  have continuous : ContinuousOn (fun σ => (tail f σ : ℂ)) (Icc s 1) :=
    (Complex.continuous_ofReal.comp (tail_continuous f)).continuousOn
  have cs := DriftShearBound.norm_integral_sq_le hs.2 continuous
  simp only [intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] at cs
  have mono : ∫ σ in s..1, tail f σ ^ 2 ≤ ∫ σ in s..1, (1 - σ) * N ^ 2 :=
    intervalIntegral.integral_mono_on hs.2 (((tail_continuous f).pow 2).intervalIntegrable _ _)
      ((continuous_const.sub continuous_id).mul continuous_const |>.intervalIntegrable _ _)
      bound
  have exact : ∫ σ in s..1, (1 - σ) * N ^ 2 = (1 - s) ^ 2 / 2 * N ^ 2 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
      intervalIntegrable_const intervalIntegral.intervalIntegrable_id, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [value]
  have weight : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  calc (∫ σ in s..1, tail f σ) ^ 2 ≤ (1 - s) * ∫ σ in s..1, tail f σ ^ 2 := cs
    _ ≤ (1 - s) * ((1 - s) ^ 2 / 2 * N ^ 2) := by
        rw [← exact]
        exact mul_le_mul_of_nonneg_left mono weight
    _ = (1 - s) ^ 3 / 2 * N ^ 2 := by ring

end Tails

/-! ### Remainders of the layer split -/

section Remainders

/-- The norm of a profile is the integral of its square. -/
theorem norm_sq_eq_integral (F : L2) : ‖F‖ ^ 2 = ∫ s, F s ^ 2 ∂unitMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  funext s
  simp only [RCLike.inner_apply, conj_trivial, sq]

private theorem unit_bound (n : ℕ) : ∀ᵐ s ∂unitMeasure, ‖(1 - s) ^ n‖ ≤ 1 := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.2 hs.2) n)]
  exact pow_le_one₀ (sub_nonneg.2 hs.2) (by linarith [hs.1])

private theorem root_bound : ∀ᵐ s ∂unitMeasure, ‖Real.sqrt (1 - s)‖ ≤ 1 := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
  linarith [hs.1]

/-- The speed moment integrand `(1 - s) U ^ 2` is integrable. -/
theorem speed_integrable (U : Lp ℝ ∞ unitMeasure) :
    Integrable (fun s => (1 - s) * U s ^ 2) unitMeasure := by
  have square := ((Lp.memLp U).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ ∞)).integrable_sq
  exact square.bdd_mul (c := 1) (f := fun s => 1 - s)
    (continuous_const.sub continuous_id).aestronglyMeasurable (by simpa using unit_bound 1)

/-- The shear moment integrand `(1 - s) ^ 3 g ^ 2` is integrable. -/
theorem shear_integrable (g : L2) : Integrable (fun s => (1 - s) ^ 3 * g s ^ 2) unitMeasure :=
  (Lp.memLp g).integrable_sq.bdd_mul (c := 1)
    ((continuous_const.sub continuous_id).pow 3).aestronglyMeasurable (unit_bound 3)

/-- The speed mass integrand `|U| √(1 - s)` is integrable. -/
theorem mass_integrable (U : Lp ℝ ∞ unitMeasure) :
    Integrable (fun s => |U s| * Real.sqrt (1 - s)) unitMeasure :=
  ((Lp.memLp U).integrable le_top).abs.mul_bdd (c := 1)
    (continuous_const.sub continuous_id).sqrt.aestronglyMeasurable root_bound

/-- The tail of a profile with a split level `s0`: above the level it reads the restriction,
below it the whole profile. -/
private theorem tail_sq_split (f : L2) {s0 s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    tail f s ^ 2 ≤ (1 - s) * (‖upper s0 f‖ ^ 2 + (Icc 0 s0).indicator (fun _ => ‖f‖ ^ 2) s) := by
  have weight : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  by_cases level : s0 ≤ s
  · have bound := tail_sq_le_upper f hs level
    have : 0 ≤ (Icc 0 s0).indicator (fun _ => ‖f‖ ^ 2) s :=
      indicator_nonneg (fun _ _ => sq_nonneg _) s
    nlinarith
  · have below : s ∈ Icc 0 s0 := ⟨hs.1, (not_le.1 level).le⟩
    rw [indicator_of_mem below]
    have bound := tail_sq_le f hs
    nlinarith [sq_nonneg ‖upper s0 f‖]

/-- The double tail with a split level. -/
private theorem tail_Kstar_sq_split (f : L2) {s0 s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    tail (Kstar f) s ^ 2 ≤
      (1 - s) ^ 3 / 2 * (‖upper s0 f‖ ^ 2 + (Icc 0 s0).indicator (fun _ => ‖f‖ ^ 2) s) := by
  have weight : 0 ≤ (1 - s) ^ 3 / 2 := by have := sub_nonneg.2 hs.2; positivity
  by_cases level : s0 ≤ s
  · have bound := tail_Kstar_sq_le f hs (N := ‖upper s0 f‖) fun σ hσ =>
      tail_sq_le_upper f ⟨hs.1.trans hσ.1, hσ.2⟩ (level.trans hσ.1)
    have : 0 ≤ (Icc 0 s0).indicator (fun _ => ‖f‖ ^ 2) s :=
      indicator_nonneg (fun _ _ => sq_nonneg _) s
    nlinarith
  · have below : s ∈ Icc 0 s0 := ⟨hs.1, (not_le.1 level).le⟩
    rw [indicator_of_mem below]
    have bound := tail_Kstar_sq_le f hs (N := ‖f‖) fun σ hσ =>
      tail_sq_le f ⟨hs.1.trans hσ.1, hσ.2⟩
    nlinarith [sq_nonneg ‖upper s0 f‖]

private theorem split_integral {g : ℝ → ℝ} (hg : Integrable g unitMeasure) (s0 A B : ℝ) :
    ∫ s, g s * (A + (Icc 0 s0).indicator (fun _ => B) s) ∂unitMeasure =
      A * ∫ s, g s ∂unitMeasure + B * ∫ s in Icc 0 s0, g s ∂unitMeasure := by
  have pointwise : (fun s => g s * (A + (Icc 0 s0).indicator (fun _ => B) s)) =
      fun s => A * g s + (Icc 0 s0).indicator (fun s => B * g s) s := by
    funext s
    by_cases inside : s ∈ Icc 0 s0
    · simp only [indicator_of_mem inside]
      ring
    · simp only [indicator_of_notMem inside]
      ring
  rw [pointwise, integral_add (hg.const_mul A) ((hg.const_mul B).indicator measurableSet_Icc),
    integral_const_mul, integral_indicator measurableSet_Icc, integral_const_mul]

private theorem split_integrable {g : ℝ → ℝ} (hg : Integrable g unitMeasure) (s0 A B : ℝ) :
    Integrable (fun s => g s * (A + (Icc 0 s0).indicator (fun _ => B) s)) unitMeasure := by
  have pointwise : (fun s => g s * (A + (Icc 0 s0).indicator (fun _ => B) s)) =
      fun s => A * g s + (Icc 0 s0).indicator (fun s => B * g s) s := by
    funext s
    by_cases inside : s ∈ Icc 0 s0
    · simp only [indicator_of_mem inside]
      ring
    · simp only [indicator_of_notMem inside]
      ring
  rw [pointwise]
  exact (hg.const_mul A).add ((hg.const_mul B).indicator measurableSet_Icc)

/-- **Speed remainder.** With the split `φ' = φ' 1 - Kstar φ''`, the speed times the tail of
the curvature: `‖U Kstar f‖ ^ 2 ≤ ‖f|[s0,1]‖ ^ 2 ∫ (1 - s) U ^ 2 + ‖f‖ ^ 2 ∫_0^s0 (1 - s) U ^ 2`. -/
theorem speed_remainder_sq_le (U : Lp ℝ ∞ unitMeasure) (f : L2) (s0 : ℝ) :
    ‖mulL U (Kstar f)‖ ^ 2 ≤ ‖upper s0 f‖ ^ 2 * ∫ s, (1 - s) * U s ^ 2 ∂unitMeasure +
      ‖f‖ ^ 2 * ∫ s in Icc 0 s0, (1 - s) * U s ^ 2 ∂unitMeasure := by
  rw [norm_sq_eq_integral, ← split_integral (speed_integrable U)]
  apply integral_mono_ae (Lp.memLp (mulL U (Kstar f))).integrable_sq
    (split_integrable (speed_integrable U) _ _ _)
  filter_upwards [mulL_coe U (Kstar f), Kstar_coe f, ae_restrict_mem measurableSet_Icc]
    with s product tailed hs
  rw [product, tailed]
  have bound := tail_sq_split f (s0 := s0) hs
  calc (U s * tail f s) ^ 2 = U s ^ 2 * tail f s ^ 2 := by ring
    _ ≤ U s ^ 2 * ((1 - s) * (‖upper s0 f‖ ^ 2 + (Icc 0 s0).indicator (fun _ => ‖f‖ ^ 2) s)) :=
        mul_le_mul_of_nonneg_left bound (sq_nonneg _)
    _ = _ := by ring

/-- **Shear remainder.** The shear times the double tail of the curvature:
`‖g Kstar Kstar f‖ ^ 2 ≤ (‖f|[s0,1]‖ ^ 2 ∫ (1 - s) ^ 3 g ^ 2 + ‖f‖ ^ 2 ∫_0^s0 (1 - s) ^ 3 g ^ 2) / 2`. -/
theorem shear_remainder_sq_le (g f : L2) (s0 : ℝ) :
    ‖shearMul g (Kstar f)‖ ^ 2 ≤ (‖upper s0 f‖ ^ 2 * ∫ s, (1 - s) ^ 3 * g s ^ 2 ∂unitMeasure +
      ‖f‖ ^ 2 * ∫ s in Icc 0 s0, (1 - s) ^ 3 * g s ^ 2 ∂unitMeasure) / 2 := by
  rw [norm_sq_eq_integral, ← split_integral (shear_integrable g)]
  have half : (∫ s, (1 - s) ^ 3 * g s ^ 2 *
      (‖upper s0 f‖ ^ 2 + (Icc 0 s0).indicator (fun _ => ‖f‖ ^ 2) s) ∂unitMeasure) / 2 =
      ∫ s, (1 - s) ^ 3 * g s ^ 2 *
        (‖upper s0 f‖ ^ 2 + (Icc 0 s0).indicator (fun _ => ‖f‖ ^ 2) s) / 2 ∂unitMeasure := by
    rw [integral_div]
  rw [half]
  apply integral_mono_ae (Lp.memLp (shearMul g (Kstar f))).integrable_sq
    ((split_integrable (shear_integrable g) _ _ _).div_const 2)
  filter_upwards [shearMul_coe g (Kstar f), ae_restrict_mem measurableSet_Icc] with s product hs
  rw [product]
  have bound := tail_Kstar_sq_split f (s0 := s0) hs
  calc (tail (Kstar f) s * g s) ^ 2 = g s ^ 2 * tail (Kstar f) s ^ 2 := by ring
    _ ≤ g s ^ 2 * ((1 - s) ^ 3 / 2 *
        (‖upper s0 f‖ ^ 2 + (Icc 0 s0).indicator (fun _ => ‖f‖ ^ 2) s)) :=
        mul_le_mul_of_nonneg_left bound (sq_nonneg _)
    _ = _ := by ring

private theorem measureUniv_unit : measureUnivNNReal unitMeasure = 1 := by
  have : unitMeasure univ = 1 := by
    simp [unitMeasure, Real.volume_Icc]
  simp [measureUnivNNReal, this]

/-- `Kstar` is bounded by the mass: `‖Kstar g‖ ≤ ∫ |g|`. -/
theorem Kstar_norm_le_mass (g : L2) : ‖Kstar g‖ ≤ ∫ s, |g s| ∂unitMeasure := by
  have mass : 0 ≤ ∫ s, |g s| ∂unitMeasure := integral_nonneg fun _ => abs_nonneg _
  have bound := Lp.norm_le_of_ae_bound (f := Kstar g) mass (by
    filter_upwards [Kstar_coe g, ae_restrict_mem measurableSet_Icc] with s same hs
    rw [same, Real.norm_eq_abs, tail_eq_integral g hs, unitIntegral_eq_interval]
    refine (intervalIntegral.abs_integral_le_integral_abs hs.2).trans ?_
    exact intervalIntegral.integral_mono_interval hs.1 hs.2 le_rfl
      (ae_of_all _ fun _ => abs_nonneg _) (interval_integrable g le_rfl zero_le_one le_rfl).abs)
  rwa [measureUniv_unit, NNReal.coe_one, Real.one_rpow, one_mul] at bound

/-- **Value remainder.** The mass of the speed times the tail of a slope:
`‖Kstar (U Kstar f)‖ ≤ (∫ |U| √(1 - s)) ‖f‖`. -/
theorem value_remainder_le (U : Lp ℝ ∞ unitMeasure) (f : L2) :
    ‖Kstar (mulL U (Kstar f))‖ ≤ (∫ s, |U s| * Real.sqrt (1 - s) ∂unitMeasure) * ‖f‖ := by
  refine (Kstar_norm_le_mass _).trans ?_
  rw [← integral_mul_const]
  apply integral_mono_ae ((Lp.memLp (mulL U (Kstar f))).integrable one_le_two).abs
    ((mass_integrable U).mul_const _)
  filter_upwards [mulL_coe U (Kstar f), Kstar_coe f, ae_restrict_mem measurableSet_Icc]
    with s product tailed hs
  rw [product, tailed, abs_mul]
  have root : |tail f s| ≤ Real.sqrt (1 - s) * ‖f‖ := by
    rw [← Real.sqrt_sq (norm_nonneg f), ← Real.sqrt_mul (sub_nonneg.2 hs.2), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (tail_sq_le f hs)
  calc |U s| * |tail f s| ≤ |U s| * (Real.sqrt (1 - s) * ‖f‖) :=
        mul_le_mul_of_nonneg_left root (abs_nonneg _)
    _ = |U s| * Real.sqrt (1 - s) * ‖f‖ := by ring

end Remainders

/-! ### Phase pairs -/

section Pairs

private theorem pair_norm_sq (F : PhasePair) : ‖F‖ ^ 2 = ‖F 0‖ ^ 2 + ‖F 1‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

/-- The turn on the right moves to the left with a sign. -/
theorem inner_pairTurn_right (A F : PhasePair) :
    inner ℝ A (pairTurn F) = -inner ℝ (pairTurn A) F := by
  rw [real_inner_comm F (pairTurn A), inner_pairTurn, inner_pairTurn, real_inner_comm (A 1) (F 0),
    real_inner_comm (A 0) (F 1)]
  ring

/-- Primitives of the test move to `Kstar` of the pairing. -/
theorem inner_pairMap_K (G F : PhasePair) :
    inner ℝ G (pairMap K F) = inner ℝ (pairMap Kstar G) F := by
  simp only [PiLp.inner_apply, pairMap_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm, Kstar_adjoint, real_inner_comm]

/-- The turn commutes with a map on one phase. -/
theorem pairTurn_pairMap (A : L2 →L[ℝ] L2) (F : PhasePair) :
    pairTurn (pairMap A F) = pairMap A (pairTurn F) := by
  apply PiLp.ext
  intro i
  fin_cases i
  · rfl
  · change -A (F 0) = A (-F 0)
    rw [map_neg]

/-- The turn of an outer product turns the phase vector. -/
theorem pairTurn_outer (f : L2) (w : PhaseVector) : pairTurn (outer f w) = outer f (phaseTurn w) := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change w 1 • f = phaseTurn w 0 • f
    simp [phaseTurn_apply]
  · change -(w 0 • f) = phaseTurn w 1 • f
    simp [phaseTurn_apply, neg_smul]

/-- The turn is an isometry of phase pairs. -/
theorem pairTurn_norm (F : PhasePair) : ‖pairTurn F‖ = ‖F‖ := by
  have square : ‖pairTurn F‖ ^ 2 = ‖F‖ ^ 2 := by
    rw [pair_norm_sq, pair_norm_sq, pairTurn_zero, pairTurn_one, norm_neg]
    ring
  nlinarith [norm_nonneg (pairTurn F), norm_nonneg F]

/-- Pairing of two outer products: `⟨f ⊗ u, g ⊗ w⟩ = ⟨f, g⟩ ⟨u, w⟩`. -/
theorem inner_outer_outer (f g : L2) (u w : PhaseVector) :
    inner ℝ (outer f u) (outer g w) = inner ℝ f g * inner ℝ u w := by
  rw [outer_inner, outer_apply, outer_apply, real_inner_smul_right, real_inner_smul_right,
    PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The square norm of a sum of two outer products. -/
theorem norm_outer_add_sq (f g : L2) (u w : PhaseVector) :
    ‖outer f u + outer g w‖ ^ 2 =
      ‖f‖ ^ 2 * ‖u‖ ^ 2 + 2 * (inner ℝ f g * inner ℝ u w) + ‖g‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, inner_outer_outer, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_outer_outer, inner_outer_outer,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- A map on one phase squares phase by phase. -/
private theorem pairwise_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] L2 →L[ℝ] L2) (e : E) (F : PhasePair) :
    ‖pairwise B e F‖ ^ 2 = ‖B e (F 0)‖ ^ 2 + ‖B e (F 1)‖ ^ 2 := by
  rw [pair_norm_sq, pairwise_apply, pairwise_apply]

private theorem pairMap_norm_sq (A : L2 →L[ℝ] L2) (F : PhasePair) :
    ‖pairMap A F‖ ^ 2 = ‖A (F 0)‖ ^ 2 + ‖A (F 1)‖ ^ 2 := by
  rw [pair_norm_sq, pairMap_apply, pairMap_apply]

end Pairs

/-! ### Readers of a reference -/

section Readers

variable (p : Point) (k : Frequency)

/-- Curvatures `φ''` of the two phases of a form: the poloidal strain coordinates of its
velocity. -/
def curvature : W p k →L[ℝ] PhasePair :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => L2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ((PiLp.proj 2 (fun _ : Fin 2 => L2) 0).comp
      (strainCoordinates p k).symm.toContinuousLinearMap).comp
        (PiLp.proj 2 (fun _ : Fin 2 => ScalarV p k) i))).comp (formVelocity p k)

/-- Phase `i` of the curvature is the poloidal strain coordinate. -/
theorem curvature_apply (C : W p k) (i : Fin 2) :
    curvature p k C i = (strainCoordinates p k).symm (formVelocity p k C i) 0 := rfl

/-- The top values `trace F i = ∫ F i` of a phase pair. -/
def pairTrace : PhasePair →L[ℝ] PhaseVector :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => trace.comp (PiLp.proj 2 (fun _ : Fin 2 => L2) i))

/-- Phase `i` of the top values. -/
theorem pairTrace_apply (F : PhasePair) (i : Fin 2) : pairTrace F i = trace (F i) := rfl

/-- Slopes `φ' = K φ''` of a form. -/
def formSlopes : W p k →L[ℝ] PhasePair := (pairMap K).comp (curvature p k)

/-- Top slopes `φ' 1 = ∫ φ''` of a form. -/
def topSlope : W p k →L[ℝ] PhaseVector := pairTrace.comp (curvature p k)

/-- Top values `φ 1 = ∫ φ'` of a form: the normal trace of its velocity. -/
def topValue : W p k →L[ℝ] PhaseVector := pairTrace.comp (formSlopes p k)

/-- Curvatures of a form on the upper depths `[s0, 1]`. -/
def upperCurvature (s0 : ℝ) : W p k →L[ℝ] PhasePair := (pairMap (upper s0)).comp (curvature p k)

/-- The slopes of the velocity of a form are `K` of its curvatures. -/
theorem slopes_form (C : W p k) :
    slopes p k (velocity p k (stateInclusion p k C)) = formSlopes p k C := by
  apply PiLp.ext
  intro i
  rw [stateInclusion_velocity, slopes_inclusion]
  rfl

/-- The top values are the normal trace of the velocity. -/
theorem normalTrace_form (C : W p k) :
    normalTrace p k (velocity p k (stateInclusion p k C)) = topValue p k C := by
  apply PiLp.ext
  intro i
  rw [normalTrace_slopes, slopes_form]
  rfl

/-- The height of a form. -/
theorem physicalHeight_form (C : W p k) :
    physicalHeight p k (stateInclusion p k C) = formPhysicalHeight p k C := rfl

/-- The layer split of a slope: `K f = (∫ f) one - Kstar f`, i.e. `φ' s = φ' 1 - ∫_s^1 φ''`. -/
theorem K_split (f : L2) : K f = trace f • one - Kstar f := by
  change K f = trace f • one - (trace f • one - K f)
  abel

end Readers

/-! ### The drift on a reference in slope form -/

section SlopeForm

variable (p : Point) (k : Frequency)

/-- Advection, shear and jet of a state `u` as one slope density against the test slopes: the
values of the test move to its slopes through `Kstar`. -/
theorem kinetic_slope_form (U : Lp ℝ ∞ unitMeasure) (g : L2) (j : L2 × L2) (u x : H p k) :
    advection p k U u x + shearVolume p k g u x + jVolume p k j (normalTrace p k u) x =
      windWave k * inner ℝ (-pairTurn ((p.1.density * p.1.depth) •
            pairMap Kstar (pairwise mulL U (values p k u)) +
          (p.1.density / (waveNumber k ^ 2 * p.1.depth)) • pairwise mulL U (slopes p k u) +
          (p.1.density / waveNumber k ^ 2) • pairwise shearMul g (slopes p k u)) +
        outer ((p.1.density / waveNumber k ^ 2) • j.1 + (p.1.density * p.1.depth) • Kstar j.2)
          (-phaseTurn (normalTrace p k u))) (slopes p k x) := by
  rw [advection_apply, shearVolume_apply, jVolume_apply, values_eq p k x, outer_inner_K,
    pairTurn_pairMap, inner_pairMap_K, inner_pairTurn_right, inner_pairTurn_right,
    inner_pairTurn_right]
  simp only [inner_add_left, inner_neg_left, real_inner_smul_left, map_add, map_smul,
    add_apply, smul_apply]
  ring

/-- The layer split of the reference: the slope density of advection and shear is the top
slope times `W = U + h (1 - s) g` and the top value times `Kstar U`, less the remainders of
`φ' = φ' 1 - Kstar φ''` and `φ = φ 1 - Kstar φ'`. -/
theorem reference_slope_split (U : Lp ℝ ∞ unitMeasure) (g : L2) (C : W p k) :
    (p.1.density * p.1.depth) •
          pairMap Kstar (pairwise mulL U (values p k (velocity p k (stateInclusion p k C)))) +
        (p.1.density / (waveNumber k ^ 2 * p.1.depth)) •
          pairwise mulL U (slopes p k (velocity p k (stateInclusion p k C))) +
        (p.1.density / waveNumber k ^ 2) •
          pairwise shearMul g (slopes p k (velocity p k (stateInclusion p k C))) =
      outer ((p.1.density / (waveNumber k ^ 2 * p.1.depth)) •
          (mulL U one + p.1.depth • shearMul g one)) (topSlope p k C) +
        outer ((p.1.density * p.1.depth) • Kstar (mulL U one)) (topValue p k C) -
        ((p.1.density / (waveNumber k ^ 2 * p.1.depth)) •
            (pairwise mulL U (pairMap Kstar (curvature p k C)) +
              p.1.depth • pairwise shearMul g (pairMap Kstar (curvature p k C))) +
          (p.1.density * p.1.depth) •
            pairMap Kstar (pairwise mulL U (pairMap Kstar (formSlopes p k C)))) := by
  have scalar : p.1.density / waveNumber k ^ 2 =
      p.1.density / (waveNumber k ^ 2 * p.1.depth) * p.1.depth := by
    have := p.2.depth.ne'
    field_simp
  rw [values_eq, slopes_form, scalar]
  apply PiLp.ext
  intro i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, pairMap_apply, pairwise_apply,
    outer_apply]
  set d := curvature p k C i
  have slope : formSlopes p k C i = K d := rfl
  have top : topSlope p k C i = trace d := rfl
  have value : topValue p k C i = trace (formSlopes p k C i) := rfl
  set f := formSlopes p k C i
  have speedSplit : mulL U f = trace d • mulL U one - mulL U (Kstar d) := by
    rw [slope, K_split d, map_sub, map_smul]
  have shearSplit : shearMul g f = trace d • shearMul g one - shearMul g (Kstar d) := by
    rw [slope, K_split d, map_sub, map_smul]
  have valueSplit : Kstar (mulL U (K f)) =
      trace f • Kstar (mulL U one) - Kstar (mulL U (Kstar f)) := by
    rw [K_split f, map_sub, map_smul, map_sub, map_smul]
  rw [speedSplit, shearSplit, valueSplit, top, value]
  module

/-- The leading slope profile of the layer, `W = U + h (1 - s) g`: the drift seen by the top
slope. -/
def layerWeight (c : DriftCoefficients) : L2 := mulL (speed c) one + p.1.depth • shearMul (shear c) one

/-- The leading value profile of the layer, `V = Kstar U + Kstar (U χ) + J_x / (q ^ 2 h)`: the
drift seen by the top value, advection and jet together. -/
def layerCarry (c : DriftCoefficients) : L2 :=
  Kstar (mulL (speed c) one) + Kstar (jet c).2 + (waveNumber k ^ 2 * p.1.depth)⁻¹ • (jet c).1

/-- The remainder of the slope split, `U Kstar φ'' + h g Kstar Kstar φ''`. -/
def slopeRemainder (c : DriftCoefficients) (C : W p k) : PhasePair :=
  pairwise mulL (speed c) (pairMap Kstar (curvature p k C)) +
    p.1.depth • pairwise shearMul (shear c) (pairMap Kstar (curvature p k C))

/-- The remainder of the value split, `Kstar (U Kstar φ')`. -/
def valueRemainder (c : DriftCoefficients) (C : W p k) : PhasePair :=
  pairMap Kstar (pairwise mulL (speed c) (pairMap Kstar (formSlopes p k C)))

/-- The slope density of the drift on a reference `C`: the leading terms in the top slope and
the top value, the turned remainders and the lift. -/
def slopeDensity (c : DriftCoefficients) (C : W p k) : PhasePair :=
  outer ((p.1.density / (waveNumber k ^ 2 * p.1.depth)) • layerWeight p c)
      (-phaseTurn (topSlope p k C)) +
    outer ((p.1.density * p.1.depth) • layerCarry p k c) (-phaseTurn (topValue p k C)) +
    pairTurn ((p.1.density / (waveNumber k ^ 2 * p.1.depth)) • slopeRemainder p k c C +
      (p.1.density * p.1.depth) • valueRemainder p k c C) +
    (p.1.density / waveNumber k ^ 2) •
      (outer (liftReal p k (lift c)) (-phaseTurn (formPhysicalHeight p k C)) +
        outer (liftImag p k (lift c)) (formPhysicalHeight p k C))

/-- **The drift on a reference in slope form.** The volume terms of the drift on `C` pair the
slope density with the slopes of the test. -/
theorem driftVolume_slope_form (c : DriftCoefficients) (C : W p k) (x : H p k) :
    driftVolume p k c (stateInclusion p k C) x =
      windWave k * inner ℝ (slopeDensity p k c C) (slopes p k x) := by
  change kineticVolume p k c _ x + heightVolume p k c _ x = _
  rw [kineticVolume_apply, heightVolume_apply, kinetic_slope_form, cVolume_slopes,
    reference_slope_split, normalTrace_form, physicalHeight_form]
  have jetScale : (p.1.density / waveNumber k ^ 2) • (jet c).1 =
      (p.1.density * p.1.depth) • ((waveNumber k ^ 2 * p.1.depth)⁻¹ • (jet c).1) := by
    rw [smul_smul]
    congr 1
    have := p.2.depth.ne'
    have := waveNumber_ne_zero k
    field_simp
  have density : slopeDensity p k c C =
      (-pairTurn (outer ((p.1.density / (waveNumber k ^ 2 * p.1.depth)) •
          (mulL (speed c) one + p.1.depth • shearMul (shear c) one)) (topSlope p k C) +
        outer ((p.1.density * p.1.depth) • Kstar (mulL (speed c) one)) (topValue p k C) -
        ((p.1.density / (waveNumber k ^ 2 * p.1.depth)) • slopeRemainder p k c C +
          (p.1.density * p.1.depth) • valueRemainder p k c C)) +
        outer ((p.1.density / waveNumber k ^ 2) • (jet c).1 +
          (p.1.density * p.1.depth) • Kstar (jet c).2) (-phaseTurn (topValue p k C))) +
      (p.1.density / waveNumber k ^ 2) •
        (outer (liftReal p k (lift c)) (-phaseTurn (formPhysicalHeight p k C)) +
          outer (liftImag p k (lift c)) (formPhysicalHeight p k C)) := by
    unfold slopeDensity layerWeight layerCarry
    rw [jetScale]
    simp only [map_add, map_sub, map_neg, map_smul, add_apply, smul_apply, pairTurn_outer]
    module
  rw [density]
  unfold slopeRemainder valueRemainder
  simp only [inner_add_left, real_inner_smul_left]
  ring

end SlopeForm

/-! ### The premise words and the bound -/

/-- The premise words of the drift layer over one cell: the split level `s0` and one-sided
bounds on the profile functionals. -/
structure LayerWords where
  /-- The split level `s0`: the curvature is read on `[s0, 1]`, the far moments on `[0, s0]`. -/
  level : ℝ
  /-- `γ_W ≥ ‖W‖ ^ 2`. -/
  weight : ℝ
  /-- `γ_V ≥ ‖V‖ ^ 2`. -/
  carry : ℝ
  /-- `γ_X ≥ |⟨W, V⟩|`. -/
  cross : ℝ
  /-- `γ_1 ≥ ∫ (1 - s) U ^ 2`. -/
  speed : ℝ
  /-- `γ_1f ≥ ∫_0^s0 (1 - s) U ^ 2`. -/
  speedFar : ℝ
  /-- `γ_3 ≥ ∫ (1 - s) ^ 3 g ^ 2`. -/
  shear : ℝ
  /-- `γ_3f ≥ ∫_0^s0 (1 - s) ^ 3 g ^ 2`. -/
  shearFar : ℝ
  /-- `m ≥ ∫ |U| √(1 - s)`. -/
  mass : ℝ
  /-- `Cw ≥` the lift kernel norm. -/
  lift : ℝ
  /-- `s ≥ |U_s|`. -/
  surface : ℝ

/-- The drift layer below its words at one time: the coefficients `c` at the point `p` and the
mode `k` have their profile functionals below the words `w`. No anchoring of the speed to the
shear is assumed. -/
structure LayerAt (p : Point) (k : Frequency) (c : DriftCoefficients) (w : LayerWords) : Prop where
  weightBound : ‖layerWeight p c‖ ^ 2 ≤ w.weight
  carryBound : ‖layerCarry p k c‖ ^ 2 ≤ w.carry
  crossBound : |inner ℝ (layerWeight p c) (layerCarry p k c)| ≤ w.cross
  speedBound : ∫ s, (1 - s) * speed c s ^ 2 ∂unitMeasure ≤ w.speed
  speedFarBound : ∫ s in Icc 0 w.level, (1 - s) * speed c s ^ 2 ∂unitMeasure ≤ w.speedFar
  shearBound : ∫ s, (1 - s) ^ 3 * shear c s ^ 2 ∂unitMeasure ≤ w.shear
  shearFarBound : ∫ s in Icc 0 w.level, (1 - s) ^ 3 * shear c s ^ 2 ∂unitMeasure ≤ w.shearFar
  massBound : ∫ s, |speed c s| * Real.sqrt (1 - s) ∂unitMeasure ≤ w.mass
  liftBound : liftNorm p k (lift c) ≤ w.lift
  surfaceBound : |surface c| ≤ w.surface

/-- Word order at one level: every word of `w` is below the word of `w'`. -/
structure LayerWords.Below (w w' : LayerWords) : Prop where
  level : w.level = w'.level
  weight : w.weight ≤ w'.weight
  carry : w.carry ≤ w'.carry
  cross : w.cross ≤ w'.cross
  speed : w.speed ≤ w'.speed
  speedFar : w.speedFar ≤ w'.speedFar
  shear : w.shear ≤ w'.shear
  shearFar : w.shearFar ≤ w'.shearFar
  mass : w.mass ≤ w'.mass
  lift : w.lift ≤ w'.lift
  surface : w.surface ≤ w'.surface

/-- Larger words keep the layer premise. -/
theorem LayerAt.mono {p : Point} {k : Frequency} {c : DriftCoefficients} {w w' : LayerWords}
    (layer : LayerAt p k c w) (below : w.Below w') : LayerAt p k c w' where
  weightBound := layer.weightBound.trans below.weight
  carryBound := layer.carryBound.trans below.carry
  crossBound := layer.crossBound.trans below.cross
  speedBound := layer.speedBound.trans below.speed
  speedFarBound := below.level ▸ layer.speedFarBound.trans below.speedFar
  shearBound := layer.shearBound.trans below.shear
  shearFarBound := below.level ▸ layer.shearFarBound.trans below.shearFar
  massBound := layer.massBound.trans below.mass
  liftBound := layer.liftBound.trans below.lift
  surfaceBound := layer.surfaceBound.trans below.surface

/-- **Monotone words.** If the layer holds at each time of `[a, b]` at the words of that time and
the words grow with time, it holds on the whole cell at the words of the right end. -/
theorem layer_of_monotone {p : Point} {k : Frequency} {a b : ℝ} {c : ℝ → DriftCoefficients}
    {words : ℝ → LayerWords} (layer : ∀ t ∈ Icc a b, LayerAt p k (c t) (words t))
    (monotone : ∀ t ∈ Icc a b, (words t).Below (words b)) :
    ∀ t ∈ Icc a b, LayerAt p k (c t) (words b) :=
  fun t ht => (layer t ht).mono (monotone t ht)

/-- The words of a layer are nonnegative. -/
theorem LayerAt.nonneg {p : Point} {k : Frequency} {c : DriftCoefficients} {w : LayerWords}
    (layer : LayerAt p k c w) :
    0 ≤ w.weight ∧ 0 ≤ w.carry ∧ 0 ≤ w.cross ∧ 0 ≤ w.speed ∧ 0 ≤ w.speedFar ∧ 0 ≤ w.shear ∧
      0 ≤ w.shearFar ∧ 0 ≤ w.mass ∧ 0 ≤ w.lift ∧ 0 ≤ w.surface := by
  have inside : ∀ᵐ s ∂unitMeasure, s ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have speedPos : ∀ᵐ s ∂unitMeasure, 0 ≤ (1 - s) * speed c s ^ 2 := by
    filter_upwards [inside] with s hs using mul_nonneg (sub_nonneg.2 hs.2) (sq_nonneg _)
  have shearPos : ∀ᵐ s ∂unitMeasure, 0 ≤ (1 - s) ^ 3 * shear c s ^ 2 := by
    filter_upwards [inside] with s hs using
      mul_nonneg (pow_nonneg (sub_nonneg.2 hs.2) 3) (sq_nonneg _)
  refine ⟨(sq_nonneg _).trans layer.weightBound, (sq_nonneg _).trans layer.carryBound,
    (abs_nonneg _).trans layer.crossBound, (integral_nonneg_of_ae speedPos).trans layer.speedBound,
    (integral_nonneg_of_ae (ae_restrict_of_ae speedPos)).trans layer.speedFarBound,
    (integral_nonneg_of_ae shearPos).trans layer.shearBound,
    (integral_nonneg_of_ae (ae_restrict_of_ae shearPos)).trans layer.shearFarBound,
    (integral_nonneg_of_ae (Eventually.of_forall fun s =>
      mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).trans layer.massBound,
    (Real.sqrt_nonneg _).trans layer.liftBound, (abs_nonneg _).trans layer.surfaceBound⟩

section Bound

variable (p : Point) (k : Frequency)

/-- The pointwise bound of the kinetic channel at the words `w` and the reader values: top
slope `a`, top value `z`, upper curvature `Nt`, curvature `N`, slope `S` and height `η`. -/
def layerBound (w : LayerWords) (a z Nt N S η : ℝ) : ℝ :=
  |windWave k| * Real.sqrt (waveNumber k ^ 2 * p.1.depth / p.1.density) *
    (Real.sqrt ((p.1.density / (waveNumber k ^ 2 * p.1.depth)) ^ 2 * w.weight * a ^ 2 +
        2 * (p.1.density / (waveNumber k ^ 2 * p.1.depth) * (p.1.density * p.1.depth)) *
          w.cross * (a * z) +
        (p.1.density * p.1.depth) ^ 2 * w.carry * z ^ 2) +
      p.1.density / (waveNumber k ^ 2 * p.1.depth) *
        (Real.sqrt (w.speed * Nt ^ 2 + w.speedFar * N ^ 2) +
          p.1.depth * Real.sqrt ((w.shear * Nt ^ 2 + w.shearFar * N ^ 2) / 2)) +
      p.1.density * p.1.depth * (w.mass * S) +
      p.1.density / waveNumber k ^ 2 * (w.lift * η))

private theorem norm_le_sqrt_of_sq {E : Type*} [NormedAddCommGroup E] {v : E} {y : ℝ}
    (square : ‖v‖ ^ 2 ≤ y) : ‖v‖ ≤ Real.sqrt y := by
  have := Real.abs_le_sqrt square
  rwa [abs_of_nonneg (norm_nonneg v)] at this

/-- The leading terms: `‖ω₁ W ⊗ (-J a) + ρ h V ⊗ (-J z)‖` below the Gram form of the words. -/
private theorem lead_le {c : DriftCoefficients} {w : LayerWords} (layer : LayerAt p k c w)
    (a z : PhaseVector) :
    ‖outer ((p.1.density / (waveNumber k ^ 2 * p.1.depth)) • layerWeight p c) (-phaseTurn a) +
        outer ((p.1.density * p.1.depth) • layerCarry p k c) (-phaseTurn z)‖ ≤
      Real.sqrt ((p.1.density / (waveNumber k ^ 2 * p.1.depth)) ^ 2 * w.weight * ‖a‖ ^ 2 +
        2 * (p.1.density / (waveNumber k ^ 2 * p.1.depth) * (p.1.density * p.1.depth)) *
          w.cross * (‖a‖ * ‖z‖) +
        (p.1.density * p.1.depth) ^ 2 * w.carry * ‖z‖ ^ 2) := by
  apply norm_le_sqrt_of_sq
  set ω := p.1.density / (waveNumber k ^ 2 * p.1.depth)
  set m := p.1.density * p.1.depth
  have hω : 0 < ω := by have := p.2.density; have := p.2.depth; have := waveNumber_pos k; positivity
  have hm : 0 < m := mul_pos p.2.density p.2.depth
  rw [norm_outer_add_sq, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    inner_neg_neg, phaseTurn_inner, norm_neg, norm_neg, phaseTurn_norm, phaseTurn_norm,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hω, abs_of_pos hm]
  have cross : inner ℝ (layerWeight p c) (layerCarry p k c) * inner ℝ a z ≤ w.cross * (‖a‖ * ‖z‖) := by
    calc _ ≤ |inner ℝ (layerWeight p c) (layerCarry p k c) * inner ℝ a z| := le_abs_self _
      _ = |inner ℝ (layerWeight p c) (layerCarry p k c)| * |inner ℝ a z| := abs_mul _ _
      _ ≤ w.cross * (‖a‖ * ‖z‖) :=
          mul_le_mul layer.crossBound (abs_real_inner_le_norm a z) (abs_nonneg _)
            ((abs_nonneg _).trans layer.crossBound)
  have weight := mul_le_mul_of_nonneg_left layer.weightBound (sq_nonneg (ω * ‖a‖))
  have carry := mul_le_mul_of_nonneg_left layer.carryBound (sq_nonneg (m * ‖z‖))
  have crossed := mul_le_mul_of_nonneg_left cross (by positivity : (0 : ℝ) ≤ 2 * (ω * m))
  nlinarith

/-- The slope remainder below its words. -/
private theorem slopeRemainder_le {c : DriftCoefficients} {w : LayerWords} (layer : LayerAt p k c w)
    (C : W p k) :
    ‖slopeRemainder p k c C‖ ≤
      Real.sqrt (w.speed * ‖upperCurvature p k w.level C‖ ^ 2 +
          w.speedFar * ‖curvature p k C‖ ^ 2) +
        p.1.depth * Real.sqrt ((w.shear * ‖upperCurvature p k w.level C‖ ^ 2 +
          w.shearFar * ‖curvature p k C‖ ^ 2) / 2) := by
  set d := curvature p k C
  have upperSq : ‖upperCurvature p k w.level C‖ ^ 2 =
      ‖upper w.level (d 0)‖ ^ 2 + ‖upper w.level (d 1)‖ ^ 2 := pairMap_norm_sq _ _
  have wholeSq : ‖d‖ ^ 2 = ‖d 0‖ ^ 2 + ‖d 1‖ ^ 2 := pair_norm_sq d
  have speedPart : ‖pairwise mulL (speed c) (pairMap Kstar d)‖ ≤
      Real.sqrt (w.speed * ‖upperCurvature p k w.level C‖ ^ 2 + w.speedFar * ‖d‖ ^ 2) := by
    apply norm_le_sqrt_of_sq
    rw [pairwise_norm_sq, pairMap_apply, pairMap_apply, upperSq, wholeSq]
    have zero := speed_remainder_sq_le (speed c) (d 0) w.level
    have one := speed_remainder_sq_le (speed c) (d 1) w.level
    have a0 := mul_le_mul_of_nonneg_left layer.speedBound (sq_nonneg ‖upper w.level (d 0)‖)
    have a1 := mul_le_mul_of_nonneg_left layer.speedBound (sq_nonneg ‖upper w.level (d 1)‖)
    have b0 := mul_le_mul_of_nonneg_left layer.speedFarBound (sq_nonneg ‖d 0‖)
    have b1 := mul_le_mul_of_nonneg_left layer.speedFarBound (sq_nonneg ‖d 1‖)
    nlinarith
  have shearPart : ‖pairwise shearMul (shear c) (pairMap Kstar d)‖ ≤
      Real.sqrt ((w.shear * ‖upperCurvature p k w.level C‖ ^ 2 + w.shearFar * ‖d‖ ^ 2) / 2) := by
    apply norm_le_sqrt_of_sq
    rw [pairwise_norm_sq, pairMap_apply, pairMap_apply, upperSq, wholeSq]
    have zero := shear_remainder_sq_le (shear c) (d 0) w.level
    have one := shear_remainder_sq_le (shear c) (d 1) w.level
    have a0 := mul_le_mul_of_nonneg_left layer.shearBound (sq_nonneg ‖upper w.level (d 0)‖)
    have a1 := mul_le_mul_of_nonneg_left layer.shearBound (sq_nonneg ‖upper w.level (d 1)‖)
    have b0 := mul_le_mul_of_nonneg_left layer.shearFarBound (sq_nonneg ‖d 0‖)
    have b1 := mul_le_mul_of_nonneg_left layer.shearFarBound (sq_nonneg ‖d 1‖)
    nlinarith
  unfold slopeRemainder
  refine (norm_add_le _ _).trans (add_le_add speedPart ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos p.2.depth]
  exact mul_le_mul_of_nonneg_left shearPart p.2.depth.le

/-- The value remainder below its word. -/
private theorem valueRemainder_le {c : DriftCoefficients} {w : LayerWords} (layer : LayerAt p k c w)
    (C : W p k) : ‖valueRemainder p k c C‖ ≤ w.mass * ‖formSlopes p k C‖ := by
  set f := formSlopes p k C
  have mass : 0 ≤ w.mass := (integral_nonneg_of_ae (by
    filter_upwards with s using mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).trans
    layer.massBound
  have bound (i : Fin 2) : ‖Kstar (mulL (speed c) (Kstar (f i)))‖ ≤ w.mass * ‖f i‖ :=
    (value_remainder_le (speed c) (f i)).trans
      (mul_le_mul_of_nonneg_right layer.massBound (norm_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg mass (norm_nonneg _))).1
  unfold valueRemainder
  rw [pairMap_norm_sq, pairwise_apply, pairwise_apply, pairMap_apply, pairMap_apply, mul_pow,
    pair_norm_sq f]
  have zero := pow_le_pow_left₀ (norm_nonneg _) (bound 0) 2
  have one := pow_le_pow_left₀ (norm_nonneg _) (bound 1) 2
  rw [mul_pow] at zero one
  linarith

/-- The lift term has the norm of its kernel times the height. -/
private theorem lift_norm (l : (L2 × L2) × (L2 × L2)) (η : PhaseVector) :
    ‖outer (liftReal p k l) (-phaseTurn η) + outer (liftImag p k l) η‖ = liftNorm p k l * ‖η‖ := by
  have turn : inner ℝ (-phaseTurn η) η = 0 := by
    rw [inner_neg_left, real_inner_comm, FreeSurfaceModePortStability.phaseTurn_orthogonal, neg_zero]
  have square : ‖outer (liftReal p k l) (-phaseTurn η) + outer (liftImag p k l) η‖ ^ 2 =
      (liftNorm p k l * ‖η‖) ^ 2 := by
    rw [norm_outer_add_sq, turn, norm_neg, phaseTurn_norm, mul_pow, liftNorm,
      Real.sq_sqrt (by positivity)]
    ring
  have := Real.sqrt_nonneg (‖liftReal p k l‖ ^ 2 + ‖liftImag p k l‖ ^ 2)
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg this (norm_nonneg _))).1 square

/-- The slope density below the bracket of `layerBound`. -/
theorem slopeDensity_norm_le {c : DriftCoefficients} {w : LayerWords} (layer : LayerAt p k c w)
    (C : W p k) :
    ‖slopeDensity p k c C‖ ≤
      Real.sqrt ((p.1.density / (waveNumber k ^ 2 * p.1.depth)) ^ 2 * w.weight *
            ‖topSlope p k C‖ ^ 2 +
          2 * (p.1.density / (waveNumber k ^ 2 * p.1.depth) * (p.1.density * p.1.depth)) *
            w.cross * (‖topSlope p k C‖ * ‖topValue p k C‖) +
          (p.1.density * p.1.depth) ^ 2 * w.carry * ‖topValue p k C‖ ^ 2) +
        p.1.density / (waveNumber k ^ 2 * p.1.depth) *
          (Real.sqrt (w.speed * ‖upperCurvature p k w.level C‖ ^ 2 +
              w.speedFar * ‖curvature p k C‖ ^ 2) +
            p.1.depth * Real.sqrt ((w.shear * ‖upperCurvature p k w.level C‖ ^ 2 +
              w.shearFar * ‖curvature p k C‖ ^ 2) / 2)) +
        p.1.density * p.1.depth * (w.mass * ‖formSlopes p k C‖) +
        p.1.density / waveNumber k ^ 2 * (w.lift * ‖formPhysicalHeight p k C‖) := by
  have hω : 0 < p.1.density / (waveNumber k ^ 2 * p.1.depth) := by
    have := p.2.density; have := p.2.depth; have := waveNumber_pos k; positivity
  have hm : 0 < p.1.density * p.1.depth := mul_pos p.2.density p.2.depth
  have hl : 0 < p.1.density / waveNumber k ^ 2 := by
    have := p.2.density; have := waveNumber_pos k; positivity
  have lead := lead_le p k layer (topSlope p k C) (topValue p k C)
  have rest : ‖pairTurn ((p.1.density / (waveNumber k ^ 2 * p.1.depth)) • slopeRemainder p k c C +
      (p.1.density * p.1.depth) • valueRemainder p k c C)‖ ≤
      p.1.density / (waveNumber k ^ 2 * p.1.depth) *
          (Real.sqrt (w.speed * ‖upperCurvature p k w.level C‖ ^ 2 +
              w.speedFar * ‖curvature p k C‖ ^ 2) +
            p.1.depth * Real.sqrt ((w.shear * ‖upperCurvature p k w.level C‖ ^ 2 +
              w.shearFar * ‖curvature p k C‖ ^ 2) / 2)) +
        p.1.density * p.1.depth * (w.mass * ‖formSlopes p k C‖) := by
    rw [pairTurn_norm]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hω]
      exact mul_le_mul_of_nonneg_left (slopeRemainder_le p k layer C) hω.le
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm]
      exact mul_le_mul_of_nonneg_left (valueRemainder_le p k layer C) hm.le
  have lift : ‖(p.1.density / waveNumber k ^ 2) •
      (outer (liftReal p k (lift c)) (-phaseTurn (formPhysicalHeight p k C)) +
        outer (liftImag p k (lift c)) (formPhysicalHeight p k C))‖ ≤
      p.1.density / waveNumber k ^ 2 * (w.lift * ‖formPhysicalHeight p k C‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl, lift_norm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right layer.liftBound (norm_nonneg _)) hl.le
  unfold slopeDensity
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add lead rest)) lift)
    |>.trans (le_of_eq (by ring))

/-- **The kinetic channel of the drift on a reference** (`driftChannel_norm_le`). For any form
`C` and coefficients below the layer words, the channel is bounded by exact readers of `C`
times the words: the leading Gram form in the top slope and top value, the slope remainder in
the upper and whole curvature, the value remainder in the slope norm and the lift in the
height. -/
theorem driftChannel_norm_le {c : DriftCoefficients} {w : LayerWords} (layer : LayerAt p k c w)
    (C : W p k) :
    ‖driftChannel p k c C‖ ≤ layerBound p k w ‖topSlope p k C‖ ‖topValue p k C‖
      ‖upperCurvature p k w.level C‖ ‖curvature p k C‖ ‖formSlopes p k C‖
      ‖formPhysicalHeight p k C‖ := by
  have density := slopeDensity_norm_le p k layer C
  set B := Real.sqrt ((p.1.density / (waveNumber k ^ 2 * p.1.depth)) ^ 2 * w.weight *
            ‖topSlope p k C‖ ^ 2 +
          2 * (p.1.density / (waveNumber k ^ 2 * p.1.depth) * (p.1.density * p.1.depth)) *
            w.cross * (‖topSlope p k C‖ * ‖topValue p k C‖) +
          (p.1.density * p.1.depth) ^ 2 * w.carry * ‖topValue p k C‖ ^ 2) +
        p.1.density / (waveNumber k ^ 2 * p.1.depth) *
          (Real.sqrt (w.speed * ‖upperCurvature p k w.level C‖ ^ 2 +
              w.speedFar * ‖curvature p k C‖ ^ 2) +
            p.1.depth * Real.sqrt ((w.shear * ‖upperCurvature p k w.level C‖ ^ 2 +
              w.shearFar * ‖curvature p k C‖ ^ 2) / 2)) +
        p.1.density * p.1.depth * (w.mass * ‖formSlopes p k C‖) +
        p.1.density / waveNumber k ^ 2 * (w.lift * ‖formPhysicalHeight p k C‖) with hB
  set r := Real.sqrt (waveNumber k ^ 2 * p.1.depth / p.1.density)
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have B0 : 0 ≤ B := (norm_nonneg _).trans density
  have slope (x : H p k) : ‖slopes p k x‖ ≤ r * ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg r0 (norm_nonneg _))).1
    rw [mul_pow, Real.sq_sqrt (by have := p.2.density; have := p.2.depth; positivity)]
    exact slopes_norm_sq_le p k x
  have value : layerBound p k w ‖topSlope p k C‖ ‖topValue p k C‖
      ‖upperCurvature p k w.level C‖ ‖curvature p k C‖ ‖formSlopes p k C‖
      ‖formPhysicalHeight p k C‖ = |windWave k| * r * B := rfl
  rw [driftChannel_norm, value]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [driftVolume_slope_form, Real.norm_eq_abs, abs_mul]
  calc |windWave k| * |inner ℝ (slopeDensity p k c C) (slopes p k x)|
      ≤ |windWave k| * (‖slopeDensity p k c C‖ * ‖slopes p k x‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    _ ≤ |windWave k| * (B * (r * ‖x‖)) := by
        gcongr
        exact slope x
    _ = |windWave k| * r * B * ‖x‖ := by ring

/-- **The tangential traction on a reference** in the dissipation dual:
`‖T‖ ≤ |α| √(μ q / 2) |U_s| ‖η‖`, from `2 μ q ‖u_top‖ ^ 2 ≤ ‖v‖ ^ 2`. -/
theorem tangential_norm_le (s : ℝ) (η : PhaseVector) :
    ‖tangential p k s η‖ ≤
      |windWave k| * Real.sqrt (p.1.viscosity * waveNumber k / 2) * |s| * ‖η‖ := by
  have μ := p.2.viscosity
  have q := waveNumber_pos k
  set r := Real.sqrt (p.1.viscosity * waveNumber k / 2)
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have r2 : r ^ 2 = p.1.viscosity * waveNumber k / 2 := Real.sq_sqrt (by positivity)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have trace := velocity_trace_bound p k v
  have spent : p.1.viscosity * waveNumber k * ‖longitudinalVelocityTrace p k v‖ ≤ r * ‖v‖ := by
    apply (sq_le_sq₀ (by positivity) (mul_nonneg r0 (norm_nonneg _))).1
    rw [show (r * ‖v‖) ^ 2 = r ^ 2 * ‖v‖ ^ 2 by ring, r2]
    have longitudinal : 2 * p.1.viscosity * waveNumber k *
        ‖longitudinalVelocityTrace p k v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) μ.le) q.le)
        (sq_nonneg ‖normalVelocityTrace p k v‖),
        mul_nonneg (mul_nonneg μ.le q.le) (sq_nonneg ‖transverseVelocityTrace p k v‖)]
    have scaled := mul_le_mul_of_nonneg_left longitudinal
      (by positivity : (0 : ℝ) ≤ p.1.viscosity * waveNumber k / 2)
    calc (p.1.viscosity * waveNumber k * ‖longitudinalVelocityTrace p k v‖) ^ 2
        = p.1.viscosity * waveNumber k / 2 *
            (2 * p.1.viscosity * waveNumber k * ‖longitudinalVelocityTrace p k v‖ ^ 2) := by ring
      _ ≤ _ := scaled
  rw [tangential_apply, Real.norm_eq_abs]
  calc |windWave k * p.1.viscosity * waveNumber k * (s * inner ℝ η (longitudinalVelocityTrace p k v))|
      = |windWave k| * |s| * |inner ℝ η (longitudinalVelocityTrace p k v)| *
          (p.1.viscosity * waveNumber k) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos μ, abs_of_pos q]
        ring
    _ ≤ |windWave k| * |s| * (‖η‖ * ‖longitudinalVelocityTrace p k v‖) *
          (p.1.viscosity * waveNumber k) := by
        gcongr
        exact abs_real_inner_le_norm _ _
    _ = |windWave k| * |s| * ‖η‖ *
          (p.1.viscosity * waveNumber k * ‖longitudinalVelocityTrace p k v‖) := by ring
    _ ≤ |windWave k| * |s| * ‖η‖ * (r * ‖v‖) := by gcongr
    _ = |windWave k| * r * |s| * ‖η‖ * ‖v‖ := by ring

end Bound

end

end Navier.Semantics.DriftAllowanceBound

/-! Axiom pins. -/

/-- info: 'Navier.Semantics.DriftAllowanceBound.tail_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.tail_eq_integral

/-- info: 'Navier.Semantics.DriftAllowanceBound.Kstar_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.Kstar_coe

/-- info: 'Navier.Semantics.DriftAllowanceBound.cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.cutoff

/-- info: 'Navier.Semantics.DriftAllowanceBound.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.upper

/-- info: 'Navier.Semantics.DriftAllowanceBound.upper_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.upper_coe

/-- info: 'Navier.Semantics.DriftAllowanceBound.tail_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.tail_upper

/-- info: 'Navier.Semantics.DriftAllowanceBound.tail_sq_le_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.tail_sq_le_upper

/-- info: 'Navier.Semantics.DriftAllowanceBound.tail_Kstar_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.tail_Kstar_sq_le

/-- info: 'Navier.Semantics.DriftAllowanceBound.norm_sq_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.norm_sq_eq_integral

/-- info: 'Navier.Semantics.DriftAllowanceBound.speed_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.speed_integrable

/-- info: 'Navier.Semantics.DriftAllowanceBound.shear_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.shear_integrable

/-- info: 'Navier.Semantics.DriftAllowanceBound.mass_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.mass_integrable

/-- info: 'Navier.Semantics.DriftAllowanceBound.speed_remainder_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.speed_remainder_sq_le

/-- info: 'Navier.Semantics.DriftAllowanceBound.shear_remainder_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.shear_remainder_sq_le

/-- info: 'Navier.Semantics.DriftAllowanceBound.Kstar_norm_le_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.Kstar_norm_le_mass

/-- info: 'Navier.Semantics.DriftAllowanceBound.value_remainder_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.value_remainder_le

/-- info: 'Navier.Semantics.DriftAllowanceBound.inner_pairTurn_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.inner_pairTurn_right

/-- info: 'Navier.Semantics.DriftAllowanceBound.inner_pairMap_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.inner_pairMap_K

/-- info: 'Navier.Semantics.DriftAllowanceBound.pairTurn_pairMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.pairTurn_pairMap

/-- info: 'Navier.Semantics.DriftAllowanceBound.pairTurn_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.pairTurn_outer

/-- info: 'Navier.Semantics.DriftAllowanceBound.pairTurn_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.pairTurn_norm

/-- info: 'Navier.Semantics.DriftAllowanceBound.inner_outer_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.inner_outer_outer

/-- info: 'Navier.Semantics.DriftAllowanceBound.norm_outer_add_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.norm_outer_add_sq

/-- info: 'Navier.Semantics.DriftAllowanceBound.curvature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.curvature

/-- info: 'Navier.Semantics.DriftAllowanceBound.curvature_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.curvature_apply

/-- info: 'Navier.Semantics.DriftAllowanceBound.pairTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.pairTrace

/-- info: 'Navier.Semantics.DriftAllowanceBound.pairTrace_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.pairTrace_apply

/-- info: 'Navier.Semantics.DriftAllowanceBound.formSlopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.formSlopes

/-- info: 'Navier.Semantics.DriftAllowanceBound.topSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.topSlope

/-- info: 'Navier.Semantics.DriftAllowanceBound.topValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.topValue

/-- info: 'Navier.Semantics.DriftAllowanceBound.upperCurvature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.upperCurvature

/-- info: 'Navier.Semantics.DriftAllowanceBound.slopes_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.slopes_form

/-- info: 'Navier.Semantics.DriftAllowanceBound.normalTrace_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.normalTrace_form

/-- info: 'Navier.Semantics.DriftAllowanceBound.physicalHeight_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.physicalHeight_form

/-- info: 'Navier.Semantics.DriftAllowanceBound.K_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.K_split

/-- info: 'Navier.Semantics.DriftAllowanceBound.kinetic_slope_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.kinetic_slope_form

/-- info: 'Navier.Semantics.DriftAllowanceBound.reference_slope_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.reference_slope_split

/-- info: 'Navier.Semantics.DriftAllowanceBound.layerWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.layerWeight

/-- info: 'Navier.Semantics.DriftAllowanceBound.layerCarry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.layerCarry

/-- info: 'Navier.Semantics.DriftAllowanceBound.slopeRemainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.slopeRemainder

/-- info: 'Navier.Semantics.DriftAllowanceBound.valueRemainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.valueRemainder

/-- info: 'Navier.Semantics.DriftAllowanceBound.slopeDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.slopeDensity

/-- info: 'Navier.Semantics.DriftAllowanceBound.driftVolume_slope_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.driftVolume_slope_form

/-- info: 'Navier.Semantics.DriftAllowanceBound.LayerWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.LayerWords

/-- info: 'Navier.Semantics.DriftAllowanceBound.LayerAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.LayerAt

/-- info: 'Navier.Semantics.DriftAllowanceBound.LayerWords.Below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.LayerWords.Below

/-- info: 'Navier.Semantics.DriftAllowanceBound.LayerAt.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.LayerAt.mono

/-- info: 'Navier.Semantics.DriftAllowanceBound.layer_of_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.layer_of_monotone

/-- info: 'Navier.Semantics.DriftAllowanceBound.LayerAt.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.LayerAt.nonneg

/-- info: 'Navier.Semantics.DriftAllowanceBound.layerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.layerBound

/-- info: 'Navier.Semantics.DriftAllowanceBound.slopeDensity_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.slopeDensity_norm_le

/-- info: 'Navier.Semantics.DriftAllowanceBound.driftChannel_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.driftChannel_norm_le

/-- info: 'Navier.Semantics.DriftAllowanceBound.tangential_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAllowanceBound.tangential_norm_le
