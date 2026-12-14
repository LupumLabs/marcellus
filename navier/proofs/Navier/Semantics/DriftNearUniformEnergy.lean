import Navier.Semantics.DriftNearUniformLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A relative energy estimate for coefficient approximation with the
same prescribed physical surface flux. -/

namespace Navier.Semantics.DriftNearUniformEnergy

open Set Filter MeasureTheory
open DriftNearUniformLimit (depthMeasure ramp_limit_all_prefixes)
open DriftNearUniformPDE (SmoothConservative SmoothFluxEvolution)
open DriftShearBound (profileMoment)
open scoped Topology ENNReal

set_option autoImplicit false

noncomputable section

/-- The time-depth measure on a physical prefix, with no clock change. -/
abbrev prefixMeasure (h t : ℝ) : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).prod volume).restrict (Icc 0 t ×ˢ Icc 0 h)

private theorem prefixMeasure_mono {h t T : ℝ} (within : t ≤ T) :
    prefixMeasure h t ≤ prefixMeasure h T :=
  Measure.restrict_mono_set _ (prod_mono (Icc_subset_Icc_right within) Subset.rfl)

/-- The square norm of the difference of the actual velocity profiles. -/
def errorEnergy (h : ℝ) (V U : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y, (V t y - U t y) ^ 2 ∂depthMeasure h

/-- The difference of the actual depth derivatives. -/
def errorGradient (Vy Uy : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Vy p.1 p.2 - Uy p.1 p.2

/-- The coefficient error multiplies the target profile's depth derivative. -/
def mismatch (K₁ K Uy : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (K₁ p.1 p.2 - K p.1 p.2) * Uy p.1 p.2

/-- The relative weak energy balance of the two profiles and their depth
derivatives. The absorbing bed contributes zero, and `surfaceError` is the
surface trace of the velocity difference in the flux work. -/
structure RelativeEnergyOn (h T : ℝ) (V U Vy Uy K₁ K : ℝ → ℝ → ℝ)
    (q₁ q surfaceError : ℝ → ℝ) : Prop where
  profile_memLp : ∀ t ∈ Icc 0 T, MemLp (V t - U t) 2 (depthMeasure h)
  balance : ∀ t ∈ Icc 0 T,
    errorEnergy h V U t / 2 +
        (∫ p, K₁ p.1 p.2 * errorGradient Vy Uy p ^ 2 ∂prefixMeasure h t) +
        (∫ p, mismatch K₁ K Uy p * errorGradient Vy Uy p ∂prefixMeasure h t) =
      errorEnergy h V U 0 / 2 + ∫ s in (0 : ℝ)..t, (q₁ s - q s) * surfaceError s

/-- The prefix integral has the usual iterated time and depth form. -/
theorem prefix_integral_eq_iterated {h t : ℝ} (depth : 0 ≤ h) (time : 0 ≤ t)
    {f : ℝ × ℝ → ℝ} (integrable : Integrable f (prefixMeasure h t)) :
    (∫ p, f p ∂prefixMeasure h t) = ∫ s in (0 : ℝ)..t, ∫ y in (0 : ℝ)..h, f (s, y) := by
  simp only [prefixMeasure, ← Measure.prod_restrict] at integrable ⊢
  simpa only [intervalIntegral.integral_of_le depth, intervalIntegral.integral_of_le time,
    ← integral_Icc_eq_integral_Ioc] using integral_prod f integrable

/-- The energy uses the same spatial L² norm that appears in the profile
limit theorem. -/
theorem errorEnergy_eq_norm_sq {h t : ℝ} {V U : ℝ → ℝ → ℝ}
    (member : MemLp (V t - U t) 2 (depthMeasure h)) :
    errorEnergy h V U t = (eLpNorm (V t - U t) 2 (depthMeasure h)).toReal ^ 2 := by
  rw [← Lp.norm_toLp (V t - U t) member, ← real_inner_self_eq_norm_sq, L2.inner_def, errorEnergy]
  apply integral_congr_ae
  filter_upwards [member.coeFn_toLp] with y same
  rw [same]
  simp only [RCLike.inner_apply, conj_trivial, Pi.sub_apply, pow_two]

private theorem energy_density_le {κ coefficient x m : ℝ} (positive : 0 < κ)
    (lower : κ ≤ coefficient) :
    κ / 2 * x ^ 2 ≤ coefficient * x ^ 2 + m * x + (κ⁻¹ / 2) * m ^ 2 := by
  have diffusion := mul_le_mul_of_nonneg_right lower (sq_nonneg x)
  have square : 0 ≤ κ / 2 * x ^ 2 + m * x + (κ⁻¹ / 2) * m ^ 2 := by
    calc
      0 ≤ (κ * x + m) ^ 2 / (2 * κ) := by positivity
      _ = _ := by field_simp; ring
  linarith only [diffusion, square]

/-- With the same initial state and surface flux, Young's inequality
retains half the original elliptic dissipation. The doubled balance keeps
the endpoint norm and the term weighted by the lower ellipticity bound. -/
theorem estimate_all_prefixes {h T κ : ℝ} {V U Vy Uy K₁ K : ℝ → ℝ → ℝ}
    {q₁ q surfaceError : ℝ → ℝ}
    (positive : 0 < κ) (initial : V 0 =ᵐ[depthMeasure h] U 0)
    (forcing : EqOn q₁ q (Icc 0 T))
    (relative : RelativeEnergyOn h T V U Vy Uy K₁ K q₁ q surfaceError)
    (bounded : MemLp (Function.uncurry K₁) ∞ (prefixMeasure h T))
    (elliptic : ∀ᵐ p ∂prefixMeasure h T, κ ≤ K₁ p.1 p.2)
    (gradient : MemLp (errorGradient Vy Uy) 2 (prefixMeasure h T))
    (coefficientError : MemLp (mismatch K₁ K Uy) 2 (prefixMeasure h T)) :
    ∀ t ∈ Icc 0 T, errorEnergy h V U t +
      κ * (∫ p, errorGradient Vy Uy p ^ 2 ∂prefixMeasure h t) ≤
      κ⁻¹ * (∫ p, mismatch K₁ K Uy p ^ 2 ∂prefixMeasure h t) := by
  intro t ht
  let μ := prefixMeasure h t
  let G := errorGradient Vy Uy
  let M := mismatch K₁ K Uy
  have range := prefixMeasure_mono (h := h) ht.2
  have gLp : MemLp G 2 μ := gradient.mono_measure range
  have mLp : MemLp M 2 μ := coefficientError.mono_measure range
  have dInt : Integrable (fun p : ℝ × ℝ => K₁ p.1 p.2 * G p ^ 2) μ :=
    gLp.integrable_sq.mul_of_top_right (bounded.mono_measure range)
  have wInt : Integrable (fun p => M p * G p) μ := mLp.integrable_mul gLp
  have reserve := mLp.integrable_sq.const_mul (κ⁻¹ / 2)
  have start : errorEnergy h V U 0 = 0 := by
    unfold errorEnergy
    rw [integral_congr_ae (g := fun _ => 0) (initial.mono fun y same => by simp [same]), integral_zero]
  have surface : (∫ s in (0 : ℝ)..t, (q₁ s - q s) * surfaceError s) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    change (q₁ s - q s) * surfaceError s = 0
    rw [forcing ⟨hs.1, hs.2.trans ht.2⟩, sub_self, zero_mul]
  have balance := relative.balance t ht
  rw [start, surface, zero_div, add_zero] at balance
  have integrated := integral_mono_ae
    (gLp.integrable_sq.const_mul (κ / 2)) ((dInt.add wInt).add reserve) (by
      filter_upwards [ae_mono range elliptic] with p hp
      exact energy_density_le positive hp)
  rw [integral_add' (dInt.add wInt) reserve, integral_add' dInt wInt] at integrated
  simp only [integral_const_mul] at integrated
  change errorEnergy h V U t +
    κ * (∫ p, G p ^ 2 ∂μ) ≤ κ⁻¹ * (∫ p, M p ^ 2 ∂μ)
  change errorEnergy h V U t / 2 + (∫ p, K₁ p.1 p.2 * G p ^ 2 ∂μ) +
    (∫ p, M p * G p ∂μ) = 0 at balance
  linarith only [balance, integrated]

/-- Uniformly bounded coefficients that converge almost everywhere give
a vanishing squared mismatch against the fixed target depth derivative. -/
theorem mismatch_sq_tendsto {μ : Measure (ℝ × ℝ)} {B : ℝ} {Kₙ : ℕ → ℝ → ℝ → ℝ}
    {K Uy : ℝ → ℝ → ℝ}
    (approxMeasurable : ∀ n, AEStronglyMeasurable (Function.uncurry (Kₙ n)) μ)
    (targetMeasurable : AEStronglyMeasurable (Function.uncurry K) μ)
    (bounds : ∀ n, ∀ᵐ p ∂μ, ‖Kₙ n p.1 p.2‖ ≤ B)
    (coefficients : ∀ᵐ p ∂μ, Tendsto (fun n => Kₙ n p.1 p.2) atTop (𝓝 (K p.1 p.2)))
    (derivative : MemLp (Function.uncurry Uy) 2 μ) :
    (∀ n, MemLp (mismatch (Kₙ n) K Uy) 2 μ) ∧
      Tendsto (fun n => ∫ p, mismatch (Kₙ n) K Uy p ^ 2 ∂μ) atTop (𝓝 0) := by
  have targetBound : ∀ᵐ p ∂μ, ‖K p.1 p.2‖ ≤ B := by
    filter_upwards [coefficients, ae_all_iff.mpr bounds] with p converges all
    exact le_of_tendsto' converges.norm all
  have diffBound (n : ℕ) : ∀ᵐ p ∂μ, ‖Kₙ n p.1 p.2 - K p.1 p.2‖ ≤ 2 * B := by
    filter_upwards [bounds n, targetBound] with p hi hj
    exact (norm_sub_le _ _).trans (by linarith)
  have member (n : ℕ) : MemLp (mismatch (Kₙ n) K Uy) 2 μ :=
    derivative.mul' (memLp_top_of_bound ((approxMeasurable n).sub targetMeasurable) (2 * B) (diffBound n))
  refine ⟨member, ?_⟩
  have limit := tendsto_integral_of_dominated_convergence
    (F := fun n p => mismatch (Kₙ n) K Uy p ^ 2) (f := fun _ => 0)
    (fun p : ℝ × ℝ => (2 * B) ^ 2 * Uy p.1 p.2 ^ 2)
    (fun n => (member n).integrable_sq.aestronglyMeasurable) (derivative.integrable_sq.const_mul _) ?_ ?_
  · simpa only [integral_zero] using limit
  · intro n
    filter_upwards [diffBound n] with p hp
    have square := pow_le_pow_left₀ (norm_nonneg _) hp 2
    rw [Real.norm_eq_abs, sq_abs] at square
    rw [Real.norm_of_nonneg (sq_nonneg _), mismatch, mul_pow]
    exact mul_le_mul_of_nonneg_right square (sq_nonneg _)
  · filter_upwards [coefficients] with p hp
    simpa only [mismatch, sub_self, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (((hp.sub (tendsto_const_nhds (x := K p.1 p.2))).mul (tendsto_const_nhds (x := Uy p.1 p.2))).pow 2)

/-- The full-window mismatch bound controls every physical prefix and
supplies timewise strong L² convergence for the profile limit theorem. -/
theorem strong_at_all_prefixes {h T κ B : ℝ} {V Vy Kₙ : ℕ → ℝ → ℝ → ℝ} {U Uy K : ℝ → ℝ → ℝ}
    {q : ℝ → ℝ} {surfaceError : ℕ → ℝ → ℝ}
    (positive : 0 < κ)
    (initial : ∀ n, V n 0 =ᵐ[depthMeasure h] U 0)
    (relative : ∀ n, RelativeEnergyOn h T (V n) U (Vy n) Uy (Kₙ n) K q q (surfaceError n))
    (elliptic : ∀ n, ∀ᵐ p ∂prefixMeasure h T, κ ≤ Kₙ n p.1 p.2)
    (gradient : ∀ n, MemLp (errorGradient (Vy n) Uy) 2 (prefixMeasure h T))
    (approxMeasurable : ∀ n, AEStronglyMeasurable (Function.uncurry (Kₙ n)) (prefixMeasure h T))
    (targetMeasurable : AEStronglyMeasurable (Function.uncurry K) (prefixMeasure h T))
    (bounds : ∀ n, ∀ᵐ p ∂prefixMeasure h T, ‖Kₙ n p.1 p.2‖ ≤ B)
    (coefficients : ∀ᵐ p ∂prefixMeasure h T, Tendsto (fun n => Kₙ n p.1 p.2) atTop (𝓝 (K p.1 p.2)))
    (derivative : MemLp (Function.uncurry Uy) 2 (prefixMeasure h T)) :
    ∀ t ∈ Icc 0 T, Tendsto (fun n => eLpNorm (V n t - U t) 2 (depthMeasure h)) atTop (𝓝 0) := by
  obtain ⟨member, convergence⟩ := mismatch_sq_tendsto approxMeasurable targetMeasurable
    bounds coefficients derivative
  have budgets : Tendsto (fun n => κ⁻¹ * ∫ p, mismatch (Kₙ n) K Uy p ^ 2 ∂prefixMeasure h T)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := κ⁻¹)).mul convergence
  intro t ht
  have errorBound (n : ℕ) :
      errorEnergy h (V n) U t ≤ κ⁻¹ * (∫ p, mismatch (Kₙ n) K Uy p ^ 2 ∂prefixMeasure h T) := by
    have localBound := estimate_all_prefixes positive (initial n) (fun _ _ => rfl) (relative n)
      (memLp_top_of_bound (approxMeasurable n) B (bounds n)) (elliptic n) (gradient n) (member n) t ht
    have dissipation : 0 ≤ κ * ∫ p, errorGradient (Vy n) Uy p ^ 2 ∂prefixMeasure h t :=
      mul_nonneg positive.le (integral_nonneg fun p => sq_nonneg _)
    exact ((le_add_of_nonneg_right dissipation).trans localBound).trans
      (mul_le_mul_of_nonneg_left (integral_mono_measure (prefixMeasure_mono ht.2)
        (Eventually.of_forall fun p => sq_nonneg _) (member n).integrable_sq) (inv_nonneg.mpr positive.le))
  let normError (n : ℕ) : ℝ := (eLpNorm (V n t - U t) 2 (depthMeasure h)).toReal
  have squares : Tendsto (fun n => normError n ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds budgets
      (fun n => sq_nonneg _) (fun n => ?_)
    rw [← errorEnergy_eq_norm_sq ((relative n).profile_memLp t ht)]
    exact errorBound n
  have realLimit : Tendsto normError atTop (𝓝 0) := by
    simpa only [Function.comp_def, normError, Real.sqrt_sq ENNReal.toReal_nonneg, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp squares
  exact (ENNReal.tendsto_toReal_zero_iff (fun n => ((relative n).profile_memLp t ht).eLpNorm_ne_top)).mp realLimit


private theorem ae_interior (h T : ℝ) :
    ∀ᵐ p ∂prefixMeasure h T, p.1 ∈ Ioc 0 T ∧ p.2 ∈ Ioo 0 h := by
  have original : prefixMeasure h T = (volume.restrict (Ioc (0 : ℝ) T)).prod
      (volume.restrict (Ioo (0 : ℝ) h)) := by
    rw [prefixMeasure, ← Measure.prod_restrict, Measure.restrict_congr_set Ioc_ae_eq_Icc,
      Measure.restrict_congr_set Ioo_ae_eq_Icc]
  rw [original, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)

/-- Smooth solutions with the original ramp, together with the target's
relative energy and coefficient approximation, supply the same physical
survival and moment caps at every observation time. -/
theorem ramp_limit_of_coefficient_approximation {h T k₀ ε qEnd B : ℝ}
    {V Vt Vy Kₙ Kt Vty : ℕ → ℝ → ℝ → ℝ} {U Uy K : ℝ → ℝ → ℝ}
    {surfaceError : ℕ → ℝ → ℝ}
    (depth : 0 < h) (horizon : 0 < T) (diffusivity : 0 < k₀)
    (epsUpper : ε < 1) (terminalFlux : 0 ≤ qEnd)
    (solutions : ∀ n, SmoothConservative h T (V n) (Vt n) (Vy n) (Kₙ n) (fun t => qEnd * t / T))
    (derivatives : ∀ n, SmoothFluxEvolution h T (Vt n) (Vy n) (Kₙ n) (Kt n) (Vty n))
    (elliptic : ∀ n t, t ∈ Ioc 0 T → ∀ y ∈ Ioo 0 h, (1 - ε) * k₀ ≤ Kₙ n t y)
    (growth : ∀ n, ∃ rate : ℝ, ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, Kt n t y / Kₙ n t y ≤ rate)
    (initial : ∀ᵐ y ∂depthMeasure h, U 0 y = 0)
    (targetProfile : ∀ t ∈ Icc 0 T, MemLp (U t) 2 (depthMeasure h))
    (relative : ∀ n, RelativeEnergyOn h T (V n) U (Vy n) Uy (Kₙ n) K
      (fun t => qEnd * t / T) (fun t => qEnd * t / T) (surfaceError n))
    (gradient : ∀ n, MemLp (errorGradient (Vy n) Uy) 2 (prefixMeasure h T))
    (approxMeasurable : ∀ n, AEStronglyMeasurable (Function.uncurry (Kₙ n)) (prefixMeasure h T))
    (targetMeasurable : AEStronglyMeasurable (Function.uncurry K) (prefixMeasure h T))
    (bounds : ∀ n, ∀ᵐ p ∂prefixMeasure h T, ‖Kₙ n p.1 p.2‖ ≤ B)
    (coefficients : ∀ᵐ p ∂prefixMeasure h T, Tendsto (fun n => Kₙ n p.1 p.2) atTop (𝓝 (K p.1 p.2)))
    (derivative : MemLp (Function.uncurry Uy) 2 (prefixMeasure h T)) :
    let cap := qEnd * h ^ 2 / (2 * (1 - ε) * k₀)
    ∀ t ∈ Icc 0 T, (∀ᵐ y ∂depthMeasure h, 0 ≤ U t y) ∧
      (∫ y in (0 : ℝ)..h, U t y) ≤ cap ∧
      profileMoment h (U t) ≤ (∫ y in (0 : ℝ)..h, U t y) ^ 2 / 2 ∧
      profileMoment h (U t) ≤ cap ^ 2 / 2 := by
  have initialSame (n : ℕ) : V n 0 =ᵐ[depthMeasure h] U 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := h)), initial]
      with y hy rest
    exact ((solutions n).initial y hy).trans rest.symm
  have lower (n : ℕ) : ∀ᵐ p ∂prefixMeasure h T, (1 - ε) * k₀ ≤ Kₙ n p.1 p.2 :=
    (ae_interior h T).mono fun p hp => elliptic n p.1 hp.1 p.2 hp.2
  have strong := strong_at_all_prefixes (mul_pos (sub_pos.mpr epsUpper) diffusivity) initialSame
    relative lower gradient approxMeasurable targetMeasurable bounds coefficients derivative
  exact ramp_limit_all_prefixes depth horizon diffusivity epsUpper terminalFlux solutions derivatives
    elliptic growth targetProfile strong

end
end Navier.Semantics.DriftNearUniformEnergy

/-- info: 'Navier.Semantics.DriftNearUniformEnergy.prefix_integral_eq_iterated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformEnergy.prefix_integral_eq_iterated

/-- info: 'Navier.Semantics.DriftNearUniformEnergy.errorEnergy_eq_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformEnergy.errorEnergy_eq_norm_sq

/-- info: 'Navier.Semantics.DriftNearUniformEnergy.estimate_all_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformEnergy.estimate_all_prefixes

/-- info: 'Navier.Semantics.DriftNearUniformEnergy.mismatch_sq_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformEnergy.mismatch_sq_tendsto

/-- info: 'Navier.Semantics.DriftNearUniformEnergy.strong_at_all_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformEnergy.strong_at_all_prefixes

/-- info: 'Navier.Semantics.DriftNearUniformEnergy.ramp_limit_of_coefficient_approximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformEnergy.ramp_limit_of_coefficient_approximation
