import Navier.Semantics.FreeSurfaceModeTraction
import Navier.Semantics.DriftShearBound

/-! P1 on the native depth profiles of the mode carrier.

Depth `s ∈ [0, 1]`, `0` the bottom, so `y = h (1 - s)` in `DriftShearBound`. Two clamped profiles
`φ i` carry the drift production `(ρ α / q ^ 2) ∫ g ⟨J φ', φ 1 - φ⟩` of a speed with `u' = h g`
almost everywhere. Parts move `g` onto `u` with no boundary term and no end of `u` pinned; the
tail bound `(φ 1 - φ s) ^ 2 ≤ (1 - s) ‖φ'‖ ^ 2`, Young and the `θ` split give the constants of
`poloidal_shear_le`, with `nativeMoment = profileMoment` under the change of depth. -/

namespace Navier.Semantics.DriftShearNative

open Set MeasureTheory FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceCellCertificate
open FreeSurfaceModeTraction

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The tail of a clamped profile -/

private theorem slope_continuous (P : Profile) : ContinuousOn P.slope (Icc 0 1) := by
  simpa only [uIcc_of_le zero_le_one] using P.slope_ac.continuousOn

private theorem slope_integrable (P : Profile) {a b : ℝ} (lower : 0 ≤ a) (ordered : a ≤ b)
    (upper : b ≤ 1) : IntervalIntegrable P.slope volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ordered]
  exact (slope_continuous P).mono (Icc_subset_Icc lower upper)

/-- The rise to the surface is the integral of the slope over the suffix. -/
theorem tail_eq_integral (P : Profile) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    P.top - P.value s = ∫ t in s..1, P.slope t := by
  have whole := FreeSurfacePhysical.value_eq_integral P (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  have part := FreeSurfacePhysical.value_eq_integral P hs
  have split := intervalIntegral.integral_add_adjacent_intervals
    (slope_integrable P le_rfl hs.1 hs.2) (slope_integrable P hs.1 hs.2 le_rfl)
  unfold Profile.top
  rw [whole, part, ← split]
  ring

/-- Suffix Cauchy-Schwarz with weight `1 - s`, the pointwise bound on `Kstar` of the slope. -/
theorem tail_sq_le (P : Profile) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (P.top - P.value s) ^ 2 ≤ (1 - s) * ∫ t in s..1, P.slope t ^ 2 := by
  have continuous : ContinuousOn (fun t => (P.slope t : ℂ)) (Icc s 1) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((slope_continuous P).mono (Icc_subset_Icc hs.1 le_rfl))
  have cs := DriftShearBound.norm_integral_sq_le hs.2 continuous
  simp only [intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] at cs
  rw [tail_eq_integral P hs]
  exact cs

/-- The tail bound against the whole slope norm. -/
theorem tail_sq_le_norm (P : Profile) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (P.top - P.value s) ^ 2 ≤ (1 - s) * ‖P.slopeL2‖ ^ 2 := by
  refine (tail_sq_le P hs).trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hs.2))
  rw [FreeSurfacePhysical.slopeL2_sq]
  exact intervalIntegral.integral_mono_interval hs.1 hs.2 le_rfl
    (Filter.Eventually.of_forall fun t => sq_nonneg (P.slope t))
    (((slope_continuous P).pow 2).intervalIntegrable_of_Icc zero_le_one)

/-- The tail is `Kstar` of the slope: `φ 1 - φ = Kstar φ'`. -/
theorem Kstar_slope (P : Profile) :
    Kstar P.slopeL2 =ᵐ[unitMeasure] fun s => P.top - P.value s := by
  change (trace P.slopeL2 • one - K P.slopeL2 : L2) =ᵐ[unitMeasure] _
  rw [K_slope, trace_primitive, primitive_slope_eq_value P (by norm_num)]
  filter_upwards [Lp.coeFn_sub (P.value 1 • one) P.valueL2, Lp.coeFn_smul (P.value 1) one,
    one_coe, MemLp.coeFn_toLp P.value_memLp] with s sub smul unit value
  have value' : (P.valueL2 : ℝ → ℝ) s = P.value s := value
  rw [sub, Pi.sub_apply, smul, Pi.smul_apply, unit, smul_eq_mul, mul_one, value']
  rfl

/-! ### Native quantities on two phases -/

/-- Slope of the two phases at depth `s`. -/
def slopeAt (P : Fin 2 → Profile) (s : ℝ) : PhaseVector := WithLp.toLp 2 fun i => (P i).slope s

/-- Second derivative of the two phases at depth `s`. -/
def secondAt (P : Fin 2 → Profile) (s : ℝ) : PhaseVector := WithLp.toLp 2 fun i => (P i).second s

/-- Rise of the two phases from depth `s` to the surface. -/
def tailAt (P : Fin 2 → Profile) (s : ℝ) : PhaseVector :=
  WithLp.toLp 2 fun i => (P i).top - (P i).value s

/-- Shear production of a drift with shear `g` (`g s = G (h (1 - s))`) on two phases. -/
def nativeShear (ρ α q : ℝ) (g : ℝ → ℝ) (P : Fin 2 → Profile) : ℝ :=
  ρ * α / q ^ 2 * ∫ s in (0 : ℝ)..1, g s * inner ℝ (phaseTurn (slopeAt P s)) (tailAt P s)

/-- Kinetic energy of one phase: weight `ρ h` on the value, `ρ / (q ^ 2 h)` on the slope. -/
def nativeKinetic (ρ q h : ℝ) (P : Profile) : ℝ :=
  ρ / 2 * (h * ‖P.valueL2‖ ^ 2 + ‖P.slopeL2‖ ^ 2 / (q ^ 2 * h))

/-- Dissipation of one phase, the row of `normalLongitudinalDissipation`. -/
def nativeDissipation (μ q h : ℝ) (P : Profile) : ℝ :=
  4 * μ / h * ‖P.slopeL2‖ ^ 2 + μ / (q ^ 2 * h ^ 3) * ‖P.secondL2 + (q * h) ^ 2 • P.valueL2‖ ^ 2

/-- Depth moment `h ^ 2 ∫ (1 - s) u ^ 2` of the drift speed. -/
def nativeMoment (h : ℝ) (u : ℝ → ℝ) : ℝ := h ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * u s ^ 2

/-- `⟨J a, b⟩ = a 1 b 0 - a 0 b 1`, the imaginary part of `conj â b̂` for `â = a 0 - I a 1`. -/
theorem turn_inner (a b : PhaseVector) : inner ℝ (phaseTurn a) b = a 1 * b 0 - a 0 * b 1 := by
  simp [phaseTurn_apply, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- The native moment is `profileMoment` under `y = h (1 - s)`. -/
theorem nativeMoment_eq (h : ℝ) (u : ℝ → ℝ) :
    nativeMoment h u = DriftShearBound.profileMoment h (fun y => u (1 - y / h)) := by
  by_cases zero : h = 0
  · simp [nativeMoment, DriftShearBound.profileMoment, zero]
  have scaled := intervalIntegral.smul_integral_comp_mul_left
    (fun y => y * u (1 - y / h) ^ 2) h (a := 0) (b := 1)
  have flipped := intervalIntegral.integral_comp_sub_left
    (fun s => (1 - s) * u s ^ 2) (1 : ℝ) (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul, sub_zero, sub_self] at scaled flipped
  have cancel : ∀ x : ℝ, h * x / h = x := fun x => by field_simp
  simp only [cancel] at scaled
  unfold nativeMoment DriftShearBound.profileMoment
  rw [← scaled, ← flipped, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  ring

/-- The moment is nonnegative, whatever the sign of `u`. -/
theorem nativeMoment_nonneg (h : ℝ) (u : ℝ → ℝ) : 0 ≤ nativeMoment h u :=
  mul_nonneg (sq_nonneg h) (intervalIntegral.integral_nonneg zero_le_one fun _ hs =>
    mul_nonneg (sub_nonneg.2 hs.2) (sq_nonneg _))

/-! ### Parts -/

/-- Slope work density `⟨J φ', φ 1 - φ⟩` of two phases. -/
private def cross (P : Fin 2 → Profile) (s : ℝ) : ℝ :=
  (P 1).slope s * ((P 0).top - (P 0).value s) - (P 0).slope s * ((P 1).top - (P 1).value s)

/-- Parts move `g` onto `u`. Both boundary terms vanish: `φ' 0 = 0` at the bottom and the tail
vanishes at the surface, so neither end of `u` is pinned. -/
theorem nativeShear_eq {ρ α q h : ℝ} {u g : ℝ → ℝ} (P : Fin 2 → Profile) (depth : 0 < h)
    (speed : AbsolutelyContinuousOnInterval u 0 1)
    (shear : ∀ᵐ s ∂unitMeasure, HasDerivAt u (h * g s) s) :
    nativeShear ρ α q g P = -(ρ * α / (q ^ 2 * h)) *
      ∫ s in (0 : ℝ)..1, u s * inner ℝ (phaseTurn (secondAt P s)) (tailAt P s) := by
  have tail : ∀ i, AbsolutelyContinuousOnInterval (fun s => (P i).top - (P i).value s) 0 1 :=
    fun i => (contDiffOn_const.absolutelyContinuousOnInterval).fun_sub (P i).value_ac
  have continuous : AbsolutelyContinuousOnInterval (cross P) 0 1 :=
    ((P 1).slope_ac.fun_mul (tail 0)).fun_sub ((P 0).slope_ac.fun_mul (tail 1))
  have derivative : ∀ᵐ s ∂unitMeasure, HasDerivAt (cross P)
      ((P 1).second s * ((P 0).top - (P 0).value s) -
        (P 0).second s * ((P 1).top - (P 1).value s)) s := by
    filter_upwards [(P 0).value_derivative, (P 1).value_derivative, (P 0).slope_derivative,
      (P 1).slope_derivative] with s v0 v1 s0 s1
    have d := (s1.fun_mul (v0.const_sub (P 0).top)).fun_sub (s0.fun_mul (v1.const_sub (P 1).top))
    exact d.congr_deriv (by ring)
  have parts := integrate_by_parts speed continuous shear derivative
  have top : cross P 1 = 0 := by simp [cross, Profile.top]
  have bottom : cross P 0 = 0 := by simp [cross, (P 0).bottom_slope, (P 1).bottom_slope]
  rw [top, bottom, mul_zero, mul_zero, sub_zero, zero_sub] at parts
  have scale : (∫ s, h * g s * cross P s ∂unitMeasure) = h * ∫ s, g s * cross P s ∂unitMeasure := by
    rw [← integral_const_mul]
    congr 1
    funext s
    ring
  have left : ∀ s, g s * inner ℝ (phaseTurn (slopeAt P s)) (tailAt P s) = g s * cross P s :=
    fun s => by simp [turn_inner, slopeAt, tailAt, cross]
  have right : ∀ s, u s * inner ℝ (phaseTurn (secondAt P s)) (tailAt P s) =
      u s * ((P 1).second s * ((P 0).top - (P 0).value s) -
        (P 0).second s * ((P 1).top - (P 1).value s)) := fun s => by
    simp [turn_inner, secondAt, tailAt]
  unfold nativeShear
  simp only [left, right]
  rw [← unitIntegral_eq_interval, ← unitIntegral_eq_interval, parts, scale]
  field_simp

/-! ### The bound -/

private theorem young_pair {a c f0 f1 d0 d1 : ℝ} (positive : 0 < c) :
    |a * (f1 * d0 - f0 * d1)| ≤ c * (f0 ^ 2 + f1 ^ 2) + a ^ 2 * (d0 ^ 2 + d1 ^ 2) / (4 * c) := by
  have upper : c * (f0 ^ 2 + f1 ^ 2) + a ^ 2 * (d0 ^ 2 + d1 ^ 2) / (4 * c) -
      a * (f1 * d0 - f0 * d1) = ((2 * c * f1 - a * d0) ^ 2 + (2 * c * f0 + a * d1) ^ 2) / (4 * c) := by
    field_simp
    ring
  have lower : c * (f0 ^ 2 + f1 ^ 2) + a ^ 2 * (d0 ^ 2 + d1 ^ 2) / (4 * c) +
      a * (f1 * d0 - f0 * d1) = ((2 * c * f1 + a * d0) ^ 2 + (2 * c * f0 - a * d1) ^ 2) / (4 * c) := by
    field_simp
    ring
  have one : 0 ≤ ((2 * c * f1 - a * d0) ^ 2 + (2 * c * f0 + a * d1) ^ 2) / (4 * c) := by positivity
  have two : 0 ≤ ((2 * c * f1 + a * d0) ^ 2 + (2 * c * f0 - a * d1) ^ 2) / (4 * c) := by positivity
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem curvature_split {f z θ : ℝ} (positive : 0 < θ) :
    f ^ 2 ≤ (1 + θ) * (f + z) ^ 2 + (1 + 1 / θ) * z ^ 2 := by
  have square : (1 + θ) * (f + z) ^ 2 + (1 + 1 / θ) * z ^ 2 - f ^ 2 = (θ * (f + z) + z) ^ 2 / θ := by
    field_simp
    ring
  have : 0 ≤ (θ * (f + z) + z) ^ 2 / θ := by positivity
  linarith

private theorem pointwise_bound {a c θ f0 f1 d0 d1 x0 x1 z0 z1 S0 S1 m n : ℝ}
    (positive : 0 < c) (split : 0 < θ)
    (f0le : f0 ^ 2 ≤ (1 + θ) * x0 + (1 + 1 / θ) * z0)
    (f1le : f1 ^ 2 ≤ (1 + θ) * x1 + (1 + 1 / θ) * z1)
    (z0le : z0 ≤ m * S0) (z1le : z1 ≤ m * S1) (d0le : d0 ^ 2 ≤ n * S0) (d1le : d1 ^ 2 ≤ n * S1) :
    |a * (f1 * d0 - f0 * d1)| ≤
      c * (1 + θ) * (x0 + x1) + c * (1 + 1 / θ) * m * (S0 + S1) + a ^ 2 / (4 * c) * n * (S0 + S1) := by
  refine (young_pair positive).trans ?_
  have weight : 0 ≤ 1 + 1 / θ := by positivity
  have curvature : f0 ^ 2 + f1 ^ 2 ≤ (1 + θ) * (x0 + x1) + (1 + 1 / θ) * (m * (S0 + S1)) := by
    nlinarith [mul_le_mul_of_nonneg_left z0le weight, mul_le_mul_of_nonneg_left z1le weight]
  have first : c * (f0 ^ 2 + f1 ^ 2) ≤ c * (1 + θ) * (x0 + x1) + c * (1 + 1 / θ) * m * (S0 + S1) :=
    calc c * (f0 ^ 2 + f1 ^ 2)
        ≤ c * ((1 + θ) * (x0 + x1) + (1 + 1 / θ) * (m * (S0 + S1))) :=
          mul_le_mul_of_nonneg_left curvature positive.le
      _ = _ := by ring
  have second : a ^ 2 * (d0 ^ 2 + d1 ^ 2) / (4 * c) ≤ a ^ 2 / (4 * c) * n * (S0 + S1) := by
    have coefficient : 0 ≤ a ^ 2 / (4 * c) := by positivity
    calc a ^ 2 * (d0 ^ 2 + d1 ^ 2) / (4 * c) = a ^ 2 / (4 * c) * (d0 ^ 2 + d1 ^ 2) := by ring
      _ ≤ a ^ 2 / (4 * c) * (n * S0 + n * S1) :=
          mul_le_mul_of_nonneg_left (add_le_add d0le d1le) coefficient
      _ = _ := by ring
  linarith

private theorem curvature_memLp (P : Profile) (c : ℝ) :
    MemLp (fun s => P.second s + c * P.value s) 2 unitMeasure :=
  P.second_memLp.add (P.value_memLp.const_mul c)

private theorem curvature_sq (P : Profile) (c : ℝ) :
    ‖P.secondL2 + c • P.valueL2‖ ^ 2 = ∫ s, (P.second s + c * P.value s) ^ 2 ∂unitMeasure := by
  have same : P.secondL2 + c • P.valueL2 = (curvature_memLp P c).toLp _ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add P.secondL2 (c • P.valueL2), Lp.coeFn_smul c P.valueL2,
      MemLp.coeFn_toLp P.second_memLp, MemLp.coeFn_toLp P.value_memLp,
      MemLp.coeFn_toLp (curvature_memLp P c)] with s sum smul second value whole
    have second' : (P.secondL2 : ℝ → ℝ) s = P.second s := second
    have value' : (P.valueL2 : ℝ → ℝ) s = P.value s := value
    rw [sum, whole, Pi.add_apply, smul, Pi.smul_apply, second', value', smul_eq_mul]
  rw [← real_inner_self_eq_norm_sq, same, inner_toLp]
  simp only [pow_two]

private theorem unit_integrable {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    Integrable f unitMeasure :=
  hf.integrableOn_Icc

private theorem constants_le {ρ μ ν α q h e1 θ S0 S1 V0 V1 W0 W1 I : ℝ} (depth : 0 < h)
    (wave : 0 < q) (density : 0 < ρ) (viscosity : 0 < μ) (kinematic : ν = μ / ρ) (weight : 0 < e1)
    (split : 0 < θ) (hS0 : 0 ≤ S0) (hS1 : 0 ≤ S1) (hV0 : 0 ≤ V0) (hV1 : 0 ≤ V1) (hI : 0 ≤ I) :
    e1 * μ / (q ^ 2 * h ^ 3) * (1 + θ) * (W0 + W1) +
        (e1 * μ / (q ^ 2 * h ^ 3) * (1 + 1 / θ) * (q * h) ^ 4 * (S0 + S1) * (1 / 2) +
          (ρ * α / (q ^ 2 * h)) ^ 2 / (4 * (e1 * μ / (q ^ 2 * h ^ 3))) * (S0 + S1) * I) ≤
      e1 * (1 + θ) * (4 * μ / h * S0 + μ / (q ^ 2 * h ^ 3) * W0 +
          (4 * μ / h * S1 + μ / (q ^ 2 * h ^ 3) * W1)) +
        (α ^ 2 * (h ^ 2 * I) / (2 * e1 * ν) + e1 * (1 + 1 / θ) * ν * q ^ 4 * h ^ 2) *
          (ρ / 2 * (h * V0 + S0 / (q ^ 2 * h)) + ρ / 2 * (h * V1 + S1 / (q ^ 2 * h))) := by
  subst kinematic
  have bottom : e1 * μ / (q ^ 2 * h ^ 3) * (1 + 1 / θ) * (q * h) ^ 4 * (S0 + S1) * (1 / 2) =
      e1 * (1 + 1 / θ) * (μ / ρ) * q ^ 4 * h ^ 2 * (ρ / 2 * ((S0 + S1) / (q ^ 2 * h))) := by
    field_simp
  have drift : (ρ * α / (q ^ 2 * h)) ^ 2 / (4 * (e1 * μ / (q ^ 2 * h ^ 3))) * (S0 + S1) * I =
      α ^ 2 * (h ^ 2 * I) / (2 * e1 * (μ / ρ)) * (ρ / 2 * ((S0 + S1) / (q ^ 2 * h))) := by
    field_simp
    ring
  have curvature : e1 * μ / (q ^ 2 * h ^ 3) * (1 + θ) * (W0 + W1) +
      e1 * (1 + θ) * (4 * μ / h * (S0 + S1)) =
        e1 * (1 + θ) * (4 * μ / h * S0 + μ / (q ^ 2 * h ^ 3) * W0 +
          (4 * μ / h * S1 + μ / (q ^ 2 * h ^ 3) * W1)) := by ring
  have expand : (α ^ 2 * (h ^ 2 * I) / (2 * e1 * (μ / ρ)) +
      e1 * (1 + 1 / θ) * (μ / ρ) * q ^ 4 * h ^ 2) *
        (ρ / 2 * (h * V0 + S0 / (q ^ 2 * h)) + ρ / 2 * (h * V1 + S1 / (q ^ 2 * h))) =
      α ^ 2 * (h ^ 2 * I) / (2 * e1 * (μ / ρ)) * (ρ / 2 * ((S0 + S1) / (q ^ 2 * h))) +
        e1 * (1 + 1 / θ) * (μ / ρ) * q ^ 4 * h ^ 2 * (ρ / 2 * ((S0 + S1) / (q ^ 2 * h))) +
        (α ^ 2 * (h ^ 2 * I) / (2 * e1 * (μ / ρ)) + e1 * (1 + 1 / θ) * (μ / ρ) * q ^ 4 * h ^ 2) *
          (ρ / 2 * h * (V0 + V1)) := by ring
  have spare : 0 ≤ e1 * (1 + θ) * (4 * μ / h * (S0 + S1)) := by positivity
  have kinetic : 0 ≤ (α ^ 2 * (h ^ 2 * I) / (2 * e1 * (μ / ρ)) +
      e1 * (1 + 1 / θ) * (μ / ρ) * q ^ 4 * h ^ 2) * (ρ / 2 * h * (V0 + V1)) := by positivity
  rw [expand, ← bottom, ← drift]
  linarith

/-- P1 on two native phases, with the constants of `poloidal_shear_le`. The speed `u` is
absolutely continuous with `u' = h g` almost everywhere; `g` needs no further hypothesis and
no end of `u` is pinned. -/
theorem native_shear_le {ρ μ ν α q h e1 θ : ℝ} {u g : ℝ → ℝ} (P : Fin 2 → Profile)
    (depth : 0 < h) (wave : 0 < q) (density : 0 < ρ) (viscosity : 0 < μ)
    (kinematic : ν = μ / ρ) (weight : 0 < e1) (split : 0 < θ)
    (speed : AbsolutelyContinuousOnInterval u 0 1)
    (shear : ∀ᵐ s ∂unitMeasure, HasDerivAt u (h * g s) s) :
    |nativeShear ρ α q g P| ≤
      e1 * (1 + θ) * ∑ i, nativeDissipation μ q h (P i) +
        (α ^ 2 * nativeMoment h u / (2 * e1 * ν) + e1 * (1 + 1 / θ) * ν * q ^ 4 * h ^ 2) *
          ∑ i, nativeKinetic ρ q h (P i) := by
  obtain ⟨c, hc⟩ : ∃ c, c = e1 * μ / (q ^ 2 * h ^ 3) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = ρ * α / (q ^ 2 * h) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ‖(P 0).slopeL2‖ ^ 2 + ‖(P 1).slopeL2‖ ^ 2 := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have pointwise : ∀ s ∈ Icc (0 : ℝ) 1,
      |a * (u s * ((P 1).second s * ((P 0).top - (P 0).value s) -
        (P 0).second s * ((P 1).top - (P 1).value s)))| ≤
      c * (1 + θ) * (((P 0).second s + (q * h) ^ 2 * (P 0).value s) ^ 2 +
          ((P 1).second s + (q * h) ^ 2 * (P 1).value s) ^ 2) +
        (c * (1 + 1 / θ) * (q * h) ^ 4 * S * s + a ^ 2 / (4 * c) * S * ((1 - s) * u s ^ 2)) := by
    intro s hs
    have z : ∀ i, ((q * h) ^ 2 * (P i).value s) ^ 2 ≤ ((q * h) ^ 4 * s) * ‖(P i).slopeL2‖ ^ 2 :=
      fun i => by
        have bound := FreeSurfacePhysical.value_pointwise_sq (P i) hs
        have scale : 0 ≤ (q * h) ^ 4 := by positivity
        calc ((q * h) ^ 2 * (P i).value s) ^ 2 = (q * h) ^ 4 * (P i).value s ^ 2 := by ring
          _ ≤ (q * h) ^ 4 * (s * ‖(P i).slopeL2‖ ^ 2) := mul_le_mul_of_nonneg_left bound scale
          _ = _ := by ring
    have f : ∀ i, (P i).second s ^ 2 ≤
        (1 + θ) * ((P i).second s + (q * h) ^ 2 * (P i).value s) ^ 2 +
          (1 + 1 / θ) * ((q * h) ^ 2 * (P i).value s) ^ 2 := fun i => curvature_split split
    have bound := pointwise_bound (a := a * u s) c0 split (f 0) (f 1) (z 0) (z 1)
      (tail_sq_le_norm (P 0) hs) (tail_sq_le_norm (P 1) hs)
    rw [← mul_assoc]
    refine bound.trans (le_of_eq ?_)
    rw [hS]
    ring
  have iX : ∀ i, Integrable (fun s => ((P i).second s + (q * h) ^ 2 * (P i).value s) ^ 2)
      unitMeasure := fun i => (curvature_memLp (P i) ((q * h) ^ 2)).integrable_sq
  have iS : Integrable (fun s : ℝ => s) unitMeasure := unit_integrable continuousOn_id
  have iU : Integrable (fun s => (1 - s) * u s ^ 2) unitMeasure := by
    apply unit_integrable
    have continuous : ContinuousOn u (Icc 0 1) := by
      simpa only [uIcc_of_le zero_le_one] using speed.continuousOn
    exact (continuousOn_const.sub continuousOn_id).mul (continuous.pow 2)
  have iV : Integrable (fun s => c * (1 + θ) * (((P 0).second s + (q * h) ^ 2 * (P 0).value s) ^ 2 +
      ((P 1).second s + (q * h) ^ 2 * (P 1).value s) ^ 2)) unitMeasure :=
    ((iX 0).add (iX 1)).const_mul _
  have iW : Integrable (fun s => c * (1 + 1 / θ) * (q * h) ^ 4 * S * s +
      a ^ 2 / (4 * c) * S * ((1 - s) * u s ^ 2)) unitMeasure :=
    (iS.const_mul _).add (iU.const_mul _)
  have value : ∫ s, (c * (1 + θ) * (((P 0).second s + (q * h) ^ 2 * (P 0).value s) ^ 2 +
          ((P 1).second s + (q * h) ^ 2 * (P 1).value s) ^ 2) +
        (c * (1 + 1 / θ) * (q * h) ^ 4 * S * s + a ^ 2 / (4 * c) * S * ((1 - s) * u s ^ 2)))
          ∂unitMeasure =
      c * (1 + θ) * (‖(P 0).secondL2 + (q * h) ^ 2 • (P 0).valueL2‖ ^ 2 +
          ‖(P 1).secondL2 + (q * h) ^ 2 • (P 1).valueL2‖ ^ 2) +
        (c * (1 + 1 / θ) * (q * h) ^ 4 * S * (1 / 2) +
          a ^ 2 / (4 * c) * S * ∫ s in (0 : ℝ)..1, (1 - s) * u s ^ 2) := by
    rw [integral_add iV iW, integral_add (iS.const_mul _) (iU.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, integral_add (iX 0) (iX 1), ← curvature_sq,
      ← curvature_sq, unitIntegral_eq_interval, unitIntegral_eq_interval, integral_id]
    norm_num
  have iR : Integrable (fun s => c * (1 + θ) * (((P 0).second s + (q * h) ^ 2 * (P 0).value s) ^ 2 +
          ((P 1).second s + (q * h) ^ 2 * (P 1).value s) ^ 2) +
        (c * (1 + 1 / θ) * (q * h) ^ 4 * S * s + a ^ 2 / (4 * c) * S * ((1 - s) * u s ^ 2)))
      unitMeasure := iV.add iW
  have total := integral_mono_of_nonneg (ae_of_all _ fun s => abs_nonneg _) iR
    ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ pointwise))
  rw [value] at total
  rw [nativeShear_eq P depth speed shear]
  simp only [turn_inner, secondAt, tailAt]
  rw [← unitIntegral_eq_interval, neg_mul, abs_neg, ← integral_const_mul, ← ha]
  refine abs_integral_le_integral_abs.trans (total.trans ?_)
  have I0 : 0 ≤ ∫ s in (0 : ℝ)..1, (1 - s) * u s ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun s hs =>
      mul_nonneg (sub_nonneg.2 hs.2) (sq_nonneg _)
  simp only [Fin.sum_univ_two, nativeDissipation, nativeKinetic, nativeMoment]
  rw [hc, ha, hS]
  exact constants_le depth wave density viscosity kinematic weight split (sq_nonneg _)
    (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) I0

end

end Navier.Semantics.DriftShearNative

/-- info: 'Navier.Semantics.DriftShearNative.tail_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearNative.tail_eq_integral

/-- info: 'Navier.Semantics.DriftShearNative.tail_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearNative.tail_sq_le

/-- info: 'Navier.Semantics.DriftShearNative.tail_sq_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearNative.tail_sq_le_norm

/-- info: 'Navier.Semantics.DriftShearNative.Kstar_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearNative.Kstar_slope

/-- info: 'Navier.Semantics.DriftShearNative.slopeAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearNative.slopeAt

/-- info: 'Navier.Semantics.DriftShearNative.secondAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearNative.secondAt

/-- info: 'Navier.Semantics.DriftShearNative.tailAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearNative.tailAt

/-- info: 'Navier.Semantics.DriftShearNative.nativeShear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearNative.nativeShear

/-- info: 'Navier.Semantics.DriftShearNative.nativeKinetic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearNative.nativeKinetic

/-- info: 'Navier.Semantics.DriftShearNative.nativeDissipation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearNative.nativeDissipation

/-- info: 'Navier.Semantics.DriftShearNative.nativeMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearNative.nativeMoment

/-- info: 'Navier.Semantics.DriftShearNative.turn_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearNative.turn_inner

/-- info: 'Navier.Semantics.DriftShearNative.nativeMoment_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearNative.nativeMoment_eq

/-- info: 'Navier.Semantics.DriftShearNative.nativeMoment_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearNative.nativeMoment_nonneg

/-- info: 'Navier.Semantics.DriftShearNative.nativeShear_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearNative.nativeShear_eq

/-- info: 'Navier.Semantics.DriftShearNative.native_shear_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearNative.native_shear_le
