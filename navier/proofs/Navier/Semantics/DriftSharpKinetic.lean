import Navier.Semantics.DriftSharpPort

/-! The kinetic form of the sharp drift shear bound: no curvature word.

`sharp_main_le` splits `‖φ''‖² ≤ (1 + θ) ‖φ'' + (q h)² φ‖² + (1 + 1 / θ) (q h)⁴ ‖φ‖²` and
spends the second part through `‖φ‖² ≤ ‖φ'‖² / 2`, which costs `d (1 + 1 / θ) ν q⁴ h²` on the
whole kinetic energy. Kept on the value part of the kinetic energy, the same term costs
`2 c q²` on `K_V = ρ h ‖φ‖² / 2`, `c = d (1 + 1 / θ) ν`, while the relaxation and the remote tail
cost `2 (k + r)` on `K_Q = ρ ‖φ'‖² / (2 q² h)`. With `K_V ≤ (q h)² K_Q / 2` the production is at
most `d (1 + θ) D + K E` as soon as

  `2 (k + r) ≤ K` and `4 θ (k + r) + 2 d (1 + θ) ν q⁴ h² ≤ θ (2 + q² h²) K`

(`kinetic_le`), the exact least coefficient of the two constraints. The landed coefficient
`2 (k + r) + d (1 + 1 / θ) ν q⁴ h²` passes both rows, and so does the max form
`2 max (k + r) (c q²)`; the least word is `max (2 (k + r)) (2 K₀ / (2 + q² h²))`, `K₀` the
landed one, with gain `min (c q⁴ h²) (q² h² K₀ / (2 + q² h²)) ≥ 0` (`kinetic_gain`). The max
form alone is not always below `K₀`: it is above exactly when `2 (c q² - k - r) > c q⁴ h²`,
which needs `q² h² < 2`.

The relaxation enters only through `|a β (f)| ≤ b ‖f'‖² + k ‖f‖²` on every layer profile, so the
bound holds for any supplier of that inequality: a matrix certificate (`sharp_main_le_kinetic`)
or a similarity atlas (`DriftRelaxationAtlas`). `KineticLayerRows` are the rows of one cell
without the relaxation, `SharpRowsKinetic` adds the pencil rows of `SharpRows`. -/

namespace Navier.Semantics.DriftSharpKinetic

open MeasureTheory Set Filter FreeSurfaceVertical FreeSurfacePrimitive
open FreeSurfaceCellCertificate FreeSurfaceModeTraction FreeSurfaceModeFamily
open FreeSurfaceModeStateSpace DriftRelaxation DriftGalerkin DriftSharp DriftSharpNative
open DriftShearNative DriftShearForm DriftLoad DriftPort DriftRows DriftSharpPort
open DefiniteCertificate
open FreeSurfaceHilbertTimeRegularization (timeMeasure)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The coefficient -/

/-- **The kinetic coefficient.** With `V ≤ Q / 2` and `0 ≤ x`, the rows `2 kr ≤ K` and
`4 kr + 2 c x ≤ (2 + x) K` give `2 kr Q + 2 c x V ≤ K Q + K x V`: the first row covers the slope
part, the second the value part at its Poincaré extreme `V = Q / 2`. -/
theorem kinetic_le {kr c x Q V K : ℝ} (hQ : 0 ≤ Q) (hV : 0 ≤ V) (hx : 0 ≤ x)
    (poincare : V ≤ Q / 2) (main : 2 * kr ≤ K) (kinetic : 4 * kr + 2 * c * x ≤ (2 + x) * K) :
    2 * kr * Q + 2 * c * x * V ≤ K * Q + K * x * V := by
  rcases le_total (2 * c) K with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 main) hQ, mul_nonneg (sub_nonneg.2 h) (mul_nonneg hx hV)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (mul_nonneg hx (by linarith : 0 ≤ Q / 2 - V)),
      mul_nonneg (sub_nonneg.2 kinetic) hQ]

/-- The landed main word `2 (k + r) + c q⁴ h²`, `c = d (1 + 1 / θ) ν`. -/
def curvatureWord (kr c q h : ℝ) : ℝ := 2 * kr + c * q ^ 4 * h ^ 2

/-- The least main word of the kinetic rows, `max (2 (k + r)) (2 K₀ / (2 + q² h²))`. -/
def kineticWord (kr c q h : ℝ) : ℝ :=
  max (2 * kr) (2 * curvatureWord kr c q h / (2 + q ^ 2 * h ^ 2))

/-- The kinetic rows at `c = d (1 + 1 / θ) ν`: `2 kr ≤ K`,
`4 θ kr + 2 d (1 + θ) ν q⁴ h² ≤ θ (2 + q² h²) K` is `4 kr + 2 c q⁴ h² ≤ (2 + q² h²) K`. -/
theorem kinetic_row_iff {kr d ν θ q h K : ℝ} (split : 0 < θ) :
    4 * θ * kr + 2 * d * (1 + θ) * ν * q ^ 4 * h ^ 2 ≤ θ * (2 + q ^ 2 * h ^ 2) * K ↔
      4 * kr + 2 * (d * (1 + 1 / θ) * ν) * q ^ 4 * h ^ 2 ≤ (2 + q ^ 2 * h ^ 2) * K := by
  have e : θ * (4 * kr + 2 * (d * (1 + 1 / θ) * ν) * q ^ 4 * h ^ 2) =
      4 * θ * kr + 2 * d * (1 + θ) * ν * q ^ 4 * h ^ 2 := by
    field_simp
    ring
  rw [← e, mul_assoc θ, mul_le_mul_iff_right₀ split]

/-- The least word passes both kinetic rows. -/
theorem kineticWord_rows {kr c q h : ℝ} :
    2 * kr ≤ kineticWord kr c q h ∧
      4 * kr + 2 * c * q ^ 4 * h ^ 2 ≤ (2 + q ^ 2 * h ^ 2) * kineticWord kr c q h := by
  have pos : 0 < 2 + q ^ 2 * h ^ 2 := by positivity
  refine ⟨le_max_left _ _, ?_⟩
  have : 2 * curvatureWord kr c q h / (2 + q ^ 2 * h ^ 2) ≤ kineticWord kr c q h := le_max_right _ _
  rw [div_le_iff₀ pos] at this
  unfold curvatureWord at this
  linarith

/-- Any word passing both rows is at least the least word. -/
theorem kineticWord_le {kr c q h K : ℝ} (main : 2 * kr ≤ K)
    (kinetic : 4 * kr + 2 * c * q ^ 4 * h ^ 2 ≤ (2 + q ^ 2 * h ^ 2) * K) :
    kineticWord kr c q h ≤ K := by
  have pos : 0 < 2 + q ^ 2 * h ^ 2 := by positivity
  refine max_le main ?_
  rw [div_le_iff₀ pos]
  unfold curvatureWord
  linarith

/-- **The gain.** The landed word minus the least kinetic word is
`min (c q⁴ h²) (q² h² K₀ / (2 + q² h²))`, nonnegative for `0 ≤ c`, `0 ≤ kr`: either row set may
be accepted, the kinetic one never costs more. -/
theorem kinetic_gain (kr c q h : ℝ) :
    curvatureWord kr c q h - kineticWord kr c q h =
      min (c * q ^ 4 * h ^ 2) (q ^ 2 * h ^ 2 * curvatureWord kr c q h / (2 + q ^ 2 * h ^ 2)) := by
  have pos : 0 < 2 + q ^ 2 * h ^ 2 := by positivity
  unfold kineticWord
  rw [← min_sub_sub_left]
  · congr 1
    · unfold curvatureWord; ring
    · field_simp; ring

/-- The gain is nonnegative. -/
theorem kinetic_gain_nonneg {kr c q h : ℝ} (hkr : 0 ≤ kr) (hc : 0 ≤ c) :
    kineticWord kr c q h ≤ curvatureWord kr c q h := by
  have := kinetic_gain kr c q h
  have w0 : 0 ≤ curvatureWord kr c q h := by unfold curvatureWord; positivity
  have : 0 ≤ min (c * q ^ 4 * h ^ 2) (q ^ 2 * h ^ 2 * curvatureWord kr c q h /
      (2 + q ^ 2 * h ^ 2)) := le_min (by positivity) (by positivity)
  linarith

/-- The landed rows give the kinetic rows: `d (θ + 1) ν q⁴ h² ≤ 2 θ kCurve` and
`2 (kr + kCurve) ≤ K` with `0 ≤ K`. -/
theorem kinetic_rows_of_curvature {kr d ν θ q h kCurve K : ℝ} (split : 0 < θ)
    (curvature : d * (θ + 1) * ν * q ^ 4 * h ^ 2 ≤ 2 * θ * kCurve)
    (main : 2 * (kr + kCurve) ≤ K) (hd : 0 ≤ d) (hν : 0 ≤ ν) (K0 : 0 ≤ K) :
    2 * kr ≤ K ∧ 4 * θ * kr + 2 * d * (1 + θ) * ν * q ^ 4 * h ^ 2 ≤ θ * (2 + q ^ 2 * h ^ 2) * K := by
  have c0 : 0 ≤ kCurve := by
    have : 0 ≤ d * (θ + 1) * ν * q ^ 4 * h ^ 2 := by positivity
    nlinarith
  refine ⟨by linarith, ?_⟩
  have := mul_le_mul_of_nonneg_left main (by positivity : (0 : ℝ) ≤ 2 * θ)
  have : 0 ≤ θ * (q ^ 2 * h ^ 2) * K := by positivity
  nlinarith

/-- The max form gives the kinetic rows: `kr ≤ κ` and `d (1 + θ) ν q² ≤ θ κ` at `K = 2 κ`. -/
theorem kinetic_rows_of_max {kr d ν θ q h κ : ℝ} (split : 0 < θ) (relaxed : kr ≤ κ)
    (kinetic : d * (1 + θ) * ν * q ^ 2 ≤ θ * κ) :
    2 * kr ≤ 2 * κ ∧
      4 * θ * kr + 2 * d * (1 + θ) * ν * q ^ 4 * h ^ 2 ≤ θ * (2 + q ^ 2 * h ^ 2) * (2 * κ) := by
  refine ⟨by linarith, ?_⟩
  have := mul_le_mul_of_nonneg_left kinetic (by positivity : (0 : ℝ) ≤ 2 * q ^ 2 * h ^ 2)
  have := mul_le_mul_of_nonneg_left relaxed (by positivity : (0 : ℝ) ≤ 4 * θ)
  nlinarith

/-! ### Profile facts (as in `DriftSharpNative`) -/

private theorem slope_continuousOn (P : Profile) : ContinuousOn P.slope (Icc 0 1) := by
  simpa only [uIcc_of_le zero_le_one] using P.slope_ac.continuousOn

private theorem value_continuousOn (P : Profile) : ContinuousOn P.value (Icc 0 1) := by
  simpa only [uIcc_of_le zero_le_one] using P.value_ac.continuousOn

private theorem unit_integrable {f : ℝ → ℝ} (hf : Integrable f unitMeasure) :
    IntervalIntegrable f volume 0 1 := by
  have h : IntegrableOn f (Icc 0 1) volume := hf
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (h.mono_set Ioc_subset_Icc_self)

private theorem second_sq_integrable (P : Profile) :
    IntervalIntegrable (fun s => P.second s ^ 2) volume 0 1 :=
  unit_integrable P.second_memLp.integrable_sq

private theorem secondL2_sq (P : Profile) :
    ‖P.secondL2‖ ^ 2 = ∫ s in (0 : ℝ)..1, P.second s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change inner ℝ (P.second_memLp.toLp P.second) (P.second_memLp.toLp P.second) = _
  rw [inner_toLp, unitIntegral_eq_interval]
  simp only [pow_two]

private theorem curvature_sq (P : Profile) (c : ℝ) :
    ‖P.secondL2 + c • P.valueL2‖ ^ 2 = ∫ s in (0 : ℝ)..1, (P.second s + c * P.value s) ^ 2 := by
  have memLp : MemLp (fun s => P.second s + c * P.value s) 2 unitMeasure :=
    P.second_memLp.add (P.value_memLp.const_mul c)
  have same : P.secondL2 + c • P.valueL2 = memLp.toLp _ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add P.secondL2 (c • P.valueL2), Lp.coeFn_smul c P.valueL2,
      MemLp.coeFn_toLp P.second_memLp, MemLp.coeFn_toLp P.value_memLp,
      MemLp.coeFn_toLp memLp] with s sum smul second value whole
    have second' : (P.secondL2 : ℝ → ℝ) s = P.second s := second
    have value' : (P.valueL2 : ℝ → ℝ) s = P.value s := value
    rw [sum, whole, Pi.add_apply, smul, Pi.smul_apply, second', value', smul_eq_mul]
  rw [← real_inner_self_eq_norm_sq, same, inner_toLp, unitIntegral_eq_interval]
  simp only [pow_two]

private theorem reflect_unit {κ L x : ℝ} (hκ : 0 < κ) (inside : κ * L ≤ 1) (hx : x ∈ Icc 0 L) :
    1 - κ * x ∈ Icc (0 : ℝ) 1 :=
  ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩

private theorem integral_reflect (G : ℝ → ℝ) {κ : ℝ} (hκ : 0 < κ) (L : ℝ) :
    ∫ s in (1 - κ * L)..1, G s = κ * ∫ x in (0 : ℝ)..L, G (1 - κ * x) := by
  rw [intervalIntegral.integral_comp_sub_mul _ hκ.ne', mul_zero, sub_zero, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]

private theorem layer_primitive (P : Fin 2 → Profile) {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (inside : κ * L ≤ 1) (i : Fin 2) {x : ℝ} (hx : x ∈ Icc 0 L) :
    surfacePrimitive ((layerOf P hκ hL inside).value i) x =
      κ⁻¹ * ((P i).top - (P i).value (1 - κ * x)) := by
  have change := intervalIntegral.integral_comp_sub_mul (fun t => (P i).slope t) hκ.ne' 1
    (a := 0) (b := x)
  simp only [mul_zero, sub_zero, smul_eq_mul] at change
  rw [DriftShearNative.tail_eq_integral (P i) (reflect_unit hκ inside hx), ← change]
  rfl

private theorem layer_norm_value (P : Fin 2 → Profile) {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (inside : κ * L ≤ 1) :
    phaseNorm L (layerOf P hκ hL inside).value ≤ κ⁻¹ * ∑ i, ‖(P i).slopeL2‖ ^ 2 := by
  rw [phaseNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := integral_reflect (fun s => (P i).slope s ^ 2) hκ L
  have mono : ∫ s in (1 - κ * L)..1, (P i).slope s ^ 2 ≤ ‖(P i).slopeL2‖ ^ 2 := by
    rw [FreeSurfacePhysical.slopeL2_sq]
    exact intervalIntegral.integral_mono_interval (by linarith)
      (sub_le_self _ (mul_nonneg hκ.le hL)) le_rfl
      (Filter.Eventually.of_forall fun t => sq_nonneg _)
      (((slope_continuousOn (P i)).pow 2).intervalIntegrable_of_Icc zero_le_one)
  change ∫ x in (0 : ℝ)..L, (P i).slope (1 - κ * x) ^ 2 ≤ _
  rw [h] at mono
  rw [inv_mul_eq_div, le_div_iff₀ hκ]
  linarith

private theorem layer_norm_slope (P : Fin 2 → Profile) {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (inside : κ * L ≤ 1) :
    phaseNorm L (layerOf P hκ hL inside).slope ≤ κ * ∑ i, ‖(P i).secondL2‖ ^ 2 := by
  rw [phaseNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := integral_reflect (fun s => (P i).second s ^ 2) hκ L
  have mono : ∫ s in (1 - κ * L)..1, (P i).second s ^ 2 ≤ ‖(P i).secondL2‖ ^ 2 := by
    rw [secondL2_sq]
    exact intervalIntegral.integral_mono_interval (by linarith)
      (sub_le_self _ (mul_nonneg hκ.le hL)) le_rfl
      (Filter.Eventually.of_forall fun t => sq_nonneg _)
      (second_sq_integrable (P i))
  change ∫ x in (0 : ℝ)..L, (-κ * (P i).second (1 - κ * x)) ^ 2 ≤ _
  have same : (fun x => (-κ * (P i).second (1 - κ * x)) ^ 2) =
      fun x => κ ^ 2 * (P i).second (1 - κ * x) ^ 2 := by funext x; ring
  rw [same, intervalIntegral.integral_const_mul]
  rw [h] at mono
  nlinarith

private theorem layer_shear (P : Fin 2 → Profile) {κ L S : ℝ} {γ g : ℝ → ℝ} (hκ : 0 < κ)
    (hL : 0 ≤ L) (inside : κ * L ≤ 1) (shape : ∀ x ∈ Icc 0 L, g (1 - κ * x) = S * γ x) :
    ∫ s in (1 - κ * L)..1, g s * ((P 1).slope s * ((P 0).top - (P 0).value s) -
        (P 0).slope s * ((P 1).top - (P 1).value s)) =
      κ ^ 2 * S * shearPair γ L (layerOf P hκ hL inside).value (layerOf P hκ hL inside).value := by
  rw [integral_reflect _ hκ, shearPair, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hL] at hx
  rw [layer_primitive P hκ hL inside 0 hx, layer_primitive P hκ hL inside 1 hx, shape x hx]
  change κ * (S * γ x * ((P 1).slope (1 - κ * x) * ((P 0).top - (P 0).value (1 - κ * x)) -
    (P 0).slope (1 - κ * x) * ((P 1).top - (P 1).value (1 - κ * x)))) = κ ^ 2 * S * (γ x *
      ((P 1).slope (1 - κ * x) * (κ⁻¹ * ((P 0).top - (P 0).value (1 - κ * x))) -
        (P 0).slope (1 - κ * x) * (κ⁻¹ * ((P 1).top - (P 1).value (1 - κ * x)))))
  field_simp

private theorem young_pair {G c f0 f1 d0 d1 : ℝ} (positive : 0 < c) :
    |G * (f1 * d0 - f0 * d1)| ≤ c * (f0 ^ 2 + f1 ^ 2) + G ^ 2 * (d0 ^ 2 + d1 ^ 2) / (4 * c) := by
  have upper : c * (f0 ^ 2 + f1 ^ 2) + G ^ 2 * (d0 ^ 2 + d1 ^ 2) / (4 * c) -
      G * (f1 * d0 - f0 * d1) =
        ((2 * c * f1 - G * d0) ^ 2 + (2 * c * f0 + G * d1) ^ 2) / (4 * c) := by
    field_simp
    ring
  have lower : c * (f0 ^ 2 + f1 ^ 2) + G ^ 2 * (d0 ^ 2 + d1 ^ 2) / (4 * c) +
      G * (f1 * d0 - f0 * d1) =
        ((2 * c * f1 + G * d0) ^ 2 + (2 * c * f0 - G * d1) ^ 2) / (4 * c) := by
    field_simp
    ring
  have one : 0 ≤ ((2 * c * f1 - G * d0) ^ 2 + (2 * c * f0 + G * d1) ^ 2) / (4 * c) := by positivity
  have two : 0 ≤ ((2 * c * f1 + G * d0) ^ 2 + (2 * c * f0 - G * d1) ^ 2) / (4 * c) := by positivity
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem remote_le (P : Fin 2 → Profile) {g : ℝ → ℝ} {s0 c R : ℝ} (hs0 : s0 ∈ Icc (0 : ℝ) 1)
    (hc : 0 < c) (hg : IntervalIntegrable g volume 0 1)
    (hint : IntervalIntegrable (fun s => (1 - s) * g s ^ 2) volume 0 s0)
    (hR : ∫ s in (0 : ℝ)..s0, (1 - s) * g s ^ 2 ≤ R) :
    |∫ s in (0 : ℝ)..s0, g s * ((P 1).slope s * ((P 0).top - (P 0).value s) -
        (P 0).slope s * ((P 1).top - (P 1).value s))| ≤
      (c + R / (4 * c)) * (‖(P 0).slopeL2‖ ^ 2 + ‖(P 1).slopeL2‖ ^ 2) := by
  set Q := ‖(P 0).slopeL2‖ ^ 2 + ‖(P 1).slopeL2‖ ^ 2 with hQ
  have Q0 : 0 ≤ Q := by positivity
  have sub : Icc 0 s0 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hs0.2
  have bracket : ContinuousOn (fun s => (P 1).slope s * ((P 0).top - (P 0).value s) -
      (P 0).slope s * ((P 1).top - (P 1).value s)) (Icc 0 s0) :=
    (((slope_continuousOn (P 1)).mul (continuousOn_const.sub (value_continuousOn (P 0)))).sub
      ((slope_continuousOn (P 0)).mul (continuousOn_const.sub (value_continuousOn (P 1))))).mono sub
  have Wint : IntervalIntegrable (fun s => g s * ((P 1).slope s * ((P 0).top - (P 0).value s) -
      (P 0).slope s * ((P 1).top - (P 1).value s))) volume 0 s0 :=
    (hg.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le zero_le_one]; exact hs0)))
      |>.mul_continuousOn (by rw [uIcc_of_le hs0.1]; exact bracket)
  have slopes : ContinuousOn (fun s => (P 0).slope s ^ 2 + (P 1).slope s ^ 2) (Icc 0 1) :=
    ((slope_continuousOn (P 0)).pow 2).add ((slope_continuousOn (P 1)).pow 2)
  have Sint : IntervalIntegrable (fun s => (P 0).slope s ^ 2 + (P 1).slope s ^ 2) volume 0 s0 :=
    (slopes.mono sub).intervalIntegrable_of_Icc hs0.1
  have point : ∀ s ∈ Icc 0 s0, |g s * ((P 1).slope s * ((P 0).top - (P 0).value s) -
      (P 0).slope s * ((P 1).top - (P 1).value s))| ≤
      c * ((P 0).slope s ^ 2 + (P 1).slope s ^ 2) + Q / (4 * c) * ((1 - s) * g s ^ 2) := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := sub hs
    refine (young_pair hc).trans ?_
    have t0 := DriftShearNative.tail_sq_le_norm (P 0) hs'
    have t1 := DriftShearNative.tail_sq_le_norm (P 1) hs'
    have bound : g s ^ 2 * (((P 0).top - (P 0).value s) ^ 2 + ((P 1).top - (P 1).value s) ^ 2) ≤
        g s ^ 2 * ((1 - s) * Q) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [hQ]; linarith
    have h4 : 0 < 4 * c := by positivity
    have : g s ^ 2 * (((P 0).top - (P 0).value s) ^ 2 + ((P 1).top - (P 1).value s) ^ 2) / (4 * c) ≤
        Q / (4 * c) * ((1 - s) * g s ^ 2) := by
      rw [div_le_iff₀ h4, div_mul_eq_mul_div, div_mul_cancel₀ _ h4.ne']
      nlinarith
    linarith
  have total := intervalIntegral.integral_mono_on hs0.1 Wint.abs ((Sint.const_mul c).add
    (hint.const_mul _)) point
  rw [intervalIntegral.integral_add (Sint.const_mul c) (hint.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at total
  have Sle : ∫ s in (0 : ℝ)..s0, (P 0).slope s ^ 2 + (P 1).slope s ^ 2 ≤ Q := by
    have whole : ∫ s in (0 : ℝ)..1, (P 0).slope s ^ 2 + (P 1).slope s ^ 2 = Q := by
      rw [intervalIntegral.integral_add
        (((slope_continuousOn (P 0)).pow 2).intervalIntegrable_of_Icc zero_le_one)
        (((slope_continuousOn (P 1)).pow 2).intervalIntegrable_of_Icc zero_le_one), hQ,
        FreeSurfacePhysical.slopeL2_sq, FreeSurfacePhysical.slopeL2_sq]
    rw [← whole]
    exact intervalIntegral.integral_mono_interval le_rfl hs0.1 hs0.2
      (Filter.Eventually.of_forall fun t => by positivity)
      (slopes.intervalIntegrable_of_Icc zero_le_one)
  have hcR : Q / (4 * c) * (∫ s in (0 : ℝ)..s0, (1 - s) * g s ^ 2) ≤ Q / (4 * c) * R :=
    mul_le_mul_of_nonneg_left hR (by positivity)
  calc _ ≤ ∫ s in (0 : ℝ)..s0, |g s * ((P 1).slope s * ((P 0).top - (P 0).value s) -
        (P 0).slope s * ((P 1).top - (P 1).value s))| :=
        intervalIntegral.abs_integral_le_integral_abs hs0.1
    _ ≤ c * Q + Q / (4 * c) * R := by nlinarith
    _ = (c + R / (4 * c)) * Q := by ring

private theorem second_le (P : Profile) {θ c : ℝ} (hθ : 0 < θ) :
    ‖P.secondL2‖ ^ 2 ≤
      (1 + θ) * ‖P.secondL2 + c • P.valueL2‖ ^ 2 + (1 + 1 / θ) * c ^ 2 * ‖P.valueL2‖ ^ 2 := by
  have point : ∀ s, P.second s ^ 2 ≤ (1 + θ) * (P.second s + c * P.value s) ^ 2 +
      (1 + 1 / θ) * c ^ 2 * P.value s ^ 2 := by
    intro s
    have square : (1 + θ) * (P.second s + c * P.value s) ^ 2 + (1 + 1 / θ) * c ^ 2 * P.value s ^ 2 -
        P.second s ^ 2 = (θ * (P.second s + c * P.value s) + c * P.value s) ^ 2 / θ := by
      field_simp
      ring
    have : 0 ≤ (θ * (P.second s + c * P.value s) + c * P.value s) ^ 2 / θ := by positivity
    linarith
  have I1 : IntervalIntegrable (fun s => (P.second s + c * P.value s) ^ 2) volume 0 1 :=
    unit_integrable (P.second_memLp.add (P.value_memLp.const_mul c)).integrable_sq
  have I2 : IntervalIntegrable (fun s => P.value s ^ 2) volume 0 1 :=
    ((value_continuousOn P).pow 2).intervalIntegrable_of_Icc zero_le_one
  rw [secondL2_sq, curvature_sq, FreeSurfacePhysical.valueL2_sq]
  have mono := intervalIntegral.integral_mono_on zero_le_one (second_sq_integrable P)
    ((I1.const_mul (1 + θ)).add (I2.const_mul ((1 + 1 / θ) * c ^ 2))) fun s _ => point s
  rw [intervalIntegral.integral_add (I1.const_mul _) (I2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at mono
  linarith

/-! ### The rate of a relaxation is nonnegative -/

/-- The constant layer profile `(1, 1)`: no slope, no shear. -/
def unitProfile (L : ℝ) : LayerProfile L where
  value _ _ := 1
  slope _ _ := 0
  primitive := by intro i x _; simp
  slope_integrable := fun _ => intervalIntegrable_const
  slope_sq_integrable := fun _ => by simp

/-- A relaxation `|a β (f)| ≤ b ‖f'‖² + k ‖f‖²` on `[0, L]`, `0 < L`, has `0 ≤ k`: at the constant
profile the shear and the slope vanish and the norm is `2 L`. -/
theorem rate_nonneg_of_relaxation {γ : ℝ → ℝ} {L a b k : ℝ} (hL : 0 < L)
    (relax : ∀ f : LayerProfile L,
      |a * shearPair γ L f.value f.value| ≤ b * phaseNorm L f.slope + k * phaseNorm L f.value) :
    0 ≤ k := by
  have h := relax (unitProfile L)
  have shear : shearPair γ L (unitProfile L).value (unitProfile L).value = 0 := by
    simp [shearPair, unitProfile]
  have slope : phaseNorm L (unitProfile L).slope = 0 := by simp [phaseNorm, unitProfile]
  have value : phaseNorm L (unitProfile L).value = 2 * L := by
    simp [phaseNorm, unitProfile]
  rw [shear, slope, value, mul_zero, abs_zero, mul_zero, zero_add] at h
  nlinarith

/-! ### The kinetic bound -/

/-- **Sharp drift shear bound, kinetic form, from a relaxation.** The setting of `sharp_main_le`
with the pencil and tail rows replaced by any relaxation `|a β (f)| ≤ b ‖f'‖² + k ‖f‖²` on the
layer profiles of `[0, L]`, `0 ≤ b`, and the curvature split charged on the kinetic energy: with
the rows `2 (k + r) ≤ K` and `4 θ (k + r) + 2 d (1 + θ) ν q⁴ h² ≤ θ (2 + q² h²) K` the production is
at most `d (1 + θ) D + K E`. -/
theorem sharp_main_le_kinetic_of_relaxation {ρ μ ν α q h θ δ L S a b k r d K : ℝ}
    {γ g : ℝ → ℝ} (P : Fin 2 → Profile)
    (depth : 0 < h) (wave : 0 < q) (density : 0 < ρ) (viscosity : 0 < μ)
    (kinematic : ν = μ / ρ) (split : 0 < θ) (layer : 0 < δ) (hL : 0 < L)
    (inside : δ * L ≤ h) (shape : ∀ x ∈ Icc 0 L, g (1 - δ / h * x) = S * γ x)
    (hg : IntervalIntegrable g volume 0 1)
    (remote_integrable : IntervalIntegrable (fun s => (1 - s) * g s ^ 2) volume 0 (1 - δ / h * L))
    (remote : α ^ 2 * h ^ 2 * ∫ s in (0 : ℝ)..(1 - δ / h * L), (1 - s) * g s ^ 2 ≤ r ^ 2)
    (hr : 0 < r) (amplitude : |α * S| * δ ≤ a) (penalty : b * δ ^ 2 ≤ d * ν) (hb : 0 ≤ b)
    (relax : ∀ f : LayerProfile L,
      |a * shearPair γ L f.value f.value| ≤ b * phaseNorm L f.slope + k * phaseNorm L f.value)
    (main : 2 * (k + r) ≤ K)
    (kinetic : 4 * θ * (k + r) + 2 * d * (1 + θ) * ν * q ^ 4 * h ^ 2 ≤
      θ * (2 + q ^ 2 * h ^ 2) * K) :
    |ρ * α / q ^ 2 * ∫ s in (0 : ℝ)..1, g s *
        inner ℝ (phaseTurn (WithLp.toLp 2 fun i => (P i).slope s))
          (WithLp.toLp 2 fun i => (P i).top - (P i).value s)| ≤
      d * (1 + θ) * ∑ i, (4 * μ / h * ‖(P i).slopeL2‖ ^ 2 +
          μ / (q ^ 2 * h ^ 3) * ‖(P i).secondL2 + (q * h) ^ 2 • (P i).valueL2‖ ^ 2) +
        K * ∑ i, ρ / 2 * (h * ‖(P i).valueL2‖ ^ 2 + ‖(P i).slopeL2‖ ^ 2 / (q ^ 2 * h)) := by
  -- constants
  have ν0 : 0 < ν := by rw [kinematic]; positivity
  have d0 : 0 ≤ d := (mul_nonneg_iff_of_pos_right ν0).mp (le_trans (by positivity) penalty)
  have k0 : 0 ≤ k := rate_nonneg_of_relaxation hL relax
  have a0 : 0 ≤ a := le_trans (by positivity) amplitude
  set κ := δ / h with hκ
  have κ0 : 0 < κ := div_pos layer depth
  have κL : κ * L ≤ 1 := by rw [hκ, div_mul_eq_mul_div, div_le_one depth]; exact inside
  set s0 := 1 - κ * L with hs0
  have s0mem : s0 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, sub_le_self _ (mul_nonneg κ0.le hL.le)⟩
  set Q := ∑ i, ‖(P i).slopeL2‖ ^ 2 with hQ
  set A := ∑ i, ‖(P i).secondL2‖ ^ 2 with hA
  set V := ∑ i, ‖(P i).valueL2‖ ^ 2 with hV
  set Cv := ∑ i, ‖(P i).secondL2 + (q * h) ^ 2 • (P i).valueL2‖ ^ 2 with hCv
  have Q0 : 0 ≤ Q := by positivity
  have A0 : 0 ≤ A := by positivity
  have V0 : 0 ≤ V := by positivity
  -- the integrand
  set W : ℝ → ℝ := fun s => g s * ((P 1).slope s * ((P 0).top - (P 0).value s) -
    (P 0).slope s * ((P 1).top - (P 1).value s)) with hW
  have integrand : (fun s => g s * inner ℝ (phaseTurn (WithLp.toLp 2 fun i => (P i).slope s))
      (WithLp.toLp 2 fun i => (P i).top - (P i).value s)) = W := by
    funext s
    rw [turn_inner]
  rw [integrand]
  have bracket : ContinuousOn (fun s => (P 1).slope s * ((P 0).top - (P 0).value s) -
      (P 0).slope s * ((P 1).top - (P 1).value s)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((slope_continuousOn (P 1)).mul (continuousOn_const.sub (value_continuousOn (P 0)))).sub
      ((slope_continuousOn (P 0)).mul (continuousOn_const.sub (value_continuousOn (P 1))))
  have Wint : IntervalIntegrable W volume 0 1 := hg.mul_continuousOn bracket
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (Wint.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le zero_le_one]; exact s0mem)))
    (Wint.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; exact s0mem) right_mem_uIcc))
  rw [← hsplit, mul_add, layer_shear P κ0 hL.le κL shape]
  set f := layerOf P κ0 hL.le κL
  -- near part through the relaxation
  have nv := layer_norm_value P κ0 hL.le κL
  have ns := layer_norm_slope P κ0 hL.le κL
  set β := shearPair γ L f.value f.value
  have near : |ρ * α / q ^ 2 * (κ ^ 2 * S * β)| ≤
      d * μ / (q ^ 2 * h ^ 3) * A + ρ * k / (q ^ 2 * h) * Q := by
    have coef : 0 < ρ * κ ^ 2 / (q ^ 2 * δ) := by positivity
    have e : ρ * α / q ^ 2 * (κ ^ 2 * S * β) = ρ * κ ^ 2 / (q ^ 2 * δ) * (δ * ((α * S) * β)) := by
      field_simp
    have step1 : |δ * ((α * S) * β)| ≤ |a * β| := by
      rw [abs_mul, abs_mul, abs_mul a, abs_of_pos layer, abs_of_nonneg a0, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [mul_comm δ |α * S|]) (abs_nonneg β)
    have step2 : |a * β| ≤ b * (κ * A) + k * (κ⁻¹ * Q) :=
      (relax f).trans (add_le_add (mul_le_mul_of_nonneg_left ns hb)
        (mul_le_mul_of_nonneg_left nv k0))
    have step3 : ρ * κ ^ 2 / (q ^ 2 * δ) * (b * (κ * A) + k * (κ⁻¹ * Q)) =
        ρ * (b * δ ^ 2) * A / (q ^ 2 * h ^ 3) + ρ * k / (q ^ 2 * h) * Q := by
      rw [hκ]
      field_simp
    have step4 : ρ * (b * δ ^ 2) * A / (q ^ 2 * h ^ 3) ≤ d * μ / (q ^ 2 * h ^ 3) * A := by
      have : ρ * (b * δ ^ 2) ≤ d * μ := by
        calc ρ * (b * δ ^ 2) ≤ ρ * (d * ν) := mul_le_mul_of_nonneg_left penalty density.le
          _ = d * μ := by rw [kinematic]; field_simp
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this A0) (by positivity)
    rw [e, abs_mul, abs_of_pos coef]
    calc _ ≤ ρ * κ ^ 2 / (q ^ 2 * δ) * (b * (κ * A) + k * (κ⁻¹ * Q)) :=
          mul_le_mul_of_nonneg_left (step1.trans step2) coef.le
      _ ≤ _ := by rw [step3]; linarith
  -- remote part
  have far : |ρ * α / q ^ 2 * ∫ s in (0 : ℝ)..s0, W s| ≤ ρ * r / (q ^ 2 * h) * Q := by
    by_cases hα : α = 0
    · simp only [hα, mul_zero, zero_div, zero_mul, abs_zero]
      positivity
    have hpos : 0 < |α| := abs_pos.mpr hα
    have hc : 0 < r / (2 * |α| * h) := by positivity
    have hR : ∫ s in (0 : ℝ)..s0, (1 - s) * g s ^ 2 ≤ r ^ 2 / (α ^ 2 * h ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [mul_comm (α ^ 2 * h ^ 2) (∫ s in (0 : ℝ)..s0, (1 - s) * g s ^ 2)]
    have bound := remote_le P s0mem hc hg remote_integrable hR
    have hQ2 : ‖(P 0).slopeL2‖ ^ 2 + ‖(P 1).slopeL2‖ ^ 2 = Q := by rw [hQ, Fin.sum_univ_two]
    rw [hQ2] at bound
    have value : ρ * |α| / q ^ 2 * ((r / (2 * |α| * h) + r ^ 2 / (α ^ 2 * h ^ 2) /
        (4 * (r / (2 * |α| * h)))) * Q) = ρ * r / (q ^ 2 * h) * Q := by
      rw [← sq_abs α]
      field_simp
      ring
    rw [abs_mul, abs_div, abs_mul, abs_of_pos density, abs_of_pos (by positivity : (0 : ℝ) < q ^ 2),
      ← value]
    exact mul_le_mul_of_nonneg_left bound (by positivity)
  -- strain, kept on the value part
  have strain : A ≤ (1 + θ) * Cv + (1 + 1 / θ) * (q * h) ^ 4 * V := by
    rw [hA, hCv, hV, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (second_le (P i) (c := (q * h) ^ 2) split).trans (le_of_eq (by ring))
  have poincare : V ≤ Q / 2 := by
    rw [hV, hQ, Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => FreeSurfacePhysical.value_poincare_sq (P i)
  -- the coefficient
  have kin : 4 * (k + r) + 2 * (d * (1 + 1 / θ) * ν * q ^ 2) * (q ^ 2 * h ^ 2) ≤
      (2 + q ^ 2 * h ^ 2) * K := by
    have := (kinetic_row_iff (kr := k + r) (d := d) (ν := ν) (q := q) (h := h) (K := K) split).mp
      kinetic
    linarith
  have lp := kinetic_le Q0 V0 (by positivity : (0 : ℝ) ≤ q ^ 2 * h ^ 2) poincare main kin
  have lp' := mul_le_mul_of_nonneg_left lp (by positivity : (0 : ℝ) ≤ ρ / (2 * q ^ 2 * h))
  have e1 : ρ / (2 * q ^ 2 * h) * (2 * (k + r) * Q +
      2 * (d * (1 + 1 / θ) * ν * q ^ 2) * (q ^ 2 * h ^ 2) * V) =
      ρ * k / (q ^ 2 * h) * Q + ρ * r / (q ^ 2 * h) * Q + d * (1 + 1 / θ) * μ * q ^ 2 * h * V := by
    rw [kinematic]
    field_simp
  have e2 : ρ / (2 * q ^ 2 * h) * (K * Q + K * (q ^ 2 * h ^ 2) * V) =
      K * (ρ / 2 * h * V) + K * (ρ / 2 * (Q / (q ^ 2 * h))) := by
    field_simp
    ring
  rw [e1, e2] at lp'
  have hA' := mul_le_mul_of_nonneg_left strain (by positivity : 0 ≤ d * μ / (q ^ 2 * h ^ 3))
  have expand : d * μ / (q ^ 2 * h ^ 3) * ((1 + θ) * Cv + (1 + 1 / θ) * (q * h) ^ 4 * V) =
      d * (1 + θ) * (μ / (q ^ 2 * h ^ 3) * Cv) + d * (1 + 1 / θ) * μ * q ^ 2 * h * V := by
    field_simp
  have target : d * (1 + θ) * ∑ i, (4 * μ / h * ‖(P i).slopeL2‖ ^ 2 +
        μ / (q ^ 2 * h ^ 3) * ‖(P i).secondL2 + (q * h) ^ 2 • (P i).valueL2‖ ^ 2) +
      K * ∑ i, ρ / 2 * (h * ‖(P i).valueL2‖ ^ 2 + ‖(P i).slopeL2‖ ^ 2 / (q ^ 2 * h)) =
      d * (1 + θ) * (4 * μ / h * Q) + d * (1 + θ) * (μ / (q ^ 2 * h ^ 3) * Cv) +
        (K * (ρ / 2 * h * V) + K * (ρ / 2 * (Q / (q ^ 2 * h)))) := by
    simp only [hQ, hV, hCv, Fin.sum_univ_two]
    ring
  have rest : 0 ≤ d * (1 + θ) * (4 * μ / h * Q) := by positivity
  rw [target]
  calc _ ≤ |ρ * α / q ^ 2 * ∫ s in (0 : ℝ)..s0, W s| + |ρ * α / q ^ 2 * (κ ^ 2 * S * β)| :=
        abs_add_le _ _
    _ ≤ _ := by linarith only [near, far, hA', expand, lp', rest]

/-- **Sharp drift shear bound, kinetic form.** The hypotheses of `sharp_main_le` with the
curvature split charged on the kinetic energy: the rows `2 (k + r) ≤ K` and
`4 θ (k + r) + 2 d (1 + θ) ν q⁴ h² ≤ θ (2 + q² h²) K` give the production at most
`d (1 + θ) D + K E`. -/
theorem sharp_main_le_kinetic {ρ μ ν α q h θ δ L S a b lam k astar c2 C r d K : ℝ} {N : ℕ}
    {γ g : ℝ → ℝ} (P : Fin 2 → Profile)
    (depth : 0 < h) (wave : 0 < q) (density : 0 < ρ) (viscosity : 0 < μ)
    (kinematic : ν = μ / ρ) (split : 0 < θ) (layer : 0 < δ) (hN : 0 < N) (hL : 0 < L)
    (inside : δ * L ≤ h) (shape : ∀ x ∈ Icc 0 L, g (1 - δ / h * x) = S * γ x)
    (hγ : ContinuousOn γ (Icc 0 L)) (hC : ∫ x in (0 : ℝ)..L, x * γ x ^ 2 ≤ C)
    (hg : IntervalIntegrable g volume 0 1)
    (remote_integrable : IntervalIntegrable (fun s => (1 - s) * g s ^ 2) volume 0 (1 - δ / h * L))
    (remote : α ^ 2 * h ^ 2 * ∫ s in (0 : ℝ)..(1 - δ / h * L), (1 - s) * g s ^ 2 ≤ r ^ 2)
    (hr : 0 < r) (amplitude : |α * S| * δ ≤ a) (penalty : b * δ ^ 2 ≤ d * ν)
    (hstar : 0 < astar) (hnorm : a ^ 2 * C ≤ 4 * astar ^ 2) (hc2 : width N L ^ 2 / 6 ≤ c2)
    (finite : PencilBound γ N L a b lam) (tail : TailRow lam k astar b c2)
    (main : 2 * (k + r) ≤ K)
    (kinetic : 4 * θ * (k + r) + 2 * d * (1 + θ) * ν * q ^ 4 * h ^ 2 ≤
      θ * (2 + q ^ 2 * h ^ 2) * K) :
    |ρ * α / q ^ 2 * ∫ s in (0 : ℝ)..1, g s *
        inner ℝ (phaseTurn (WithLp.toLp 2 fun i => (P i).slope s))
          (WithLp.toLp 2 fun i => (P i).top - (P i).value s)| ≤
      d * (1 + θ) * ∑ i, (4 * μ / h * ‖(P i).slopeL2‖ ^ 2 +
          μ / (q ^ 2 * h ^ 3) * ‖(P i).secondL2 + (q * h) ^ 2 • (P i).valueL2‖ ^ 2) +
        K * ∑ i, ρ / 2 * (h * ‖(P i).valueL2‖ ^ 2 + ‖(P i).slopeL2‖ ^ 2 / (q ^ 2 * h)) := by
  have c2pos : 0 < c2 := lt_of_lt_of_le (by have := width_pos hN hL; positivity) hc2
  have b0 : 0 < b := lt_of_le_of_lt (mul_nonneg hstar.le c2pos.le) tail.gap
  exact sharp_main_le_kinetic_of_relaxation P depth wave density viscosity kinematic split layer hL
    inside shape hg remote_integrable remote hr amplitude penalty b0.le
    (scalar_relaxation_of_fe hN hL hγ hC hstar hnorm hc2 finite tail) main kinetic

/-- **The max form.** Under the hypotheses of `sharp_main_le` the production is at most
`d (1 + θ) D + 2 max (k + r) (d (1 + 1 / θ) ν q²) E`. -/
theorem sharp_main_le_max {ρ μ ν α q h θ δ L S a b lam k astar c2 C r d : ℝ} {N : ℕ}
    {γ g : ℝ → ℝ} (P : Fin 2 → Profile)
    (depth : 0 < h) (wave : 0 < q) (density : 0 < ρ) (viscosity : 0 < μ)
    (kinematic : ν = μ / ρ) (split : 0 < θ) (layer : 0 < δ) (hN : 0 < N) (hL : 0 < L)
    (inside : δ * L ≤ h) (shape : ∀ x ∈ Icc 0 L, g (1 - δ / h * x) = S * γ x)
    (hγ : ContinuousOn γ (Icc 0 L)) (hC : ∫ x in (0 : ℝ)..L, x * γ x ^ 2 ≤ C)
    (hg : IntervalIntegrable g volume 0 1)
    (remote_integrable : IntervalIntegrable (fun s => (1 - s) * g s ^ 2) volume 0 (1 - δ / h * L))
    (remote : α ^ 2 * h ^ 2 * ∫ s in (0 : ℝ)..(1 - δ / h * L), (1 - s) * g s ^ 2 ≤ r ^ 2)
    (hr : 0 < r) (amplitude : |α * S| * δ ≤ a) (penalty : b * δ ^ 2 ≤ d * ν)
    (hstar : 0 < astar) (hnorm : a ^ 2 * C ≤ 4 * astar ^ 2) (hc2 : width N L ^ 2 / 6 ≤ c2)
    (finite : PencilBound γ N L a b lam) (tail : TailRow lam k astar b c2) :
    |ρ * α / q ^ 2 * ∫ s in (0 : ℝ)..1, g s *
        inner ℝ (phaseTurn (WithLp.toLp 2 fun i => (P i).slope s))
          (WithLp.toLp 2 fun i => (P i).top - (P i).value s)| ≤
      d * (1 + θ) * ∑ i, (4 * μ / h * ‖(P i).slopeL2‖ ^ 2 +
          μ / (q ^ 2 * h ^ 3) * ‖(P i).secondL2 + (q * h) ^ 2 • (P i).valueL2‖ ^ 2) +
        2 * max (k + r) (d * (1 + 1 / θ) * ν * q ^ 2) *
          ∑ i, ρ / 2 * (h * ‖(P i).valueL2‖ ^ 2 + ‖(P i).slopeL2‖ ^ 2 / (q ^ 2 * h)) := by
  have rows := kinetic_rows_of_max (kr := k + r) (d := d) (ν := ν) (q := q) (h := h) split
    (le_max_left (k + r) (d * (1 + 1 / θ) * ν * q ^ 2)) (by
      have := le_max_right (k + r) (d * (1 + 1 / θ) * ν * q ^ 2)
      have e : θ * (d * (1 + 1 / θ) * ν * q ^ 2) = d * (1 + θ) * ν * q ^ 2 := by
        field_simp
        ring
      rw [← e]
      exact mul_le_mul_of_nonneg_left this split.le)
  exact sharp_main_le_kinetic P depth wave density viscosity kinematic split layer hN hL inside
    shape hγ hC hg remote_integrable remote hr amplitude penalty hstar hnorm hc2 finite tail
    rows.1 rows.2

/-! ### The main bound in the port -/

private theorem unit_interval {f : ℝ → ℝ} (hf : Integrable f unitMeasure) :
    IntervalIntegrable f volume 0 1 := by
  have h : IntegrableOn f (Icc 0 1) volume := hf
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (h.mono_set Ioc_subset_Icc_self)

private theorem shear_integrable {g : L2} {G : ℝ → ℝ} (ae : (g : ℝ → ℝ) =ᵐ[unitMeasure] G) :
    IntervalIntegrable G volume 0 1 :=
  unit_interval (((Lp.memLp g).integrable one_le_two).congr ae)

private theorem moment_integrable {g : L2} {G : ℝ → ℝ} (ae : (g : ℝ → ℝ) =ᵐ[unitMeasure] G)
    {s0 : ℝ} (hs0 : s0 ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s => (1 - s) * G s ^ 2) volume 0 s0 := by
  have square : Integrable (fun s => G s ^ 2) unitMeasure := by
    refine (Lp.memLp g).integrable_sq.congr ?_
    filter_upwards [ae] with s hs
    rw [hs]
  have part := (unit_interval square).mono_set
    (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le zero_le_one]; exact hs0))
  exact part.continuousOn_mul (continuousOn_const.sub continuousOn_id)

section Main

variable (p : Point) (k : Frequency)

/-- The kinetic row at a point, `ρ` times the row of `sharp_main_le_kinetic_of_relaxation`:
`4 θ ρ (k + r) + 2 d (θ + 1) μ q⁴ h² ≤ θ ρ (2 + q² h²) K`, `q² = waveSquare k`. -/
theorem kinetic_row_point {θ kRelax r d K : ℝ}
    (kinetic : 4 * θ * p.1.density * (kRelax + r) +
      2 * d * (θ + 1) * p.1.viscosity * waveSquare k ^ 2 * p.1.depth ^ 2 ≤
        θ * p.1.density * (2 + waveSquare k * p.1.depth ^ 2) * K) :
    4 * θ * (kRelax + r) + 2 * d * (1 + θ) * kinematic p * waveNumber k ^ 4 * p.1.depth ^ 2 ≤
      θ * (2 + waveNumber k ^ 2 * p.1.depth ^ 2) * K := by
  have ρ := p.2.density
  have fourth : waveNumber k ^ 4 = waveSquare k ^ 2 := by rw [← waveNumber_sq]; ring
  rw [fourth, waveNumber_sq]
  unfold kinematic
  have e : 4 * θ * (kRelax + r) + 2 * d * (1 + θ) * (p.1.viscosity / p.1.density) *
      waveSquare k ^ 2 * p.1.depth ^ 2 = (4 * θ * p.1.density * (kRelax + r) +
        2 * d * (θ + 1) * p.1.viscosity * waveSquare k ^ 2 * p.1.depth ^ 2) / p.1.density := by
    field_simp
    ring
  rw [e, div_le_iff₀ ρ]
  linarith

/-- **The kinetic main bound from a relaxation.** At one time, with the shear `g` equal almost
everywhere to `G`, the layer hypotheses of `sharp_main_le` at the point, any relaxation on
`[0, L]` and the two kinetic rows give the main bound of share `d (1 + θ)` and coefficient `K`. -/
theorem mainBound_of_relaxation_kinetic {θ δ L S a b kRelax r d K : ℝ} {γ G : ℝ → ℝ} {g : L2}
    (ae : (g : ℝ → ℝ) =ᵐ[unitMeasure] G) (split : 0 < θ) (layer : 0 < δ) (hL : 0 < L)
    (inside : δ * L ≤ p.1.depth)
    (shape : ∀ x ∈ Icc 0 L, G (1 - δ / p.1.depth * x) = S * γ x)
    (remote : windWave k ^ 2 * p.1.depth ^ 2 *
      ∫ s in (0 : ℝ)..(1 - δ / p.1.depth * L), (1 - s) * G s ^ 2 ≤ r ^ 2)
    (hr : 0 < r) (amplitude : |windWave k * S| * δ ≤ a) (penalty : b * δ ^ 2 ≤ d * kinematic p)
    (hb : 0 ≤ b)
    (relax : ∀ f : LayerProfile L, |a * shearPair γ L f.value f.value| ≤
      b * phaseNorm L f.slope + kRelax * phaseNorm L f.value)
    (main : 2 * (kRelax + r) ≤ K)
    (kinetic : 4 * θ * p.1.density * (kRelax + r) +
      2 * d * (θ + 1) * p.1.viscosity * waveSquare k ^ 2 * p.1.depth ^ 2 ≤
        θ * p.1.density * (2 + waveSquare k * p.1.depth ^ 2) * K) :
    MainBound p k g (d * (1 + θ)) K := by
  have depth := p.2.depth
  have s0 : 1 - δ / p.1.depth * L ∈ Icc (0 : ℝ) 1 := by
    have far : 0 ≤ δ / p.1.depth * L := by positivity
    refine ⟨?_, by linarith⟩
    rw [div_mul_eq_mul_div, sub_nonneg, div_le_one depth]
    exact inside
  intro v
  unfold formShear
  rw [poloidalV_norm_sq, poloidalH_norm_sq, nativeShear_congr ae]
  exact sharp_main_le_kinetic_of_relaxation (phaseProfile p k v) depth (waveNumber_pos k)
    p.2.density p.2.viscosity rfl split layer hL inside shape (shear_integrable ae)
    (moment_integrable ae s0) remote hr amplitude penalty hb relax main
    (kinetic_row_point p k kinetic)

/-- **The certified kinetic main bound.** `mainBound_of_sharp` with the kinetic rows in place of
the curvature word: share `d (1 + θ)`, coefficient `K`. -/
theorem mainBound_of_sharp_kinetic {θ δ L S a b lam kRelax astar c2 C r d K : ℝ} {N : ℕ}
    {γ G : ℝ → ℝ} {g : L2} (ae : (g : ℝ → ℝ) =ᵐ[unitMeasure] G) (split : 0 < θ) (layer : 0 < δ)
    (hN : 0 < N) (hL : 0 < L) (inside : δ * L ≤ p.1.depth)
    (shape : ∀ x ∈ Icc 0 L, G (1 - δ / p.1.depth * x) = S * γ x)
    (hγ : ContinuousOn γ (Icc 0 L)) (hC : ∫ x in (0 : ℝ)..L, x * γ x ^ 2 ≤ C)
    (remote : windWave k ^ 2 * p.1.depth ^ 2 *
      ∫ s in (0 : ℝ)..(1 - δ / p.1.depth * L), (1 - s) * G s ^ 2 ≤ r ^ 2)
    (hr : 0 < r) (amplitude : |windWave k * S| * δ ≤ a) (penalty : b * δ ^ 2 ≤ d * kinematic p)
    (hstar : 0 < astar) (hnorm : a ^ 2 * C ≤ 4 * astar ^ 2) (hc2 : width N L ^ 2 / 6 ≤ c2)
    (cert : Certificate)
    (hbox : cert.Encloses ((lam : ℂ) • massMatrix N L -
      ((a : ℂ) • shearMatrix γ N L - (b : ℂ) • stiffnessMatrix N L)))
    (hcheck : cert.Checks (N + 1)) (tail : TailRow lam kRelax astar b c2)
    (main : 2 * (kRelax + r) ≤ K)
    (kinetic : 4 * θ * p.1.density * (kRelax + r) +
      2 * d * (θ + 1) * p.1.viscosity * waveSquare k ^ 2 * p.1.depth ^ 2 ≤
        θ * p.1.density * (2 + waveSquare k * p.1.depth ^ 2) * K) :
    MainBound p k g (d * (1 + θ)) K := by
  have c2pos : 0 < c2 := lt_of_lt_of_le (by have := width_pos hN hL; positivity) hc2
  have b0 : 0 < b := lt_of_le_of_lt (mul_nonneg hstar.le c2pos.le) tail.gap
  exact mainBound_of_relaxation_kinetic p k ae split layer hL inside shape remote hr amplitude
    penalty b0.le (scalar_relaxation_of_fe hN hL hγ hC hstar hnorm hc2
      (pencilBound_of_certificate cert hbox hcheck) tail) main kinetic

end Main

/-! ### The rows of a cell -/

/-- The rows of one drift cell on the kinetic route without the relaxation, at the point `p`
and the mode `k`: the layer rows of `SharpRows` at the right endpoint (`inside`, `amplitude`,
`penalty`, `remote` with the tail word `T`), `0 ≤ b`, the two kinetic rows on the main word `K`
in physical form, and the supplied rows of `DriftRows` at share `d (1 + θ)`. -/
structure KineticLayerRows (p : Point) (k : Frequency)
    (L T a b kRelax r d θ δ₁ S₁ e2 K D Tw J Cw s kJet kLift kSurface kSmall κ g : ℝ) :
    Prop where
  length : 0 < L
  ratio : 0 < θ
  penaltyWord : 0 ≤ b
  inside : δ₁ * L ≤ p.1.depth
  amplitude : |windWave k * S₁| * δ₁ ≤ a
  penalty : p.1.density * b * δ₁ ^ 2 ≤ d * p.1.viscosity
  remoteWord : 0 < r
  remote : windWave k ^ 2 * S₁ ^ 2 * δ₁ ^ 2 * T ≤ r ^ 2
  main : 2 * (kRelax + r) ≤ K
  kinetic : 4 * θ * p.1.density * (kRelax + r) +
      2 * d * (θ + 1) * p.1.viscosity * waveSquare k ^ 2 * p.1.depth ^ 2 ≤
    θ * p.1.density * (2 + waveSquare k * p.1.depth ^ 2) * K
  supplied : SuppliedRows p k (d * (1 + θ)) e2 K D Tw J Cw s kJet kLift kSurface kSmall κ g

/-- The kernel rows of one drift cell on the sharp route in the kinetic form: `SharpRows` with
the curvature and main rows replaced by the two kinetic rows (no curvature word). -/
structure SharpRowsKinetic (p : Point) (k : Frequency) (N : ℕ)
    (L C T a b lam kRelax astar c2 r d θ δ₁ S₁ e2 K D Tw J Cw s kJet kLift kSurface kSmall κ g : ℝ) :
    Prop extends KineticLayerRows p k L T a b kRelax r d θ δ₁ S₁ e2 K D Tw J Cw s kJet kLift
      kSurface kSmall κ g where
  elements : 0 < N
  normWord : 0 < astar
  norm : a ^ 2 * C ≤ 4 * astar ^ 2
  element : L ^ 2 ≤ 6 * (N : ℝ) ^ 2 * c2
  tail : TailRow lam kRelax astar b c2

section Cell

variable (p : Point) (k : Frequency)
variable {N : ℕ} {L C T a b lam kRelax astar c2 r d θ δ₁ S₁ kCurve e2 K D Tw J Cw s kJet kLift
  kSurface kSmall κ g : ℝ}

/-- **The landed rows pass the kinetic rows.** `SharpRows` give `SharpRowsKinetic` on the same
words: the curvature and main rows imply the two kinetic rows. -/
theorem sharpRowsKinetic_of_sharpRows
    (rows : SharpRows p k N L C T a b lam kRelax astar c2 r d θ δ₁ S₁ kCurve e2 K D Tw J Cw s kJet
      kLift kSurface kSmall κ g) :
    SharpRowsKinetic p k N L C T a b lam kRelax astar c2 r d θ δ₁ S₁ e2 K D Tw J Cw s kJet kLift
      kSurface kSmall κ g := by
  have hL := rows.length
  have c2pos : 0 < c2 := by
    have n : (0 : ℝ) < N := by exact_mod_cast rows.elements
    nlinarith [rows.element, sq_pos_of_pos hL]
  have b0 : 0 < b := lt_of_le_of_lt (mul_nonneg rows.normWord.le c2pos.le) rows.tail.gap
  have ρ := p.2.density
  have μ := p.2.viscosity
  have d0 : 0 ≤ d := by
    have := rows.supplied.fraction
    have := rows.ratio
    nlinarith
  have curve : d * (θ + 1) * (p.1.viscosity / p.1.density) * waveNumber k ^ 4 *
      p.1.depth ^ 2 ≤ 2 * θ * kCurve := by
    have := curvature_le_of_check p k rows.ratio rows.curvature
    unfold kinematic at this
    have e : d * (1 + 1 / θ) * (p.1.viscosity / p.1.density) * waveNumber k ^ 4 *
        p.1.depth ^ 2 / 2 * (2 * θ) = d * (θ + 1) * (p.1.viscosity / p.1.density) *
          waveNumber k ^ 4 * p.1.depth ^ 2 := by
      have := rows.ratio.ne'
      field_simp
    nlinarith [mul_le_mul_of_nonneg_right this (by linarith [rows.ratio] : (0 : ℝ) ≤ 2 * θ)]
  obtain ⟨main, kin⟩ := kinetic_rows_of_curvature rows.ratio curve rows.main d0
    (div_pos μ ρ).le rows.supplied.main
  refine
    { length := hL
      ratio := rows.ratio
      penaltyWord := b0.le
      inside := rows.inside
      amplitude := rows.amplitude
      penalty := rows.penalty
      remoteWord := rows.remoteWord
      remote := rows.remote
      main := main
      kinetic := ?_
      supplied := rows.supplied
      elements := rows.elements
      normWord := rows.normWord
      norm := rows.norm
      element := rows.element
      tail := rows.tail }
  have fourth : waveNumber k ^ 4 = waveSquare k ^ 2 := by rw [← waveNumber_sq]; ring
  rw [fourth, waveNumber_sq] at kin
  have e : (4 * θ * (kRelax + r) + 2 * d * (1 + θ) * (p.1.viscosity / p.1.density) *
      waveSquare k ^ 2 * p.1.depth ^ 2) * p.1.density = 4 * θ * p.1.density * (kRelax + r) +
        2 * d * (θ + 1) * p.1.viscosity * waveSquare k ^ 2 * p.1.depth ^ 2 := by
    field_simp
    ring
  rw [← e]
  nlinarith [mul_le_mul_of_nonneg_right kin ρ.le]

/-- The element row gives the element word of `sharp_main_le`. -/
theorem SharpRowsKinetic.width_le
    (rows : SharpRowsKinetic p k N L C T a b lam kRelax astar c2 r d θ δ₁ S₁ e2 K D Tw J Cw s kJet
      kLift kSurface kSmall κ g) : width N L ^ 2 / 6 ≤ c2 := by
  have n : (0 : ℝ) < N := by exact_mod_cast rows.elements
  rw [width, div_pow, div_div, div_le_iff₀ (by positivity)]
  linarith [rows.element]

/-- **The kinetic main bound of a slice from a relaxation.** The layer rows, the far moment of
the profile and a relaxation on `[0, L]` give the main bound of share `d (1 + θ)` and
coefficient `K` at every slice. -/
theorem kinetic_mainBound_of_relaxation {γ : ℝ → ℝ}
    (rows : KineticLayerRows p k L T a b kRelax r d θ δ₁ S₁ e2 K D Tw J Cw s kJet kLift kSurface
      kSmall κ g)
    (far : ∀ X, L ≤ X → ∫ x in L..X, x * γ x ^ 2 ≤ T)
    (relax : ∀ f : LayerProfile L, |a * shearPair γ L f.value f.value| ≤
      b * phaseNorm L f.slope + kRelax * phaseNorm L f.value)
    {f : L2} (slice : SharpSlice p f γ δ₁ S₁) :
    MainBound p k f (d * (1 + θ)) K := by
  obtain ⟨G, δ, S, ae, layer, below, scaled, shape⟩ := slice
  have depth := p.2.depth
  have hL := rows.length
  have inside : δ * L ≤ p.1.depth :=
    (mul_le_mul_of_nonneg_right below hL.le).trans rows.inside
  have bottom : L ≤ p.1.depth / δ := by rw [le_div_iff₀ layer]; linarith
  have amplitude : |windWave k * S| * δ ≤ a := by
    rw [abs_mul, mul_assoc]
    calc |windWave k| * (|S| * δ) ≤ |windWave k| * (|S₁| * δ₁) :=
          mul_le_mul_of_nonneg_left scaled (abs_nonneg _)
      _ = |windWave k * S₁| * δ₁ := by rw [abs_mul, mul_assoc]
      _ ≤ a := rows.amplitude
  have penalty : b * δ ^ 2 ≤ d * kinematic p := by
    have square : δ ^ 2 ≤ δ₁ ^ 2 := pow_le_pow_left₀ layer.le below 2
    have row : b * δ₁ ^ 2 ≤ d * kinematic p := by
      unfold kinematic
      rw [mul_div_assoc', le_div_iff₀ p.2.density]
      linarith [rows.penalty]
    exact (mul_le_mul_of_nonneg_left square rows.penaltyWord).trans row
  have tailWord : 0 ≤ T := by simpa using far L le_rfl
  have remote : windWave k ^ 2 * p.1.depth ^ 2 *
      ∫ s in (0 : ℝ)..(1 - δ / p.1.depth * L), (1 - s) * G s ^ 2 ≤ r ^ 2 := by
    refine (remote_of_shape depth layer hL.le inside shape (far _ bottom)).trans ?_
    have amplitudes : S ^ 2 * δ ^ 2 ≤ S₁ ^ 2 * δ₁ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) scaled 2
      rw [mul_pow, mul_pow, sq_abs, sq_abs] at this
      exact this
    have larger : windWave k ^ 2 * S ^ 2 * δ ^ 2 * T ≤ windWave k ^ 2 * S₁ ^ 2 * δ₁ ^ 2 * T := by
      have := mul_le_mul_of_nonneg_left amplitudes (sq_nonneg (windWave k))
      nlinarith [mul_le_mul_of_nonneg_right this tailWord]
    exact larger.trans rows.remote
  exact mainBound_of_relaxation_kinetic p k ae rows.ratio layer hL inside
    (fun x hx => shape x ⟨hx.1, hx.2.trans bottom⟩) remote rows.remoteWord amplitude penalty
    rows.penaltyWord relax rows.main rows.kinetic

/-- **The kinetic cell from a relaxation.** The layer rows, the far moment, a relaxation on
`[0, L]` and a slice at almost every time of the cell, with the kernel and surface premises of
`supplied_cellPort_of_checks`, give the checked cell of share `d (1 + θ) + e2` at the rate word
`κ` and growth word `g`. -/
theorem kinetic_cellPort_of_relaxation {t0 t1 : ℝ} {γ : ℝ → ℝ} {c : ℝ → DriftCoefficients}
    (duration : t1 - t0 = D)
    (rows : KineticLayerRows p k L T a b kRelax r d θ δ₁ S₁ e2 K D Tw J Cw s kJet kLift kSurface
      kSmall κ g)
    (far : ∀ X, L ≤ X → ∫ x in L..X, x * γ x ^ 2 ≤ T)
    (relax : ∀ f : LayerProfile L, |a * shearPair γ L f.value f.value| ≤
      b * phaseNorm L f.slope + kRelax * phaseNorm L f.value)
    (slices : ∀ᵐ t ∂timeMeasure t0 t1, SharpSlice p (shear (c t)) γ δ₁ S₁)
    (jetWord : ∀ᵐ t ∂timeMeasure t0 t1, ‖jetKernel p k (jet (c t))‖ ≤ J)
    (liftWord : ∀ᵐ t ∂timeMeasure t0 t1, liftNorm p k (lift (c t)) ≤ Cw)
    (surfaceWord : ∀ᵐ t ∂timeMeasure t0 t1, |surface (c t)| ≤ s) :
    CellPort p k c t0 t1 (d * (1 + θ) + e2) κ g :=
  supplied_cellPort_of_checks p k duration rows.supplied
    (by
      filter_upwards [slices] with t slice
      exact kinetic_mainBound_of_relaxation p k rows far relax slice)
    jetWord liftWord surfaceWord

/-- **The sharp kinetic main bound of a slice.** The kinetic rows, the profile premises and an
accepted certificate of the pencil box give the main bound of share `d (1 + θ)` and
coefficient `K` at every slice. -/
theorem sharp_mainBound_of_rows_kinetic {γ : ℝ → ℝ}
    (rows : SharpRowsKinetic p k N L C T a b lam kRelax astar c2 r d θ δ₁ S₁ e2 K D Tw J Cw s kJet
      kLift kSurface kSmall κ g)
    (profile : SharpProfile γ L C T) (cert : Certificate)
    (hbox : cert.Encloses ((lam : ℂ) • massMatrix N L -
      ((a : ℂ) • shearMatrix γ N L - (b : ℂ) • stiffnessMatrix N L)))
    (hcheck : cert.Checks (N + 1)) {f : L2} (slice : SharpSlice p f γ δ₁ S₁) :
    MainBound p k f (d * (1 + θ)) K :=
  kinetic_mainBound_of_relaxation p k rows.toKineticLayerRows profile.far
    (scalar_relaxation_of_certificate (rows.elements) rows.length profile.continuous profile.near
      rows.normWord rows.norm (rows.width_le p k) cert hbox hcheck rows.tail) slice

/-- **The sharp kinetic cell.** `sharp_cellPort_of_checks` with the kinetic rows. -/
theorem sharp_cellPort_of_checks_kinetic {t0 t1 : ℝ} {γ : ℝ → ℝ} {c : ℝ → DriftCoefficients}
    (duration : t1 - t0 = D)
    (rows : SharpRowsKinetic p k N L C T a b lam kRelax astar c2 r d θ δ₁ S₁ e2 K D Tw J Cw s kJet
      kLift kSurface kSmall κ g)
    (profile : SharpProfile γ L C T) (cert : Certificate)
    (hbox : cert.Encloses ((lam : ℂ) • massMatrix N L -
      ((a : ℂ) • shearMatrix γ N L - (b : ℂ) • stiffnessMatrix N L)))
    (hcheck : cert.Checks (N + 1))
    (slices : ∀ᵐ t ∂timeMeasure t0 t1, SharpSlice p (shear (c t)) γ δ₁ S₁)
    (jetWord : ∀ᵐ t ∂timeMeasure t0 t1, ‖jetKernel p k (jet (c t))‖ ≤ J)
    (liftWord : ∀ᵐ t ∂timeMeasure t0 t1, liftNorm p k (lift (c t)) ≤ Cw)
    (surfaceWord : ∀ᵐ t ∂timeMeasure t0 t1, |surface (c t)| ≤ s) :
    CellPort p k c t0 t1 (d * (1 + θ) + e2) κ g :=
  supplied_cellPort_of_checks p k duration rows.supplied
    (by
      filter_upwards [slices] with t slice
      exact sharp_mainBound_of_rows_kinetic p k rows profile cert hbox hcheck slice)
    jetWord liftWord surfaceWord

end Cell

end

end Navier.Semantics.DriftSharpKinetic

/-! Axiom pins. -/

/-- info: 'Navier.Semantics.DriftSharpKinetic.kinetic_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpKinetic.kinetic_le

/-- info: 'Navier.Semantics.DriftSharpKinetic.kinetic_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpKinetic.kinetic_gain

/-- info: 'Navier.Semantics.DriftSharpKinetic.sharp_main_le_kinetic_of_relaxation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpKinetic.sharp_main_le_kinetic_of_relaxation

/-- info: 'Navier.Semantics.DriftSharpKinetic.sharp_main_le_kinetic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpKinetic.sharp_main_le_kinetic

/-- info: 'Navier.Semantics.DriftSharpKinetic.sharp_main_le_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpKinetic.sharp_main_le_max

/-- info: 'Navier.Semantics.DriftSharpKinetic.mainBound_of_sharp_kinetic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpKinetic.mainBound_of_sharp_kinetic

/-- info: 'Navier.Semantics.DriftSharpKinetic.sharpRowsKinetic_of_sharpRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpKinetic.sharpRowsKinetic_of_sharpRows

/-- info: 'Navier.Semantics.DriftSharpKinetic.kinetic_cellPort_of_relaxation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpKinetic.kinetic_cellPort_of_relaxation

/-- info: 'Navier.Semantics.DriftSharpKinetic.sharp_cellPort_of_checks_kinetic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpKinetic.sharp_cellPort_of_checks_kinetic
