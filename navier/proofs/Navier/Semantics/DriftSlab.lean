import Navier.Semantics.ErfcShape

/-! The no-slip slab profile of the laminar step and its sharp bound.


Layer variable `x = y / δ`, `y` the depth below the surface, `R = h / δ`. The shear of the step
with a no-slip bed solves the heat equation with `G = S` at the surface and `∂_y G = 0` at the
bed; its image series is `G / S = ∑_{n ≥ 0} (-1)^n (erfc (n R + x / 2) + erfc ((n + 1) R - x / 2))`
(`slabImage`, `slabShape`). Regrouped, the partial sums are
`erfc (x / 2) + ∑_{n < N} (-1)^n b_n - (-1)^N erfc (N R + x / 2)` with the brackets
`b_n = erfc ((n + 1) R - x / 2) - erfc ((n + 1) R + x / 2)`; for `R > 0`, `x ≥ 0` the brackets
decrease (the window of `exp (-s²)` moves right) to `0`, so the alternating sum lies in
`[0, b_0]`: `0 ≤ G / S - erfc (x / 2) ≤ erfc (R - x / 2)` for every `R > 0` (`slab_bracket`).
Exact self-similarity down to the bed is false; `SharpSliceSlab` keeps the two-sided statement
`|G (1 - δ x / h) - S γ (x)| ≤ |S| erfc (h / δ - x / 2)` on `[0, h / δ]`, `γ = erfc (· / 2)`.

Main bound. Split `G = G₁ + G₂` with `G₁ (s) = S γ (h (1 - s) / δ)` exactly self-similar over the
whole depth. `G₁` takes the landed sharp bound with the remote word `r / 2`: its remote
functional is `α² S² δ² ∫_16^(h / δ) x γ² ≤ α² S² δ² exp (-128) / (64 π)` (E12). `G₂` takes the
whole-depth Young bound with `r / 2`: `|G₂| ≤ |S| erfc (R / 2) ≤ |S| exp (-R² / 4)` on the
depth, so `α² h² ∫_0^1 (1 - s) G₂² ≤ α² δ² S² R² exp (-R² / 2) ≤ α² δ² S² 256 exp (-128)` for
`R ≥ 16`, which the window row `16 δ₁ ≤ h` gives. Both are below `r² / 4` once
`1024 exp (-128) ≤ T` and `α² S₁² δ₁² T ≤ r²`; the kernel's `T = 2^-128 / (64 π_lo)` exceeds
`1024 exp (-128)` by a factor above `10^12`. So the same rows give the same `MainBound`
(`sharp_mainBound_of_rows_slab`): `2 (k + r / 2) + 2 (r / 2) = 2 (k + r)`. -/

namespace Navier.Semantics.DriftSlab

open Real Set Filter MeasureTheory Finset
open scoped Topology
open FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceModeStateSpace FreeSurfaceModeTraction FreeSurfaceModeCrosswind
open DriftLoad DriftShearNative DriftShearForm DriftPort DriftRows DriftRelaxation DriftGalerkin
open DefiniteCertificate DriftSharp DriftSharpNative DriftSharpPort Erfc ErfcShape
open FreeSurfaceHilbertTimeRegularization (timeMeasure)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The image series -/

/-- The image bracket `b_n = erfc ((n + 1) R - x / 2) - erfc ((n + 1) R + x / 2)`. -/
def imageBracket (R x : ℝ) (n : ℕ) : ℝ :=
  erfc ((n + 1) * R - x / 2) - erfc ((n + 1) * R + x / 2)

/-- The partial sums of the image series of the slab shear over `S`,
`∑_{n < N} (-1)^n (erfc (n R + x / 2) + erfc ((n + 1) R - x / 2))`. -/
def slabImage (R x : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ range N, (-1) ^ n * (erfc (n * R + x / 2) + erfc ((n + 1) * R - x / 2))

/-- The slab shape `G / S` at `R = h / δ` and layer depth `x`: the sum of the image series. -/
def slabShape (R x : ℝ) : ℝ := limUnder atTop (slabImage R x)

/-- The regrouped partial sums. -/
theorem slabImage_eq (R x : ℝ) (N : ℕ) :
    slabImage R x N = shape x + ∑ n ∈ range N, (-1) ^ n * imageBracket R x n -
      (-1) ^ N * erfc (N * R + x / 2) := by
  induction N with
  | zero => simp [slabImage, shape]
  | succ N ih =>
    rw [slabImage, sum_range_succ, ← slabImage, ih, sum_range_succ, imageBracket]
    push_cast
    rw [pow_succ]
    ring

/-- The brackets decrease for `R, x ≥ 0`: `t ↦ erfc (t - x / 2) - erfc (t + x / 2)` has
derivative `-(2 / √π) (exp (-(t - x / 2)²) - exp (-(t + x / 2)²)) ≤ 0` for `t ≥ 0`. -/
theorem imageBracket_antitone {R x : ℝ} (hR : 0 ≤ R) (hx : 0 ≤ x) :
    Antitone (imageBracket R x) := by
  have hd : ∀ t, HasDerivAt (fun t => -(erfc (t - x / 2) - erfc (t + x / 2)))
      (2 / Real.sqrt π * (exp (-(t - x / 2) ^ 2) - exp (-(t + x / 2) ^ 2))) t := by
    intro t
    have := (((hasDerivAt_erfc (t - x / 2)).comp t ((hasDerivAt_id' t).sub_const (x / 2))).sub
      ((hasDerivAt_erfc (t + x / 2)).comp t ((hasDerivAt_id' t).add_const (x / 2)))).neg
    refine this.congr_deriv ?_
    ring
  have grows {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      erfc (b - x / 2) - erfc (b + x / 2) ≤ erfc (a - x / 2) - erfc (a + x / 2) := by
    have := grows_of_deriv_Ici hd (a := a) (fun t ht => by
      have : (t - x / 2) ^ 2 ≤ (t + x / 2) ^ 2 := by nlinarith
      have := exp_le_exp.mpr (neg_le_neg this)
      have : 0 ≤ 2 / Real.sqrt π := by positivity
      nlinarith) hab
    linarith
  refine antitone_nat_of_succ_le fun n => ?_
  unfold imageBracket
  push_cast
  exact grows (by positivity) (by nlinarith)

/-- The brackets tend to `0` for `R > 0`. -/
theorem imageBracket_tendsto {R : ℝ} (hR : 0 < R) (x : ℝ) :
    Tendsto (imageBracket R x) atTop (𝓝 0) := by
  have far (c : ℝ) : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * R + c) atTop atTop :=
    tendsto_atTop_add_const_right _ c
      ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const hR)
  have := (tendsto_erfc.comp (far (-(x / 2)))).sub (tendsto_erfc.comp (far (x / 2)))
  rw [sub_zero] at this
  refine this.congr fun n => ?_
  simp only [Function.comp, imageBracket, sub_eq_add_neg]

/-- **The image series converges**, to `erfc (x / 2) + l` with `0 ≤ l ≤ b_0`. -/
theorem slabImage_tendsto {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) :
    ∃ l, Tendsto (slabImage R x) atTop (𝓝 (shape x + l)) ∧ 0 ≤ l ∧ l ≤ imageBracket R x 0 := by
  have anti := imageBracket_antitone hR.le hx
  obtain ⟨l, hl⟩ := anti.tendsto_alternating_series_of_tendsto_zero (imageBracket_tendsto hR x)
  have edge : Tendsto (fun N : ℕ => (-1) ^ N * erfc (N * R + x / 2)) atTop (𝓝 0) := by
    have base : Tendsto (fun N : ℕ => erfc (N * R + x / 2)) atTop (𝓝 0) :=
      tendsto_erfc.comp (tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop.atTop_mul_const hR))
    rw [tendsto_zero_iff_norm_tendsto_zero] at base ⊢
    refine base.congr fun N => ?_
    simp [norm_mul]
  refine ⟨l, ?_, by simpa using anti.alternating_series_le_tendsto hl 0,
    by simpa using anti.tendsto_le_alternating_series hl 0⟩
  have := (hl.const_add (shape x)).sub edge
  rw [sub_zero] at this
  refine this.congr fun N => ?_
  rw [slabImage_eq]

/-- **The slab bracket.** For `R > 0` and `x ≥ 0`,
`0 ≤ slabShape R x - erfc (x / 2) ≤ erfc (R - x / 2)`. -/
theorem slab_bracket {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) :
    0 ≤ slabShape R x - shape x ∧ slabShape R x - shape x ≤ erfc (R - x / 2) := by
  obtain ⟨l, hl, low, high⟩ := slabImage_tendsto hR hx
  have same : slabShape R x = shape x + l := tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_, hl⟩) hl
  rw [same, add_sub_cancel_left]
  refine ⟨low, high.trans ?_⟩
  unfold imageBracket
  have := erfc_nonneg (R + x / 2)
  simp only [Nat.cast_zero, zero_add, one_mul]
  linarith

/-! ### The slab slice -/

/-- The slab shear at native depth `s` (`0` at the bed) of the step of depth `h`, layer scale
`δ` and surface shear `S`: `G (s) = S Φ (h / δ, h (1 - s) / δ)`, `Φ = slabShape`. -/
def slabShear (h δ S s : ℝ) : ℝ := S * slabShape (h / δ) (h * (1 - s) / δ)

/-- One time of a sharp cell on the slab: the shear class `g` is almost everywhere a function
`G` within the slab bracket of the step shape over the whole depth,
`|G (1 - δ x / h) - S γ (x)| ≤ |S| erfc (h / δ - x / 2)` on `[0, h / δ]`, `γ = erfc (· / 2)`, at a
layer scale `0 < δ ≤ δ₁` and amplitude `|S| δ ≤ |S₁| δ₁` of the right endpoint. -/
def SharpSliceSlab (p : Point) (g : L2) (δ₁ S₁ : ℝ) : Prop :=
  ∃ (G : ℝ → ℝ) (δ S : ℝ), (g : ℝ → ℝ) =ᵐ[unitMeasure] G ∧ 0 < δ ∧ δ ≤ δ₁ ∧
    |S| * δ ≤ |S₁| * δ₁ ∧ ∀ x ∈ Icc 0 (p.1.depth / δ),
      |G (1 - δ / p.1.depth * x) - S * shape x| ≤ |S| * erfc (p.1.depth / δ - x / 2)

/-- **The slab profile is a slab slice.** -/
theorem sharpSliceSlab_of_slab {p : Point} {g : L2} {δ δ₁ S S₁ : ℝ}
    (ae : (g : ℝ → ℝ) =ᵐ[unitMeasure] slabShear p.1.depth δ S) (layer : 0 < δ) (below : δ ≤ δ₁)
    (scaled : |S| * δ ≤ |S₁| * δ₁) : SharpSliceSlab p g δ₁ S₁ := by
  refine ⟨_, δ, S, ae, layer, below, scaled, fun x hx => ?_⟩
  have depth := p.2.depth
  have point : p.1.depth * (1 - (1 - δ / p.1.depth * x)) / δ = x := by
    field_simp
    ring
  unfold slabShear
  rw [point, ← mul_sub, abs_mul]
  obtain ⟨low, high⟩ := slab_bracket (div_pos depth layer) hx.1
  rw [abs_of_nonneg low]
  exact mul_le_mul_of_nonneg_left high (abs_nonneg S)

/-! ### The whole-depth remote bound -/

private theorem slope_cont (P : Profile) : ContinuousOn P.slope (Icc 0 1) := by
  simpa only [Set.uIcc_of_le zero_le_one] using P.slope_ac.continuousOn

private theorem value_cont (P : Profile) : ContinuousOn P.value (Icc 0 1) := by
  simpa only [Set.uIcc_of_le zero_le_one] using P.value_ac.continuousOn

private theorem young {G c f0 f1 d0 d1 : ℝ} (positive : 0 < c) :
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

/-- The integrand of the production in coordinates. -/
private theorem integrand_eq (P : Fin 2 → Profile) (g : ℝ → ℝ) :
    (fun s => g s * inner ℝ (phaseTurn (slopeAt P s)) (tailAt P s)) =
      fun s => g s * ((P 1).slope s * ((P 0).top - (P 0).value s) -
        (P 0).slope s * ((P 1).top - (P 1).value s)) := by
  funext s
  rw [turn_inner]
  rfl

private theorem bracket_cont (P : Fin 2 → Profile) :
    ContinuousOn (fun s => (P 1).slope s * ((P 0).top - (P 0).value s) -
      (P 0).slope s * ((P 1).top - (P 1).value s)) (uIcc 0 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  exact ((slope_cont (P 1)).mul (continuousOn_const.sub (value_cont (P 0)))).sub
    ((slope_cont (P 0)).mul (continuousOn_const.sub (value_cont (P 1))))

/-- The production is linear in the shear. -/
theorem nativeShear_add {ρ α q : ℝ} {g₁ g₂ : ℝ → ℝ} (P : Fin 2 → Profile)
    (h₁ : IntervalIntegrable g₁ volume 0 1) (h₂ : IntervalIntegrable g₂ volume 0 1) :
    nativeShear ρ α q (fun s => g₁ s + g₂ s) P =
      nativeShear ρ α q g₁ P + nativeShear ρ α q g₂ P := by
  unfold nativeShear
  rw [integrand_eq, integrand_eq, integrand_eq, ← mul_add,
    ← intervalIntegral.integral_add (h₁.mul_continuousOn (bracket_cont P))
      (h₂.mul_continuousOn (bracket_cont P))]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  ring

/-- **The whole-depth remote bound.** For an integrable shear `g` with
`α² h² ∫_0^1 (1 - s) g² ≤ r²`, `r > 0`, the production on two phases is at most `2 r` times
their kinetic energy (Young with weight `r / (2 |α| h)` and `(φ (1) - φ (s))² ≤ (1 - s) ‖φ'‖²`). -/
theorem remote_shear_le {ρ α q h r : ℝ} {g : ℝ → ℝ} (P : Fin 2 → Profile) (depth : 0 < h)
    (wave : 0 < q) (density : 0 < ρ) (hg : IntervalIntegrable g volume 0 1)
    (hint : IntervalIntegrable (fun s => (1 - s) * g s ^ 2) volume 0 1)
    (remote : α ^ 2 * h ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * g s ^ 2 ≤ r ^ 2) (hr : 0 < r) :
    |nativeShear ρ α q g P| ≤ 2 * r * ∑ i, nativeKinetic ρ q h (P i) := by
  set Q := ‖(P 0).slopeL2‖ ^ 2 + ‖(P 1).slopeL2‖ ^ 2 with hQ
  have Q0 : 0 ≤ Q := by positivity
  have kinetic : ρ * r / (q ^ 2 * h) * Q ≤ 2 * r * ∑ i, nativeKinetic ρ q h (P i) := by
    simp only [nativeKinetic, Fin.sum_univ_two]
    have v0 := sq_nonneg ‖(P 0).valueL2‖
    have v1 := sq_nonneg ‖(P 1).valueL2‖
    have e : 2 * r * (ρ / 2 * (h * ‖(P 0).valueL2‖ ^ 2 + ‖(P 0).slopeL2‖ ^ 2 / (q ^ 2 * h)) +
        ρ / 2 * (h * ‖(P 1).valueL2‖ ^ 2 + ‖(P 1).slopeL2‖ ^ 2 / (q ^ 2 * h))) =
        ρ * r / (q ^ 2 * h) * Q + r * ρ * h * (‖(P 0).valueL2‖ ^ 2 + ‖(P 1).valueL2‖ ^ 2) := by
      rw [hQ]
      field_simp
      ring
    rw [e]
    have : 0 ≤ r * ρ * h * (‖(P 0).valueL2‖ ^ 2 + ‖(P 1).valueL2‖ ^ 2) := by positivity
    linarith
  refine le_trans ?_ kinetic
  by_cases hα : α = 0
  · simp only [nativeShear, hα, mul_zero, zero_div, zero_mul, abs_zero]
    positivity
  have hpos : 0 < |α| := abs_pos.mpr hα
  set c := r / (2 * |α| * h) with hc
  have c0 : 0 < c := by positivity
  set Rm := r ^ 2 / (α ^ 2 * h ^ 2) with hRm
  have hR : ∫ s in (0 : ℝ)..1, (1 - s) * g s ^ 2 ≤ Rm := by
    rw [hRm, le_div_iff₀ (by positivity)]
    linarith [mul_comm (α ^ 2 * h ^ 2) (∫ s in (0 : ℝ)..1, (1 - s) * g s ^ 2)]
  have slopes : ContinuousOn (fun s => (P 0).slope s ^ 2 + (P 1).slope s ^ 2) (Icc 0 1) :=
    ((slope_cont (P 0)).pow 2).add ((slope_cont (P 1)).pow 2)
  have Sint : IntervalIntegrable (fun s => (P 0).slope s ^ 2 + (P 1).slope s ^ 2) volume 0 1 :=
    slopes.intervalIntegrable_of_Icc zero_le_one
  have Wint := hg.mul_continuousOn (bracket_cont P)
  have point : ∀ s ∈ Icc (0 : ℝ) 1, |g s * ((P 1).slope s * ((P 0).top - (P 0).value s) -
      (P 0).slope s * ((P 1).top - (P 1).value s))| ≤
      c * ((P 0).slope s ^ 2 + (P 1).slope s ^ 2) + Q / (4 * c) * ((1 - s) * g s ^ 2) := by
    intro s hs
    refine (young c0).trans ?_
    have t0 := tail_sq_le_norm (P 0) hs
    have t1 := tail_sq_le_norm (P 1) hs
    have bound : g s ^ 2 * (((P 0).top - (P 0).value s) ^ 2 + ((P 1).top - (P 1).value s) ^ 2) ≤
        g s ^ 2 * ((1 - s) * Q) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [hQ]; linarith
    have h4 : 0 < 4 * c := by positivity
    have : g s ^ 2 * (((P 0).top - (P 0).value s) ^ 2 + ((P 1).top - (P 1).value s) ^ 2) /
        (4 * c) ≤ Q / (4 * c) * ((1 - s) * g s ^ 2) := by
      rw [div_le_iff₀ h4, div_mul_eq_mul_div, div_mul_cancel₀ _ h4.ne']
      nlinarith
    linarith
  have total := intervalIntegral.integral_mono_on zero_le_one Wint.abs
    ((Sint.const_mul c).add (hint.const_mul _)) point
  rw [intervalIntegral.integral_add (Sint.const_mul c) (hint.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at total
  have Sle : ∫ s in (0 : ℝ)..1, (P 0).slope s ^ 2 + (P 1).slope s ^ 2 = Q := by
    rw [intervalIntegral.integral_add
      (((slope_cont (P 0)).pow 2).intervalIntegrable_of_Icc zero_le_one)
      (((slope_cont (P 1)).pow 2).intervalIntegrable_of_Icc zero_le_one), hQ,
      FreeSurfacePhysical.slopeL2_sq, FreeSurfacePhysical.slopeL2_sq]
  rw [Sle] at total
  have hcR : Q / (4 * c) * (∫ s in (0 : ℝ)..1, (1 - s) * g s ^ 2) ≤ Q / (4 * c) * Rm :=
    mul_le_mul_of_nonneg_left hR (by positivity)
  have bound : |∫ s in (0 : ℝ)..1, g s * ((P 1).slope s * ((P 0).top - (P 0).value s) -
      (P 0).slope s * ((P 1).top - (P 1).value s))| ≤ (c + Rm / (4 * c)) * Q := by
    calc _ ≤ ∫ s in (0 : ℝ)..1, |g s * ((P 1).slope s * ((P 0).top - (P 0).value s) -
          (P 0).slope s * ((P 1).top - (P 1).value s))| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ c * Q + Q / (4 * c) * Rm := by linarith
      _ = (c + Rm / (4 * c)) * Q := by ring
  have value : ρ * |α| / q ^ 2 * ((c + Rm / (4 * c)) * Q) = ρ * r / (q ^ 2 * h) * Q := by
    rw [hc, hRm, ← sq_abs α]
    field_simp
    ring
  unfold nativeShear
  rw [integrand_eq, abs_mul, abs_div, abs_mul, abs_of_pos density,
    abs_of_pos (by positivity : (0 : ℝ) < q ^ 2), ← value]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

/-! ### The sharp main bound on the slab -/

/-- `R² exp (-R² / 2) ≤ 256 exp (-128)` for `R ≥ 16`: with `R² / 2 = 128 + w`,
`(128 + w) exp (-w) ≤ 128` from `exp w ≥ 1 + w`. -/
theorem slab_decay {R : ℝ} (hR : 16 ≤ R) : R ^ 2 * exp (-R ^ 2 / 2) ≤ 256 * exp (-128) := by
  set w := R ^ 2 / 2 - 128 with hw
  have w0 : 0 ≤ w := by nlinarith
  have e : R ^ 2 * exp (-R ^ 2 / 2) = 2 * ((128 + w) * exp (-w)) * exp (-128) := by
    rw [mul_assoc, mul_assoc, ← exp_add, hw]
    ring_nf
  have grow := add_one_le_exp w
  have key : (128 + w) * exp (-w) ≤ 128 := by
    have : 128 + w ≤ 128 * exp w := by nlinarith
    calc (128 + w) * exp (-w) ≤ 128 * exp w * exp (-w) :=
          mul_le_mul_of_nonneg_right this (exp_pos _).le
      _ = 128 := by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  rw [e]
  have := exp_pos (-128 : ℝ)
  nlinarith

/-- The kernel's tail word `2^-128 / (64 π_lo)` is at least `1024 exp (-128)` for
`0 < π_lo ≤ π`: `exp 128 ≥ 2.7^128 ≥ 2^146`. -/
theorem tail_word_ge {πlo : ℝ} (hpos : 0 < πlo) (hle : πlo ≤ π) :
    1024 * exp (-128) ≤ (2 ^ 128 : ℝ)⁻¹ / (64 * πlo) := by
  have e1 : (2.7 : ℝ) ≤ exp 1 := by
    have := Real.exp_one_gt_d9
    norm_num at this ⊢
    linarith
  have e128 : (2.7 : ℝ) ^ 128 ≤ exp 128 := by
    calc (2.7 : ℝ) ^ 128 ≤ exp 1 ^ 128 := pow_le_pow_left₀ (by norm_num) e1 128
      _ = exp 128 := by rw [← exp_nat_mul]; norm_num
  have small : exp (-128) ≤ ((2.7 : ℝ) ^ 128)⁻¹ := by
    rw [exp_neg]
    exact inv_anti₀ (by positivity) e128
  have four : πlo ≤ 4 := hle.trans pi_le_four
  have lower : (2 ^ 128 : ℝ)⁻¹ / 256 ≤ (2 ^ 128 : ℝ)⁻¹ / (64 * πlo) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have numeric : 1024 * ((2.7 : ℝ) ^ 128)⁻¹ ≤ (2 ^ 128 : ℝ)⁻¹ / 256 := by norm_num
  linarith

/-- The basis tail word `T = 2^-128 / (64 π_lo)` is a slab tail word under the basis rows and
the pi words. -/
theorem tailConstant_slab {b : DriftSharpMeaning.SharpBasis}
    (basis : DriftSharpMeaning.SharpBasisRows b) (pi : b.piLower ≤ π ∧ π ≤ b.piUpper) :
    1024 * exp (-128) ≤ b.tailConstant :=
  tail_word_ge basis.piLowerWord pi.1

private theorem unit_interval {f : ℝ → ℝ} (hf : Integrable f unitMeasure) :
    IntervalIntegrable f volume 0 1 := by
  have h : IntegrableOn f (Icc 0 1) volume := hf
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (h.mono_set Ioc_subset_Icc_self)

section Main

variable (p : Point) (k : Frequency)

/-- **The sharp main bound of a slab slice.** The rows of `SharpRows` on `[0, 16]`, the near
moment and continuity of `γ = erfc (· / 2)` (`SharpProfile`), a tail word
`T ≥ 1024 exp (-128)` and an accepted certificate of the pencil box give the main bound of
share `d (1 + θ)` and coefficient `K` at every slab slice: the same rows as the exactly
self-similar slice. -/
theorem sharp_mainBound_of_rows_slab {N : ℕ}
    {C T a b lam kRelax astar c2 r d θ δ₁ S₁ kCurve e2 K D Tw J Cw s kJet kLift kSurface kSmall
      κ g : ℝ}
    (rows : SharpRows p k N 16 C T a b lam kRelax astar c2 r d θ δ₁ S₁ kCurve e2 K D Tw J Cw s
      kJet kLift kSurface kSmall κ g)
    (profile : SharpProfile shape 16 C T) (word : 1024 * exp (-128) ≤ T) (cert : Certificate)
    (hbox : cert.Encloses ((lam : ℂ) • massMatrix N 16 -
      ((a : ℂ) • shearMatrix shape N 16 - (b : ℂ) • stiffnessMatrix N 16)))
    (hcheck : cert.Checks (N + 1)) {f : L2} (slice : SharpSliceSlab p f δ₁ S₁) :
    MainBound p k f (d * (1 + θ)) K := by
  obtain ⟨G, δ, S, ae, layer, below, scaled, near⟩ := slice
  have depth := p.2.depth
  set h := p.1.depth with hh
  have c2pos : 0 < c2 := by
    have n : (0 : ℝ) < N := by exact_mod_cast rows.elements
    nlinarith [rows.element]
  have b0 : 0 < b := lt_of_le_of_lt (mul_nonneg rows.normWord.le c2pos.le) rows.tail.gap
  have inside : δ * 16 ≤ h :=
    (mul_le_mul_of_nonneg_right below (by norm_num)).trans rows.inside
  have R16 : 16 ≤ h / δ := by rw [le_div_iff₀ layer]; linarith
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
    exact (mul_le_mul_of_nonneg_left square b0.le).trans row
  have amplitudes : S ^ 2 * δ ^ 2 ≤ S₁ ^ 2 * δ₁ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) scaled 2
    rw [mul_pow, mul_pow, sq_abs, sq_abs] at this
    exact this
  -- both remote functionals are below `(r / 2)²`
  have quarter : windWave k ^ 2 * S ^ 2 * δ ^ 2 * (256 * exp (-128)) ≤ (r / 2) ^ 2 := by
    have T0 : 0 ≤ 256 * exp (-128) := by positivity
    have l1 : windWave k ^ 2 * S ^ 2 * δ ^ 2 ≤ windWave k ^ 2 * S₁ ^ 2 * δ₁ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left amplitudes (sq_nonneg (windWave k))]
    have l2 := mul_le_mul_of_nonneg_right l1 T0
    have l3 : windWave k ^ 2 * S₁ ^ 2 * δ₁ ^ 2 * (256 * exp (-128)) ≤
        windWave k ^ 2 * S₁ ^ 2 * δ₁ ^ 2 * T / 4 := by
      have := mul_le_mul_of_nonneg_left word
        (by positivity : (0 : ℝ) ≤ windWave k ^ 2 * S₁ ^ 2 * δ₁ ^ 2)
      linarith
    have l4 := rows.remote
    nlinarith
  -- the self-similar part
  set G₁ : ℝ → ℝ := fun s => S * shape (h * (1 - s) / δ) with hG₁
  have shape₁ : ∀ x, G₁ (1 - δ / h * x) = S * shape x := by
    intro x
    simp only [hG₁]
    congr 2
    field_simp
    ring
  have cont₁ : Continuous G₁ := by
    simp only [hG₁]
    exact continuous_const.mul (continuous_shape.comp (by fun_prop))
  have int₁ : IntervalIntegrable G₁ volume 0 1 := cont₁.intervalIntegrable 0 1
  have remote₁ : windWave k ^ 2 * h ^ 2 *
      ∫ s in (0 : ℝ)..(1 - δ / h * 16), (1 - s) * G₁ s ^ 2 ≤ (r / 2) ^ 2 := by
    refine (remote_of_shape depth layer (by norm_num) inside (fun x _ => shape₁ x)
      (far_le R16)).trans ?_
    have : exp (-128) / (64 * π) ≤ 256 * exp (-128) := by
      rw [div_le_iff₀ (by positivity)]
      have := exp_pos (-128 : ℝ)
      nlinarith [pi_gt_three]
    nlinarith [mul_le_mul_of_nonneg_left this
      (by positivity : (0 : ℝ) ≤ windWave k ^ 2 * S ^ 2 * δ ^ 2)]
  -- the image part
  have hG : IntervalIntegrable G volume 0 1 :=
    unit_interval (((Lp.memLp f).integrable one_le_two).congr ae)
  have square : IntervalIntegrable (fun s => G s ^ 2) volume 0 1 := by
    refine unit_interval ((Lp.memLp f).integrable_sq.congr ?_)
    filter_upwards [ae] with s hs
    rw [hs]
  set G₂ : ℝ → ℝ := fun s => G s - G₁ s with hG₂
  have int₂ : IntervalIntegrable G₂ volume 0 1 := hG.sub int₁
  have line : ContinuousOn (fun s : ℝ => 1 - s) (uIcc 0 1) := by fun_prop
  have int₂' : IntervalIntegrable (fun s => (1 - s) * G₂ s ^ 2) volume 0 1 := by
    have a1 := square.mul_continuousOn line
    have a2 := hG.mul_continuousOn ((line.mul cont₁.continuousOn).const_mul 2 :
      ContinuousOn (fun s => 2 * ((1 - s) * G₁ s)) (uIcc 0 1))
    have a3 : IntervalIntegrable (fun s => (1 - s) * G₁ s ^ 2) volume 0 1 :=
      (by fun_prop : Continuous fun s => (1 - s) * G₁ s ^ 2).intervalIntegrable 0 1
    refine ((a1.sub a2).add a3).congr fun s _ => ?_
    simp only [hG₂, Pi.mul_apply]
    ring
  have point₂ : ∀ s ∈ Icc (0 : ℝ) 1, |G₂ s| ≤ |S| * exp (-(h / δ) ^ 2 / 4) := by
    intro s hs
    set x := h * (1 - s) / δ with hx
    have x0 : 0 ≤ x := by
      have : 0 ≤ 1 - s := by linarith [hs.2]
      positivity
    have xR : x ≤ h / δ := by
      rw [hx, div_le_div_iff_of_pos_right layer]
      nlinarith [hs.1]
    have back : 1 - δ / h * x = s := by
      rw [hx]
      field_simp
      ring
    have b := near x ⟨x0, xR⟩
    rw [back, ← shape₁ x, back] at b
    have v0 : 0 ≤ h / δ - x / 2 := by linarith
    have mono : exp (-(h / δ - x / 2) ^ 2) ≤ exp (-(h / δ) ^ 2 / 4) := by
      apply exp_le_exp.mpr
      have : (h / δ) / 2 ≤ h / δ - x / 2 := by linarith
      nlinarith
    calc |G₂ s| = |G s - G₁ s| := rfl
      _ ≤ |S| * erfc (h / δ - x / 2) := b
      _ ≤ |S| * exp (-(h / δ) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left ((erfc_le_exp v0).trans mono) (abs_nonneg S)
  have remote₂ : windWave k ^ 2 * h ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * G₂ s ^ 2 ≤ (r / 2) ^ 2 := by
    have pointwise : ∀ s ∈ Icc (0 : ℝ) 1,
        (1 - s) * G₂ s ^ 2 ≤ S ^ 2 * exp (-(h / δ) ^ 2 / 2) := by
      intro s hs
      have b := point₂ s hs
      have sq : G₂ s ^ 2 ≤ (|S| * exp (-(h / δ) ^ 2 / 4)) ^ 2 := by
        rw [← sq_abs (G₂ s)]
        exact pow_le_pow_left₀ (abs_nonneg _) b 2
      have e : (|S| * exp (-(h / δ) ^ 2 / 4)) ^ 2 = S ^ 2 * exp (-(h / δ) ^ 2 / 2) := by
        rw [mul_pow, sq_abs, ← exp_nat_mul]
        congr 2
        push_cast
        ring
      rw [e] at sq
      have g0 := sq_nonneg (G₂ s)
      nlinarith [hs.1, hs.2]
    have bound := intervalIntegral.integral_mono_on zero_le_one int₂'
      (intervalIntegrable_const (c := S ^ 2 * exp (-(h / δ) ^ 2 / 2))) pointwise
    rw [intervalIntegral.integral_const, sub_zero, one_smul] at bound
    have decay := slab_decay R16
    have hδ : h ^ 2 = (h / δ) ^ 2 * δ ^ 2 := by field_simp
    have whole : windWave k ^ 2 * h ^ 2 * (S ^ 2 * exp (-(h / δ) ^ 2 / 2)) =
        windWave k ^ 2 * S ^ 2 * δ ^ 2 * ((h / δ) ^ 2 * exp (-(h / δ) ^ 2 / 2)) := by
      rw [hδ]
      ring
    calc windWave k ^ 2 * h ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * G₂ s ^ 2
        ≤ windWave k ^ 2 * h ^ 2 * (S ^ 2 * exp (-(h / δ) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left bound (by positivity)
      _ = windWave k ^ 2 * S ^ 2 * δ ^ 2 * ((h / δ) ^ 2 * exp (-(h / δ) ^ 2 / 2)) := whole
      _ ≤ windWave k ^ 2 * S ^ 2 * δ ^ 2 * (256 * exp (-128)) :=
          mul_le_mul_of_nonneg_left decay (by positivity)
      _ ≤ (r / 2) ^ 2 := quarter
  -- the production splits
  intro v
  unfold formShear
  rw [poloidalV_norm_sq, poloidalH_norm_sq, nativeShear_congr ae]
  have split : G = fun s => G₁ s + G₂ s := funext fun s => by simp only [hG₂]; ring
  have s0 : 1 - δ / h * 16 ∈ Icc (0 : ℝ) 1 := by
    refine ⟨?_, by have : 0 ≤ δ / h * 16 := by positivity
                   linarith⟩
    rw [div_mul_eq_mul_div, sub_nonneg, div_le_one depth]
    exact inside
  have moment₁ : IntervalIntegrable (fun s => (1 - s) * G₁ s ^ 2) volume 0 (1 - δ / h * 16) :=
    (by fun_prop : Continuous fun s => (1 - s) * G₁ s ^ 2).intervalIntegrable _ _
  have b1 := sharp_native_shear_le (phaseProfile p k v) depth (waveNumber_pos k) p.2.density
    p.2.viscosity rfl rows.ratio layer rows.elements (by norm_num : (0 : ℝ) < 16) inside
    (fun x _ => shape₁ x) continuous_shape.continuousOn profile.near int₁ moment₁ remote₁
    (half_pos rows.remoteWord) amplitude penalty rows.normWord rows.norm (rows.width_le p k)
    (pencilBound_of_certificate cert hbox hcheck) rows.tail
  have b2 := remote_shear_le (phaseProfile p k v) depth (waveNumber_pos k) p.2.density int₂ int₂'
    remote₂ (half_pos rows.remoteWord)
  have curve := curvature_le_of_check p k rows.ratio rows.curvature
  have kin :
      0 ≤ ∑ i, nativeKinetic p.1.density (waveNumber k) p.1.depth (phaseProfile p k v i) := by
    refine Finset.sum_nonneg fun i _ => ?_
    unfold nativeKinetic
    have := p.2.density
    have := waveNumber_pos k
    positivity
  rw [split, nativeShear_add _ int₁ int₂]
  have coeff : 2 * (kRelax + r / 2) + d * (1 + 1 / θ) * kinematic p * waveNumber k ^ 4 * h ^ 2 +
      2 * (r / 2) ≤ K := by
    have := rows.main
    linarith
  calc _ ≤ |nativeShear p.1.density (windWave k) (waveNumber k) G₁ (phaseProfile p k v)| +
        |nativeShear p.1.density (windWave k) (waveNumber k) G₂ (phaseProfile p k v)| :=
        abs_add_le _ _
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_right coeff kin
      unfold kinematic at this
      linarith [b1, b2]

/-- **The sharp cell on the slab.** As `sharp_cellPort_of_checks`, with slab slices on `[0, 16]`
and a tail word `T ≥ 1024 exp (-128)`. -/
theorem sharp_cellPort_of_checks_slab {t0 t1 : ℝ} {c : ℝ → DriftCoefficients} {N : ℕ}
    {C T a b lam kRelax astar c2 r d θ δ₁ S₁ kCurve e2 K D Tw J Cw s kJet kLift kSurface kSmall
      κ g : ℝ}
    (duration : t1 - t0 = D)
    (rows : SharpRows p k N 16 C T a b lam kRelax astar c2 r d θ δ₁ S₁ kCurve e2 K D Tw J Cw s
      kJet kLift kSurface kSmall κ g)
    (profile : SharpProfile shape 16 C T) (word : 1024 * exp (-128) ≤ T) (cert : Certificate)
    (hbox : cert.Encloses ((lam : ℂ) • massMatrix N 16 -
      ((a : ℂ) • shearMatrix shape N 16 - (b : ℂ) • stiffnessMatrix N 16)))
    (hcheck : cert.Checks (N + 1))
    (slices : ∀ᵐ t ∂timeMeasure t0 t1, SharpSliceSlab p (shear (c t)) δ₁ S₁)
    (jetWord : ∀ᵐ t ∂timeMeasure t0 t1, ‖jetKernel p k (jet (c t))‖ ≤ J)
    (liftWord : ∀ᵐ t ∂timeMeasure t0 t1, liftNorm p k (lift (c t)) ≤ Cw)
    (surfaceWord : ∀ᵐ t ∂timeMeasure t0 t1, |surface (c t)| ≤ s) :
    CellPort p k c t0 t1 (d * (1 + θ) + e2) κ g :=
  supplied_cellPort_of_checks p k duration rows.supplied
    (by
      filter_upwards [slices] with t slice
      exact sharp_mainBound_of_rows_slab p k rows profile word cert hbox hcheck slice)
    jetWord liftWord surfaceWord

end Main

end

end Navier.Semantics.DriftSlab

/-! Axiom pins. -/

/-- info: 'Navier.Semantics.DriftSlab.imageBracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlab.imageBracket

/-- info: 'Navier.Semantics.DriftSlab.slabImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlab.slabImage

/-- info: 'Navier.Semantics.DriftSlab.slabShape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlab.slabShape

/-- info: 'Navier.Semantics.DriftSlab.slabImage_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlab.slabImage_eq

/-- info: 'Navier.Semantics.DriftSlab.imageBracket_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlab.imageBracket_antitone

/-- info: 'Navier.Semantics.DriftSlab.imageBracket_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlab.imageBracket_tendsto

/-- info: 'Navier.Semantics.DriftSlab.slabImage_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlab.slabImage_tendsto

/-- info: 'Navier.Semantics.DriftSlab.slab_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlab.slab_bracket

/-- info: 'Navier.Semantics.DriftSlab.slabShear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlab.slabShear

/-- info: 'Navier.Semantics.DriftSlab.SharpSliceSlab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlab.SharpSliceSlab

/-- info: 'Navier.Semantics.DriftSlab.sharpSliceSlab_of_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlab.sharpSliceSlab_of_slab

/-- info: 'Navier.Semantics.DriftSlab.nativeShear_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlab.nativeShear_add

/-- info: 'Navier.Semantics.DriftSlab.remote_shear_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlab.remote_shear_le

/-- info: 'Navier.Semantics.DriftSlab.slab_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlab.slab_decay

/-- info: 'Navier.Semantics.DriftSlab.tail_word_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlab.tail_word_ge

/-- info: 'Navier.Semantics.DriftSlab.tailConstant_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlab.tailConstant_slab

/-- info: 'Navier.Semantics.DriftSlab.sharp_mainBound_of_rows_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlab.sharp_mainBound_of_rows_slab

/-- info: 'Navier.Semantics.DriftSlab.sharp_cellPort_of_checks_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlab.sharp_cellPort_of_checks_slab
