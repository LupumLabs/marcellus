import Navier.Semantics.ErfcIntegrals
import Navier.Semantics.DriftSlab
import Navier.Semantics.DriftAllowanceBound

/-! The coefficients of the laminar drift step on the no-slip slab.

Layer variable `x = y / δ`, `y = h (1 - s)` the depth below the surface, `δ = √(ν t)`,
`R = h / δ`, `Φ = slabShape`. The alternating image series of the slab shape and of its
termwise `x`-derivative `-Ψ / √π` (`slabCurve`: partial sums
`exp (-(x / 2)²) - ∑_{n < N} (-1)^n d_n - (-1)^N exp (-(N R + x / 2)²)`,
`d_n = exp (-((n + 1) R - x / 2)²) + exp (-((n + 1) R + x / 2)²)` decreasing) converge
uniformly on `[0, R]` within the next bracket, so `Φ` and `Ψ` are continuous there, with
`0 ≤ Φ - erfc (x / 2) ≤ erfc (R - x / 2) - erfc (R + x / 2)` and
`|Ψ| ≤ exp (-(x / 2)²)`; by uniform convergence of the derivatives `Φ' = -Ψ / √π` on `(0, R)`
(`hasDerivAt_slabShape`).

The step profile at time `t` (`profileCoefficients`, physical units, along-wind wavenumber
`α = k0 n_x`, `Q = (k0 |n|)²`), native depth `s` (`0` the bed) clamped to `[0, 1]`:
`g = S Φ (R, R (1 - s))`, `U = h ∫_0^s g` (no slip), `H = S Ψ (R, R (1 - s)) / (δ √π)`
(the curvature: `g' = h H`, `hasDerivAt_stepShear`), `χ = 1 - (1 - s)³`, `χ_z = 3 (1 - s)² / h`,
`χ_zz = -6 (1 - s) / h²`, `χ_zzz = 6 / h³`. The kernels of `profile.rs` are
`J_x = (χ - 1) g + U χ_z`, `U χ`,
`Re C_x = ν (-2 H χ_z - 3 g χ_zz - U χ_zzz) + Q ν (g χ + U χ_z)`, `Im C_x = α U² χ_z`,
`Re Ĉ_z = α U² χ`, `Im Ĉ_z = ν (2 g χ_z + U χ_zz) - ν Q U χ`, surface speed `U_s = U (1)`.
All are continuous, so they are `L2` classes (the speed an `L∞` class). The shear is the slab
shear `slabShear` on `[0, 1]`, and at the model point (`modelCoefficients k0`, depth `k0 h`,
layer scale `k0 δ`) the shear is unchanged (`shear_model`), which is the `laminar` premise.

Surface speed: `U_s = S δ ∫_0^R Φ ≤ S δ (∫_0^R erfc (x / 2) + ∫_0^R (erfc (R - x / 2) -
erfc (R + x / 2))) = S δ (2 c - 4 ierfc R + 2 ierfc (3 R / 2)) ≤ 2 S δ c`, `c = 1 / √π`. -/

namespace Navier.Semantics.DriftStepProfile

open Real Set Filter MeasureTheory Finset
open scoped Topology ENNReal
open FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceModeFamily DriftKernel DriftLoad DriftPort
open Erfc ErfcShape ErfcIntegrals DriftSlab

set_option autoImplicit false

noncomputable section

/-! ### Alternating remainders -/

/-- The partial sums of an alternating series with decreasing terms are within the next term
of the sum. -/
theorem alternating_remainder {f : ℕ → ℝ} {l : ℝ} (anti : Antitone f)
    (lim : Tendsto (fun n => ∑ i ∈ range n, (-1) ^ i * f i) atTop (𝓝 l)) (N : ℕ) :
    |l - ∑ i ∈ range N, (-1) ^ i * f i| ≤ f N := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' N
  · have lo := anti.alternating_series_le_tendsto lim k
    have hi := anti.tendsto_le_alternating_series lim k
    rw [sum_range_succ, pow_mul] at hi
    norm_num at hi
    rw [abs_le]
    constructor <;> linarith
  · have hi := anti.tendsto_le_alternating_series lim k
    have lo := anti.alternating_series_le_tendsto lim (k + 1)
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, pow_succ, pow_mul] at lo
    norm_num at lo
    rw [abs_le]
    constructor <;> linarith

/-! ### The slab shape -/

/-- The slab shape is the step shape plus the alternating sum of the brackets. -/
theorem slabShape_split {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) :
    ∃ l, Tendsto (fun N => ∑ n ∈ range N, (-1) ^ n * imageBracket R x n) atTop (𝓝 l) ∧
      slabShape R x = shape x + l := by
  have anti := imageBracket_antitone hR.le hx
  obtain ⟨l, hl⟩ := anti.tendsto_alternating_series_of_tendsto_zero (imageBracket_tendsto hR x)
  have edge : Tendsto (fun N : ℕ => (-1) ^ N * erfc (N * R + x / 2)) atTop (𝓝 0) := by
    have base : Tendsto (fun N : ℕ => erfc (N * R + x / 2)) atTop (𝓝 0) :=
      tendsto_erfc.comp (tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop.atTop_mul_const hR))
    rw [tendsto_zero_iff_norm_tendsto_zero] at base ⊢
    refine base.congr fun N => ?_
    simp [norm_mul]
  have whole : Tendsto (slabImage R x) atTop (𝓝 (shape x + l)) := by
    have := (hl.const_add (shape x)).sub edge
    rw [sub_zero] at this
    refine this.congr fun N => ?_
    rw [slabImage_eq]
  exact ⟨l, hl, tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_, whole⟩) whole⟩

/-- **The sharp slab bracket.** `0 ≤ Φ - erfc (x / 2) ≤ erfc (R - x / 2) - erfc (R + x / 2)` for
`R > 0`, `x ≥ 0`. -/
theorem slabShape_bracket {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) :
    shape x ≤ slabShape R x ∧ slabShape R x ≤ shape x + imageBracket R x 0 := by
  obtain ⟨l, hl, same⟩ := slabShape_split hR hx
  have anti := imageBracket_antitone hR.le hx
  have lo := anti.alternating_series_le_tendsto hl 0
  have hi := anti.tendsto_le_alternating_series hl 0
  simp only [mul_zero, range_zero, sum_empty, zero_add, range_one, sum_singleton, pow_zero,
    one_mul] at lo hi
  rw [same]
  constructor <;> linarith

/-- The partial sums are within the next bracket and the edge term of the slab shape. -/
theorem slabShape_remainder {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) (N : ℕ) :
    |slabShape R x - slabImage R x N| ≤ imageBracket R x N + erfc (N * R + x / 2) := by
  obtain ⟨l, hl, same⟩ := slabShape_split hR hx
  have rem := alternating_remainder (imageBracket_antitone hR.le hx) hl N
  rw [same, slabImage_eq]
  have edge : |(-1 : ℝ) ^ N * erfc (N * R + x / 2)| = erfc (N * R + x / 2) := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (erfc_nonneg _)]
  calc |shape x + l - (shape x + ∑ n ∈ range N, (-1) ^ n * imageBracket R x n -
        (-1) ^ N * erfc (N * R + x / 2))|
      = |(l - ∑ n ∈ range N, (-1) ^ n * imageBracket R x n) +
          (-1) ^ N * erfc (N * R + x / 2)| := by ring_nf
    _ ≤ |l - ∑ n ∈ range N, (-1) ^ n * imageBracket R x n| +
          |(-1) ^ N * erfc (N * R + x / 2)| := abs_add_le _ _
    _ ≤ _ := by rw [edge]; linarith

/-- The partial sums of the image series are continuous in the depth. -/
theorem continuous_slabImage (R : ℝ) (N : ℕ) : Continuous fun x => slabImage R x N := by
  unfold slabImage
  have := continuous_erfc
  fun_prop

/-- **The slab shape is continuous on `[0, R]`**: the partial sums converge uniformly, within
`2 erfc (N R)`. -/
theorem slabShape_continuousOn {R : ℝ} (hR : 0 ≤ R) : ContinuousOn (slabShape R) (Icc 0 R) := by
  rcases hR.eq_or_lt with h | h
  · rw [← h, Set.Icc_self]
    exact continuousOn_singleton _ _
  have unif : TendstoUniformlyOn (fun (N : ℕ) x => slabImage R x N) (slabShape R) atTop
      (Icc 0 R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have lim : Tendsto (fun N : ℕ => 2 * erfc (N * R)) atTop (𝓝 0) := by
      have := (tendsto_erfc.comp (tendsto_natCast_atTop_atTop.atTop_mul_const h)).const_mul 2
      rw [mul_zero] at this
      exact this
    filter_upwards [lim.eventually (gt_mem_nhds hε)] with N hN x hx
    rw [Real.dist_eq]
    refine (slabShape_remainder h hx.1 N).trans_lt (lt_of_le_of_lt ?_ hN)
    have b1 : imageBracket R x N ≤ erfc (N * R) := by
      unfold imageBracket
      have := erfc_nonneg ((N + 1) * R + x / 2)
      have := erfc_antitone (show (N : ℝ) * R ≤ (N + 1) * R - x / 2 by nlinarith [hx.2])
      linarith
    have b2 : erfc (N * R + x / 2) ≤ erfc (N * R) := erfc_antitone (by linarith [hx.1])
    linarith
  exact unif.continuousOn (Frequently.of_forall fun N => (continuous_slabImage R N).continuousOn)

/-- `Φ ≥ 0` on `[0, ∞)`. -/
theorem slabShape_nonneg {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) : 0 ≤ slabShape R x :=
  (shape_nonneg x).trans (slabShape_bracket hR hx).1

/-- `Φ (R, x) ≤ erfc (x / 2) + erfc (R - x / 2)` on `[0, ∞)`. -/
theorem slabShape_le {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) :
    slabShape R x ≤ shape x + erfc (R - x / 2) := by
  have := (slabShape_bracket hR hx).2
  have := erfc_nonneg (R + x / 2)
  unfold imageBracket at *
  simp only [Nat.cast_zero, zero_add, one_mul] at *
  linarith

/-! ### The image series of the curvature -/

/-- The Gaussian image bracket `d_n = exp (-((n + 1) R - x / 2)²) + exp (-((n + 1) R + x / 2)²)`. -/
def gaussBracket (R x : ℝ) (n : ℕ) : ℝ :=
  exp (-((n + 1) * R - x / 2) ^ 2) + exp (-((n + 1) * R + x / 2) ^ 2)

/-- The termwise `x`-derivative of the image series of `Φ`, times `-√π`:
`∑_{n < N} (-1)^n (exp (-(n R + x / 2)²) - exp (-((n + 1) R - x / 2)²))`. -/
def curveImage (R x : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ range N, (-1) ^ n * (exp (-(n * R + x / 2) ^ 2) - exp (-((n + 1) * R - x / 2) ^ 2))

/-- The slab curvature shape `Ψ`: the sum of the termwise derivative series. -/
def slabCurve (R x : ℝ) : ℝ := limUnder atTop (curveImage R x)

/-- The regrouped partial sums of the curvature series. -/
theorem curveImage_eq (R x : ℝ) (N : ℕ) :
    curveImage R x N = exp (-(x / 2) ^ 2) - ∑ n ∈ range N, (-1) ^ n * gaussBracket R x n -
      (-1) ^ N * exp (-(N * R + x / 2) ^ 2) := by
  induction N with
  | zero => simp [curveImage]
  | succ N ih =>
    rw [curveImage, sum_range_succ, ← curveImage, ih, sum_range_succ, gaussBracket]
    push_cast
    rw [pow_succ]
    ring

/-- `exp (-u²)` decreases on `[0, ∞)`. -/
theorem gauss_anti {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : exp (-v ^ 2) ≤ exp (-u ^ 2) :=
  exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀ hu huv 2))

/-- The Gaussian brackets decrease for `R ≥ 0`, `0 ≤ x ≤ 2 R`. -/
theorem gaussBracket_antitone {R x : ℝ} (hR : 0 ≤ R) (hx : 0 ≤ x) (hxR : x ≤ 2 * R) :
    Antitone (gaussBracket R x) := by
  refine antitone_nat_of_succ_le fun n => ?_
  unfold gaussBracket
  push_cast
  have one := gauss_anti (show 0 ≤ (n + 1) * R - x / 2 by nlinarith)
    (show (n + 1) * R - x / 2 ≤ (n + 1 + 1) * R - x / 2 by nlinarith)
  have two := gauss_anti (show 0 ≤ (n + 1) * R + x / 2 by positivity)
    (show (n + 1) * R + x / 2 ≤ (n + 1 + 1) * R + x / 2 by nlinarith)
  linarith

/-- `exp (-(n R + c)²) → 0` along `n` for `R > 0`. -/
theorem tendsto_gauss_image {R : ℝ} (hR : 0 < R) (c : ℝ) :
    Tendsto (fun n : ℕ => exp (-(n * R + c) ^ 2)) atTop (𝓝 0) :=
  tendsto_gauss.comp (tendsto_atTop_add_const_right _ c
    (tendsto_natCast_atTop_atTop.atTop_mul_const hR))

/-- The Gaussian brackets tend to `0` for `R > 0`. -/
theorem gaussBracket_tendsto {R : ℝ} (hR : 0 < R) (x : ℝ) :
    Tendsto (gaussBracket R x) atTop (𝓝 0) := by
  have one : Tendsto (fun n : ℕ => exp (-((n + 1) * R - x / 2) ^ 2)) atTop (𝓝 0) := by
    refine (tendsto_gauss_image hR (R - x / 2)).congr fun n => ?_
    ring_nf
  have two : Tendsto (fun n : ℕ => exp (-((n + 1) * R + x / 2) ^ 2)) atTop (𝓝 0) := by
    refine (tendsto_gauss_image hR (R + x / 2)).congr fun n => ?_
    ring_nf
  have := one.add two
  rw [add_zero] at this
  exact this

/-- The curvature shape is the Gaussian minus the alternating sum of the brackets. -/
theorem slabCurve_split {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) (hxR : x ≤ 2 * R) :
    ∃ l, Tendsto (fun N => ∑ n ∈ range N, (-1) ^ n * gaussBracket R x n) atTop (𝓝 l) ∧
      slabCurve R x = exp (-(x / 2) ^ 2) - l := by
  have anti := gaussBracket_antitone hR.le hx hxR
  obtain ⟨l, hl⟩ := anti.tendsto_alternating_series_of_tendsto_zero (gaussBracket_tendsto hR x)
  have edge : Tendsto (fun N : ℕ => (-1) ^ N * exp (-(N * R + x / 2) ^ 2)) atTop (𝓝 0) := by
    have base := tendsto_gauss_image hR (x / 2)
    rw [tendsto_zero_iff_norm_tendsto_zero] at base ⊢
    refine base.congr fun N => ?_
    simp [norm_mul]
  have whole : Tendsto (curveImage R x) atTop (𝓝 (exp (-(x / 2) ^ 2) - l)) := by
    have := ((hl.const_sub (exp (-(x / 2) ^ 2)))).sub edge
    rw [sub_zero] at this
    refine this.congr fun N => ?_
    rw [curveImage_eq]
  exact ⟨l, hl, tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_, whole⟩) whole⟩

/-- **The curvature bracket.** `exp (-(x / 2)²) - d_0 ≤ Ψ ≤ exp (-(x / 2)²)` for `R > 0`,
`0 ≤ x ≤ 2 R`. -/
theorem slabCurve_bracket {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) (hxR : x ≤ 2 * R) :
    exp (-(x / 2) ^ 2) - gaussBracket R x 0 ≤ slabCurve R x ∧
      slabCurve R x ≤ exp (-(x / 2) ^ 2) := by
  obtain ⟨l, hl, same⟩ := slabCurve_split hR hx hxR
  have anti := gaussBracket_antitone hR.le hx hxR
  have lo := anti.alternating_series_le_tendsto hl 0
  have hi := anti.tendsto_le_alternating_series hl 0
  simp only [mul_zero, range_zero, sum_empty, zero_add, range_one, sum_singleton, pow_zero,
    one_mul] at lo hi
  rw [same]
  constructor <;> linarith

/-- **`|Ψ| ≤ exp (-(x / 2)²)`** on `[0, R]`: `d_0 ≤ 2 exp (-(x / 2)²)` there. -/
theorem abs_slabCurve_le {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) (hxR : x ≤ R) :
    |slabCurve R x| ≤ exp (-(x / 2) ^ 2) := by
  obtain ⟨lo, hi⟩ := slabCurve_bracket hR hx (by linarith)
  have d0 : gaussBracket R x 0 ≤ 2 * exp (-(x / 2) ^ 2) := by
    unfold gaussBracket
    simp only [Nat.cast_zero, zero_add, one_mul]
    have one := gauss_anti (show 0 ≤ x / 2 by linarith) (show x / 2 ≤ R - x / 2 by linarith)
    have two := gauss_anti (show 0 ≤ x / 2 by linarith) (show x / 2 ≤ R + x / 2 by linarith)
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- The curvature remainder. -/
theorem slabCurve_remainder {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) (hxR : x ≤ 2 * R) (N : ℕ) :
    |slabCurve R x - curveImage R x N| ≤ gaussBracket R x N + exp (-(N * R + x / 2) ^ 2) := by
  obtain ⟨l, hl, same⟩ := slabCurve_split hR hx hxR
  have rem := alternating_remainder (gaussBracket_antitone hR.le hx hxR) hl N
  rw [same, curveImage_eq]
  have edge : |(-1 : ℝ) ^ N * exp (-(N * R + x / 2) ^ 2)| = exp (-(N * R + x / 2) ^ 2) := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (exp_pos _)]
  have rem' : |∑ n ∈ range N, (-1) ^ n * gaussBracket R x n - l| ≤ gaussBracket R x N := by
    rwa [abs_sub_comm]
  calc |exp (-(x / 2) ^ 2) - l - (exp (-(x / 2) ^ 2) - ∑ n ∈ range N, (-1) ^ n *
        gaussBracket R x n - (-1) ^ N * exp (-(N * R + x / 2) ^ 2))|
      = |(∑ n ∈ range N, (-1) ^ n * gaussBracket R x n - l) +
          (-1) ^ N * exp (-(N * R + x / 2) ^ 2)| := by ring_nf
    _ ≤ |∑ n ∈ range N, (-1) ^ n * gaussBracket R x n - l| +
          |(-1) ^ N * exp (-(N * R + x / 2) ^ 2)| := abs_add_le _ _
    _ ≤ _ := by rw [edge]; linarith

/-- **The curvature series converges uniformly on `[0, R]`**, within `3 exp (-(N R)²)`. -/
theorem slabCurve_tendstoUniformlyOn {R : ℝ} (h : 0 < R) :
    TendstoUniformlyOn (fun (N : ℕ) x => curveImage R x N) (slabCurve R) atTop (Icc 0 R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have lim : Tendsto (fun N : ℕ => 3 * exp (-(N * R + 0) ^ 2)) atTop (𝓝 0) := by
    have := (tendsto_gauss_image h 0).const_mul 3
    rw [mul_zero] at this
    exact this
  filter_upwards [lim.eventually (gt_mem_nhds hε)] with N hN x hx
  rw [Real.dist_eq]
  refine (slabCurve_remainder h hx.1 (by linarith [hx.2]) N).trans_lt (lt_of_le_of_lt ?_ hN)
  have b1 : gaussBracket R x N ≤ 2 * exp (-(N * R + 0) ^ 2) := by
    unfold gaussBracket
    have one := gauss_anti (show 0 ≤ (N : ℝ) * R + 0 by positivity)
      (show (N : ℝ) * R + 0 ≤ (N + 1) * R - x / 2 by nlinarith [hx.2])
    have two := gauss_anti (show 0 ≤ (N : ℝ) * R + 0 by positivity)
      (show (N : ℝ) * R + 0 ≤ (N + 1) * R + x / 2 by nlinarith [hx.1])
    linarith
  have b2 := gauss_anti (show 0 ≤ (N : ℝ) * R + 0 by positivity)
    (show (N : ℝ) * R + 0 ≤ N * R + x / 2 by linarith [hx.1])
  linarith

/-- **The curvature shape is continuous on `[0, R]`.** -/
theorem slabCurve_continuousOn {R : ℝ} (hR : 0 ≤ R) : ContinuousOn (slabCurve R) (Icc 0 R) := by
  rcases hR.eq_or_lt with h | h
  · rw [← h, Set.Icc_self]
    exact continuousOn_singleton _ _
  exact (slabCurve_tendstoUniformlyOn h).continuousOn (Frequently.of_forall fun N => by
    unfold curveImage
    fun_prop)

/-- The partial sums of the image series have derivative `-c` times those of the curvature. -/
theorem hasDerivAt_slabImage (R x : ℝ) (N : ℕ) :
    HasDerivAt (fun x => slabImage R x N) (-(rootPi * curveImage R x N)) x := by
  unfold slabImage curveImage
  have := HasDerivAt.fun_sum (u := range N) (x := x)
    (A := fun n x => (-1 : ℝ) ^ n * (erfc (n * R + x / 2) + erfc ((n + 1) * R - x / 2)))
    (fun n _ => (((hasDerivAt_erfc_root (n * R + x / 2)).comp x
      (((hasDerivAt_id' x).div_const 2).const_add _)).add
      ((hasDerivAt_erfc_root ((n + 1) * R - x / 2)).comp x
        (((hasDerivAt_id' x).div_const 2).const_sub _))).const_mul _)
  refine this.congr_deriv ?_
  rw [mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun n _ => ?_
  ring

/-- The partial sums converge to the slab shape on `[0, ∞)` for `R > 0`. -/
theorem tendsto_slabImage {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) :
    Tendsto (slabImage R x) atTop (𝓝 (slabShape R x)) := by
  obtain ⟨l, hl, -, -⟩ := slabImage_tendsto hR hx
  exact tendsto_nhds_limUnder ⟨_, hl⟩

/-- **`Ψ` is the termwise derivative**: on `(0, R)` the slab shape has derivative
`-c Ψ (R, x)`, by uniform convergence of the derivatives. -/
theorem hasDerivAt_slabShape {R x : ℝ} (hR : 0 < R) (hx : x ∈ Ioo 0 R) :
    HasDerivAt (slabShape R) (-(rootPi * slabCurve R x)) x := by
  have unif := ((slabCurve_tendstoUniformlyOn hR).mono Ioo_subset_Icc_self)
  have scaled := (show UniformContinuous fun y : ℝ => -(rootPi * y) from
    (uniformContinuous_const_smul rootPi).neg).comp_tendstoUniformlyOn unif
  exact hasDerivAt_of_tendstoUniformlyOn (f := fun (N : ℕ) x => slabImage R x N)
    (f' := fun N x => -(rootPi * curveImage R x N)) (g' := fun x => -(rootPi * slabCurve R x))
    isOpen_Ioo scaled (Eventually.of_forall fun N y _ => hasDerivAt_slabImage R y N)
    (fun y hy => tendsto_slabImage hR hy.1.le) hx

/-! ### The step profile in native depth -/

/-- `clamp s = max 0 (min s 1) ∈ [0, 1]`, the identity on `[0, 1]`. -/
def clamp (s : ℝ) : ℝ := max 0 (min s 1)

/-- `clamp s ∈ [0, 1]`. -/
theorem clamp_mem (s : ℝ) : clamp s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- `clamp` is the identity on `[0, 1]`. -/
theorem clamp_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : clamp s = s := by
  simp [clamp, hs.1, hs.2]

/-- `clamp` is continuous. -/
theorem continuous_clamp : Continuous clamp := by
  unfold clamp
  fun_prop

/-- The characteristic cutoff `χ = 1 - (1 - s)³`. -/
def cut (s : ℝ) : ℝ := 1 - (1 - s) ^ 3

/-- `χ_z = 3 (1 - s)² / h`. -/
def cutSlope (h s : ℝ) : ℝ := 3 * (1 - s) ^ 2 / h

/-- `χ_zz = -6 (1 - s) / h²`. -/
def cutCurve (h s : ℝ) : ℝ := -(6 * (1 - s)) / h ^ 2

/-- `χ_zzz = 6 / h³`. -/
def cutThird (h : ℝ) : ℝ := 6 / h ^ 3

section Profile

variable (p : Point) (S t : ℝ)

/-- The layer scale `δ = √(ν t)`. -/
def stepScale : ℝ := Real.sqrt (kinematic p * t)

/-- The aspect ratio `R = h / δ`. -/
def stepRatio : ℝ := p.1.depth / stepScale p t

/-- The layer depth `x = R (1 - s)` of the clamped native depth. -/
def stepDepth (s : ℝ) : ℝ := stepRatio p t * (1 - clamp s)

/-- The slab shear `g = S Φ (R, x)`. -/
def stepShear (s : ℝ) : ℝ := S * slabShape (stepRatio p t) (stepDepth p t s)

/-- The no-slip speed `U = h ∫_0^s g`. -/
def stepSpeed (s : ℝ) : ℝ := p.1.depth * ∫ σ in (0 : ℝ)..s, stepShear p S t σ

/-- The curvature `H = S Ψ (R, x) / (δ √π)`. -/
def stepCurve (s : ℝ) : ℝ :=
  S / (stepScale p t * Real.sqrt π) * slabCurve (stepRatio p t) (stepDepth p t s)

/-- `J_x = (χ - 1) g + U χ_z`. -/
def stepJet (s : ℝ) : ℝ :=
  (cut s - 1) * stepShear p S t s + stepSpeed p S t s * cutSlope p.1.depth s

/-- `U χ`. -/
def stepCarry (s : ℝ) : ℝ := stepSpeed p S t s * cut s

/-- `Re C_x = ν (-2 H χ_z - 3 g χ_zz - U χ_zzz) + Q ν (g χ + U χ_z)`. -/
def stepLiftReal (Q s : ℝ) : ℝ :=
  kinematic p * (-2 * stepCurve p S t s * cutSlope p.1.depth s -
      3 * stepShear p S t s * cutCurve p.1.depth s - stepSpeed p S t s * cutThird p.1.depth) +
    Q * (kinematic p * (stepShear p S t s * cut s + stepSpeed p S t s * cutSlope p.1.depth s))

/-- `Im C_x = α U² χ_z`. -/
def stepLiftImag (α s : ℝ) : ℝ := α * (stepSpeed p S t s ^ 2 * cutSlope p.1.depth s)

/-- `Re Ĉ_z = α U² χ`. -/
def stepVerticalReal (α s : ℝ) : ℝ := α * (stepSpeed p S t s ^ 2 * cut s)

/-- `Im Ĉ_z = ν (2 g χ_z + U χ_zz) - ν Q U χ`. -/
def stepVerticalImag (Q s : ℝ) : ℝ :=
  kinematic p * (2 * stepShear p S t s * cutSlope p.1.depth s +
      stepSpeed p S t s * cutCurve p.1.depth s) - kinematic p * Q * (stepSpeed p S t s * cut s)

/-- `R ≥ 0`. -/
theorem stepRatio_nonneg : 0 ≤ stepRatio p t :=
  div_nonneg p.2.depth.le (Real.sqrt_nonneg _)

/-- The layer depth lies in `[0, R]`. -/
theorem stepDepth_mem (s : ℝ) : stepDepth p t s ∈ Icc 0 (stepRatio p t) := by
  have c := clamp_mem s
  have r := stepRatio_nonneg p t
  constructor
  · unfold stepDepth
    exact mul_nonneg r (by linarith [c.2])
  · unfold stepDepth
    nlinarith [c.1]

/-- The layer depth is continuous. -/
theorem continuous_stepDepth : Continuous (stepDepth p t) :=
  continuous_const.mul (continuous_const.sub continuous_clamp)

/-- The shear is continuous. -/
theorem continuous_stepShear : Continuous (stepShear p S t) :=
  continuous_const.mul ((slabShape_continuousOn (stepRatio_nonneg p t)).comp_continuous
    (continuous_stepDepth p t) (stepDepth_mem p t))

/-- The speed has derivative `h g`. -/
theorem hasDerivAt_stepSpeed (s : ℝ) :
    HasDerivAt (stepSpeed p S t) (p.1.depth * stepShear p S t s) s :=
  ((continuous_stepShear p S t).integral_hasStrictDerivAt 0 s).hasDerivAt.const_mul _

/-- The speed is continuous. -/
theorem continuous_stepSpeed : Continuous (stepSpeed p S t) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_stepSpeed p S t s).continuousAt

/-- The curvature is continuous. -/
theorem continuous_stepCurve : Continuous (stepCurve p S t) :=
  continuous_const.mul ((slabCurve_continuousOn (stepRatio_nonneg p t)).comp_continuous
    (continuous_stepDepth p t) (stepDepth_mem p t))

/-- The jet kernel is continuous. -/
theorem continuous_stepJet : Continuous (stepJet p S t) := by
  have := continuous_stepShear p S t
  have := continuous_stepSpeed p S t
  unfold stepJet cut cutSlope
  fun_prop

/-- `U χ` is continuous. -/
theorem continuous_stepCarry : Continuous (stepCarry p S t) := by
  have := continuous_stepSpeed p S t
  unfold stepCarry cut
  fun_prop

/-- `Re C_x` is continuous. -/
theorem continuous_stepLiftReal (Q : ℝ) : Continuous (stepLiftReal p S t Q) := by
  have := continuous_stepShear p S t
  have := continuous_stepSpeed p S t
  have := continuous_stepCurve p S t
  unfold stepLiftReal cut cutSlope cutCurve cutThird
  fun_prop

/-- `Im C_x` is continuous. -/
theorem continuous_stepLiftImag (α : ℝ) : Continuous (stepLiftImag p S t α) := by
  have := continuous_stepSpeed p S t
  unfold stepLiftImag cutSlope
  fun_prop

/-- `Re Ĉ_z` is continuous. -/
theorem continuous_stepVerticalReal (α : ℝ) : Continuous (stepVerticalReal p S t α) := by
  have := continuous_stepSpeed p S t
  unfold stepVerticalReal cut
  fun_prop

/-- `Im Ĉ_z` is continuous. -/
theorem continuous_stepVerticalImag (Q : ℝ) : Continuous (stepVerticalImag p S t Q) := by
  have := continuous_stepShear p S t
  have := continuous_stepSpeed p S t
  unfold stepVerticalImag cut cutSlope cutCurve
  fun_prop

end Profile

/-! ### The coefficients -/

/-- A continuous profile as an `L2` class. -/
def toL2 {f : ℝ → ℝ} (hf : Continuous f) : L2 := (continuous_memLp hf).toLp f

/-- A continuous profile is essentially bounded on `[0, 1]`. -/
theorem continuous_memLp_top {f : ℝ → ℝ} (hf : Continuous f) : MemLp f ∞ unitMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hf.continuousOn
  exact memLp_top_of_bound hf.aestronglyMeasurable C
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy using hC y hy)

/-- A continuous profile as an `L∞` class. -/
def toLinf {f : ℝ → ℝ} (hf : Continuous f) : Lp ℝ ∞ unitMeasure :=
  (continuous_memLp_top hf).toLp f

/-- The class is the profile almost everywhere. -/
theorem toL2_coe {f : ℝ → ℝ} (hf : Continuous f) : (toL2 hf : ℝ → ℝ) =ᵐ[unitMeasure] f :=
  MemLp.coeFn_toLp _

/-- The class is the profile almost everywhere. -/
theorem toLinf_coe {f : ℝ → ℝ} (hf : Continuous f) : (toLinf hf : ℝ → ℝ) =ᵐ[unitMeasure] f :=
  MemLp.coeFn_toLp _

/-- **The step profile's coefficients** at the physical point `p`, the mode `k` with physical
wavenumbers `α = k0 n_x`, `Q = (k0 |n|)²`, the shear word `S` and the time `t` (onset `0`):
speed `U`, shear `g`, jet `(J_x, U χ)`, lift `((Re C_x, Im C_x), (Re Ĉ_z, Im Ĉ_z))` and surface
speed `U (1)` of the no-slip slab image profile. -/
def profileCoefficients (p : Point) (k0 : ℝ) (k : Frequency) (S t : ℝ) : DriftCoefficients :=
  (toLinf (continuous_stepSpeed p S t), toL2 (continuous_stepShear p S t),
    (toL2 (continuous_stepJet p S t), toL2 (continuous_stepCarry p S t)),
    ((toL2 (continuous_stepLiftReal p S t ((k0 * waveNumber k) ^ 2)),
        toL2 (continuous_stepLiftImag p S t (k0 * windWave k))),
      (toL2 (continuous_stepVerticalReal p S t (k0 * windWave k)),
        toL2 (continuous_stepVerticalImag p S t ((k0 * waveNumber k) ^ 2)))),
    stepSpeed p S t 1)

/-! ### The profile facts -/

section Facts

variable (p : Point) (k0 : ℝ) (k : Frequency) (S t : ℝ)

/-- The speed class is the speed almost everywhere. -/
theorem speed_profile : (speed (profileCoefficients p k0 k S t) : ℝ → ℝ) =ᵐ[unitMeasure]
    stepSpeed p S t := toLinf_coe (continuous_stepSpeed p S t)

/-- The shear class is the slab shear almost everywhere. -/
theorem shear_profile : (shear (profileCoefficients p k0 k S t) : ℝ → ℝ) =ᵐ[unitMeasure]
    stepShear p S t := toL2_coe (continuous_stepShear p S t)

/-- The jet classes. -/
theorem jet_profile : ((jet (profileCoefficients p k0 k S t)).1 : ℝ → ℝ) =ᵐ[unitMeasure]
    stepJet p S t ∧ ((jet (profileCoefficients p k0 k S t)).2 : ℝ → ℝ) =ᵐ[unitMeasure]
    stepCarry p S t := ⟨toL2_coe (continuous_stepJet p S t), toL2_coe (continuous_stepCarry p S t)⟩

/-- The surface speed is the speed at the surface. -/
theorem surface_profile : surface (profileCoefficients p k0 k S t) = stepSpeed p S t 1 := rfl

/-- On `[0, 1]` the shear is the slab shear `slabShear h δ S`. -/
theorem stepShear_eq_slab {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    stepShear p S t s = slabShear p.1.depth (stepScale p t) S s := by
  unfold stepShear stepDepth slabShear stepRatio
  rw [clamp_eq hs, div_mul_eq_mul_div]

/-- The shear class is the slab shear almost everywhere. -/
theorem shear_slab : (shear (profileCoefficients p k0 k S t) : ℝ → ℝ) =ᵐ[unitMeasure]
    slabShear p.1.depth (stepScale p t) S := by
  filter_upwards [shear_profile p k0 k S t, ae_restrict_mem measurableSet_Icc] with s hs inside
  rw [hs, stepShear_eq_slab p S t inside]

/-- The slab shear is unchanged by the model scaling of depth and layer scale. -/
theorem slabShear_scaled {k0 : ℝ} (hk0 : k0 ≠ 0) (h δ S s : ℝ) :
    slabShear (k0 * h) (k0 * δ) S s = slabShear h δ S s := by
  unfold slabShear
  rw [mul_div_mul_left _ _ hk0, mul_assoc, mul_div_mul_left _ _ hk0]

/-- `δ > 0` for `t > 0`. -/
theorem stepScale_pos {t : ℝ} (ht : 0 < t) : 0 < stepScale p t :=
  Real.sqrt_pos.2 (mul_pos (div_pos p.2.viscosity p.2.density) ht)

/-- `R > 0` for `t > 0`. -/
theorem stepRatio_pos {t : ℝ} (ht : 0 < t) : 0 < stepRatio p t :=
  div_pos p.2.depth (stepScale_pos p ht)

/-- **The speed in the layer variable.** For `t > 0` and `s ∈ [0, 1]`,
`U (s) = S δ ∫_{R (1 - s)}^R Φ (R, x)`. -/
theorem stepSpeed_layer {t s : ℝ} (ht : 0 < t) (hs : s ∈ Icc (0 : ℝ) 1) :
    stepSpeed p S t s = S * stepScale p t *
      ∫ x in stepRatio p t * (1 - s)..stepRatio p t, slabShape (stepRatio p t) x := by
  have hR := stepRatio_pos p ht
  have hδ := stepScale_pos p ht
  have inner : ∫ σ in (0 : ℝ)..s, stepShear p S t σ =
      ∫ σ in (0 : ℝ)..s, S * slabShape (stepRatio p t) (stepRatio p t - stepRatio p t * σ) := by
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [uIcc_of_le hs.1] at hσ
    simp only [stepShear, stepDepth]
    rw [clamp_eq ⟨hσ.1, hσ.2.trans hs.2⟩]
    ring_nf
  have change := intervalIntegral.integral_comp_sub_mul
    (fun x => slabShape (stepRatio p t) x) hR.ne' (stepRatio p t) (a := 0) (b := s)
  unfold stepSpeed
  rw [inner, intervalIntegral.integral_const_mul, change, mul_zero, sub_zero, smul_eq_mul]
  have : p.1.depth = stepRatio p t * stepScale p t := by
    unfold stepRatio
    field_simp
  rw [this, show stepRatio p t - stepRatio p t * s = stepRatio p t * (1 - s) by ring]
  field_simp

/-- `erfc (x / 2)` reflected about `R`: `shape (2 R - x) = erfc (R - x / 2)`. -/
theorem shape_reflect (R x : ℝ) : shape (2 * R - x) = erfc (R - x / 2) := by
  unfold shape
  congr 1
  ring

/-- `shape (2 R + x) = erfc (R + x / 2)`. -/
theorem shape_shift (R x : ℝ) : shape (2 * R + x) = erfc (R + x / 2) := by
  unfold shape
  congr 1
  ring

/-- `∫_a^b erfc (R - x / 2) = 2 ierfc (R - b / 2) - 2 ierfc (R - a / 2)`, reflected. -/
theorem integral_reflect (R a b : ℝ) :
    ∫ x in a..b, shape (2 * R - x) = 2 * ierfc ((2 * R - b) / 2) - 2 * ierfc ((2 * R - a) / 2) := by
  rw [intervalIntegral.integral_comp_sub_left shape (2 * R), integral_shape]

/-- `∫_a^b erfc (R + x / 2) = 2 ierfc ((2 R + a) / 2) - 2 ierfc ((2 R + b) / 2)`, shifted. -/
theorem integral_shift (R a b : ℝ) :
    ∫ x in a..b, shape (2 * R + x) = 2 * ierfc ((2 * R + a) / 2) - 2 * ierfc ((2 * R + b) / 2) := by
  rw [intervalIntegral.integral_comp_add_left shape (2 * R), integral_shape]

/-- **The slab speed is below the half-space speed.** `∫_{x0}^R Φ (R, x) ≤ 2 ierfc (x0 / 2)`
for `0 ≤ x0 ≤ R`, `R > 0`: `Φ ≤ erfc (x / 2) + erfc (R - x / 2)` and the second term reflects
to `∫_R^{2R - x0} erfc (x / 2) ≤ 2 ierfc (R / 2)`. -/
theorem slab_speed_le {R x0 : ℝ} (hR : 0 < R) (h0 : 0 ≤ x0) (h1 : x0 ≤ R) :
    ∫ x in x0..R, slabShape R x ≤ 2 * ierfc (x0 / 2) := by
  have cont : ContinuousOn (slabShape R) (Icc x0 R) :=
    (slabShape_continuousOn hR.le).mono (Icc_subset_Icc h0 le_rfl)
  have reflect : Continuous fun x => shape (2 * R - x) := continuous_shape.comp (by fun_prop)
  have mono : ∫ x in x0..R, slabShape R x ≤ ∫ x in x0..R, (shape x + shape (2 * R - x)) :=
    intervalIntegral.integral_mono_on h1 (cont.intervalIntegrable_of_Icc h1)
      ((continuous_shape.add reflect).intervalIntegrable x0 R) (fun x hx => by
        rw [shape_reflect]
        exact slabShape_le hR (h0.trans hx.1))
  rw [intervalIntegral.integral_add (continuous_shape.intervalIntegrable _ _)
    (reflect.intervalIntegrable _ _), integral_shape, integral_reflect,
    show (2 * R - R) / 2 = R / 2 by ring] at mono
  have := ierfc_nonneg ((2 * R - x0) / 2)
  linarith

/-- The slab speed is nonnegative. -/
theorem slab_speed_nonneg {R x0 : ℝ} (hR : 0 < R) (h0 : 0 ≤ x0) (h1 : x0 ≤ R) :
    0 ≤ ∫ x in x0..R, slabShape R x :=
  intervalIntegral.integral_nonneg h1 fun _ hx => slabShape_nonneg hR (h0.trans hx.1)

/-- **The slab surface speed.** `∫_0^R Φ (R, x) ≤ 2 c`: with the sharp bracket it is at most
`2 c - 4 ierfc R + 2 ierfc (3 R / 2)`. -/
theorem slab_surface_le {R : ℝ} (hR : 0 < R) : ∫ x in (0 : ℝ)..R, slabShape R x ≤ 2 * rootPi := by
  have cont : ContinuousOn (slabShape R) (Icc 0 R) := slabShape_continuousOn hR.le
  have reflect : Continuous fun x => shape (2 * R - x) := continuous_shape.comp (by fun_prop)
  have shift : Continuous fun x => shape (2 * R + x) := continuous_shape.comp (by fun_prop)
  have mono : ∫ x in (0 : ℝ)..R, slabShape R x ≤
      ∫ x in (0 : ℝ)..R, (shape x + shape (2 * R - x) - shape (2 * R + x)) :=
    intervalIntegral.integral_mono_on hR.le (cont.intervalIntegrable_of_Icc hR.le)
      (((continuous_shape.add reflect).sub shift).intervalIntegrable 0 R) (fun x hx => by
        have := (slabShape_bracket hR hx.1).2
        unfold imageBracket at this
        simp only [Nat.cast_zero, zero_add, one_mul] at this
        rw [shape_reflect, shape_shift]
        linarith)
  have both : Continuous fun x => shape x + shape (2 * R - x) := continuous_shape.add reflect
  rw [intervalIntegral.integral_sub (both.intervalIntegrable _ _)
    (shift.intervalIntegrable _ _), intervalIntegral.integral_add
    (continuous_shape.intervalIntegrable _ _) (reflect.intervalIntegrable _ _), integral_shape,
    integral_reflect, integral_shift, zero_div, ierfc_zero, show (2 * R - R) / 2 = R / 2 by ring,
    show (2 * R - 0) / 2 = R by ring, show (2 * R + 0) / 2 = R by ring,
    show (2 * R + R) / 2 = 3 * R / 2 by ring] at mono
  have := ierfc_antitone (show R ≤ 3 * R / 2 by linarith)
  have := ierfc_nonneg R
  linarith

/-- **The surface speed of the step.** `0 ≤ U_s ≤ 2 S δ c` for `S ≥ 0`, `t > 0`. -/
theorem surface_le {t : ℝ} (hS : 0 ≤ S) (ht : 0 < t) :
    0 ≤ stepSpeed p S t 1 ∧ stepSpeed p S t 1 ≤ 2 * S * stepScale p t * rootPi := by
  have hR := stepRatio_pos p ht
  have hδ := stepScale_pos p ht
  rw [stepSpeed_layer p S ht ⟨zero_le_one, le_rfl⟩, sub_self, mul_zero]
  have low := slab_speed_nonneg hR le_rfl hR.le
  have high := slab_surface_le hR
  constructor
  · positivity
  · have := mul_le_mul_of_nonneg_left high (by positivity : 0 ≤ S * stepScale p t)
    linarith

/-- **The curvature is the vertical derivative of the shear**: for `t > 0` and `s ∈ (0, 1)`,
`g' (s) = h H (s)`, i.e. `H = G_z`. -/
theorem hasDerivAt_stepShear (p : Point) (S : ℝ) {t s : ℝ} (ht : 0 < t) (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (stepShear p S t) (p.1.depth * stepCurve p S t s) s := by
  have hR := stepRatio_pos p ht
  have hδ := stepScale_pos p ht
  have inner : HasDerivAt (fun s => stepRatio p t * (1 - s)) (-stepRatio p t) s := by
    have := ((hasDerivAt_id' s).const_sub 1).const_mul (stepRatio p t)
    refine this.congr_deriv ?_
    ring
  have mem : stepRatio p t * (1 - s) ∈ Ioo 0 (stepRatio p t) :=
    ⟨mul_pos hR (by linarith [hs.2]), by nlinarith [hs.1]⟩
  have outer := ((hasDerivAt_slabShape hR mem).comp s inner).const_mul S
  have near : stepShear p S t =ᶠ[𝓝 s] fun s => S * slabShape (stepRatio p t)
      (stepRatio p t * (1 - s)) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with σ hσ
    unfold stepShear stepDepth
    rw [clamp_eq ⟨hσ.1.le, hσ.2.le⟩]
  refine (outer.congr_of_eventuallyEq near).congr_deriv ?_
  unfold stepCurve stepDepth
  rw [clamp_eq ⟨hs.1.le, hs.2.le⟩]
  have : p.1.depth = stepRatio p t * stepScale p t := by
    unfold stepRatio
    field_simp
  rw [this, rootPi]
  field_simp

end Facts

/-! ### The profile in the layer variable -/

/-- **The change to the layer variable.** `∫_0^s0 f (A (1 - s)) = A⁻¹ ∫_{A (1 - s0)}^A f`. -/
theorem integral_layer (f : ℝ → ℝ) {A : ℝ} (hA : A ≠ 0) (s0 : ℝ) :
    ∫ s in (0 : ℝ)..s0, f (A * (1 - s)) = A⁻¹ * ∫ a in A * (1 - s0)..A, f a := by
  have := intervalIntegral.integral_comp_sub_mul f hA A (a := 0) (b := s0)
  rw [mul_zero, sub_zero, smul_eq_mul] at this
  rw [show A * (1 - s0) = A - A * s0 by ring, ← this]
  refine intervalIntegral.integral_congr fun s _ => ?_
  ring_nf

/-- A set integral of the unit measure over `[0, s0] ⊂ [0, 1]` is an interval integral. -/
theorem setIntegral_unit {f : ℝ → ℝ} {s0 : ℝ} (h0 : 0 ≤ s0) (h1 : s0 ≤ 1) :
    ∫ s in Icc 0 s0, f s ∂unitMeasure = ∫ s in (0 : ℝ)..s0, f s := by
  change ∫ s in Icc 0 s0, f s ∂volume.restrict (Icc (0 : ℝ) 1) = _
  rw [Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc le_rfl h1), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h0]

section Layer

variable (p : Point) (S t : ℝ)

/-- The half aspect ratio `A = h / (2 δ)`. -/
def stepHalf : ℝ := stepRatio p t / 2

/-- On `[0, 1]` the layer depth is `2 A (1 - s)`. -/
theorem stepDepth_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    stepDepth p t s = 2 * (stepHalf p t * (1 - s)) := by
  unfold stepDepth stepHalf
  rw [clamp_eq hs]
  ring

/-- The depth below the surface is `y = h (1 - s) = 2 δ a`, `a = A (1 - s)`. -/
theorem depth_eq {t : ℝ} (ht : 0 < t) (s : ℝ) :
    p.1.depth * (1 - s) = 2 * stepScale p t * (stepHalf p t * (1 - s)) := by
  have := (stepScale_pos p ht).ne'
  unfold stepHalf stepRatio
  field_simp

/-- `A = h / (2 δ) > 0` for `t > 0`. -/
theorem stepHalf_pos {t : ℝ} (ht : 0 < t) : 0 < stepHalf p t := by
  unfold stepHalf
  have := stepRatio_pos p ht
  positivity

variable {p S t}

/-- **The shear between the half space and the slab.** For `S ≥ 0`, `t > 0`, `s ∈ [0, 1]` and
`a = A (1 - s)`: `S erfc a ≤ g (s) ≤ S (erfc a + erfc (2 A - a))`. -/
theorem stepShear_bounds (hS : 0 ≤ S) (ht : 0 < t) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    S * erfc (stepHalf p t * (1 - s)) ≤ stepShear p S t s ∧
      stepShear p S t s ≤ S * (erfc (stepHalf p t * (1 - s)) +
        erfc (2 * stepHalf p t - stepHalf p t * (1 - s))) := by
  have hR := stepRatio_pos p ht
  have x0 : 0 ≤ stepDepth p t s := (stepDepth_mem p t s).1
  obtain ⟨lo, -⟩ := slabShape_bracket hR x0
  have hi := slabShape_le hR x0
  unfold stepShear
  rw [stepDepth_eq p t hs] at lo hi ⊢
  unfold shape at lo hi
  have e1 : 2 * (stepHalf p t * (1 - s)) / 2 = stepHalf p t * (1 - s) := by ring
  have e2 : stepRatio p t - stepHalf p t * (1 - s) =
      2 * stepHalf p t - stepHalf p t * (1 - s) := by unfold stepHalf; ring
  rw [e1] at lo hi
  rw [e2] at hi
  constructor
  · exact mul_le_mul_of_nonneg_left lo hS
  · exact mul_le_mul_of_nonneg_left hi hS

/-- **The speed between zero and the half space.** For `S ≥ 0`, `t > 0`, `s ∈ [0, 1]`:
`0 ≤ U (s) ≤ 2 S δ ierfc (A (1 - s))`. -/
theorem stepSpeed_bounds (hS : 0 ≤ S) (ht : 0 < t) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ stepSpeed p S t s ∧
      stepSpeed p S t s ≤ 2 * S * stepScale p t * ierfc (stepHalf p t * (1 - s)) := by
  have hR := stepRatio_pos p ht
  have hδ := stepScale_pos p ht
  rw [stepSpeed_layer p S ht hs]
  have x0 : 0 ≤ stepRatio p t * (1 - s) := mul_nonneg hR.le (by linarith [hs.2])
  have x1 : stepRatio p t * (1 - s) ≤ stepRatio p t := by nlinarith [hs.1]
  have low := slab_speed_nonneg hR x0 x1
  have high := slab_speed_le hR x0 x1
  have e : stepRatio p t * (1 - s) / 2 = stepHalf p t * (1 - s) := by unfold stepHalf; ring
  rw [e] at high
  constructor
  · positivity
  · have := mul_le_mul_of_nonneg_left high (by positivity : 0 ≤ S * stepScale p t)
    linarith

/-- **The curvature below the half space.** `|H (s)| ≤ S exp (-a²) / (δ √π)` on `[0, 1]`. -/
theorem abs_stepCurve_le (hS : 0 ≤ S) (ht : 0 < t) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |stepCurve p S t s| ≤ S / (stepScale p t * Real.sqrt π) *
      exp (-(stepHalf p t * (1 - s)) ^ 2) := by
  have hR := stepRatio_pos p ht
  have hδ := stepScale_pos p ht
  have mem := stepDepth_mem p t s
  have bound := abs_slabCurve_le hR mem.1 mem.2
  rw [stepDepth_eq p t hs, show 2 * (stepHalf p t * (1 - s)) / 2 = stepHalf p t * (1 - s) by
    ring] at bound
  unfold stepCurve
  rw [stepDepth_eq p t hs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ S / (stepScale p t * Real.sqrt π))]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

/-- **The weight profile.** `0 ≤ U + h (1 - s) g ≤ 2 S δ (c exp (-a²) + a erfc (2 A - a))`. -/
theorem stepWeight_bounds (hS : 0 ≤ S) (ht : 0 < t) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ stepSpeed p S t s + p.1.depth * (1 - s) * stepShear p S t s ∧
      stepSpeed p S t s + p.1.depth * (1 - s) * stepShear p S t s ≤
        2 * S * stepScale p t * (rootPi * exp (-(stepHalf p t * (1 - s)) ^ 2) +
          stepHalf p t * (1 - s) * erfc (2 * stepHalf p t - stepHalf p t * (1 - s))) := by
  have hδ := stepScale_pos p ht
  have a0 : 0 ≤ stepHalf p t * (1 - s) := mul_nonneg (stepHalf_pos p ht).le (by linarith [hs.2])
  obtain ⟨u0, u1⟩ := stepSpeed_bounds hS ht hs
  obtain ⟨g0, g1⟩ := stepShear_bounds hS ht hs
  have y0 : 0 ≤ p.1.depth * (1 - s) := mul_nonneg p.2.depth.le (by linarith [hs.2])
  have gpos : 0 ≤ stepShear p S t s := (mul_nonneg hS (erfc_nonneg _)).trans g0
  rw [depth_eq p ht s]
  constructor
  · positivity
  · set a := stepHalf p t * (1 - s)
    have shear := mul_le_mul_of_nonneg_left g1 (by positivity : 0 ≤ 2 * stepScale p t * a)
    unfold ierfc at u1
    nlinarith

end Layer

end

end Navier.Semantics.DriftStepProfile

/-! Axiom pins. -/

/-- info: 'Navier.Semantics.DriftStepProfile.alternating_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.alternating_remainder

/-- info: 'Navier.Semantics.DriftStepProfile.slabShape_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.slabShape_split

/-- info: 'Navier.Semantics.DriftStepProfile.slabShape_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.slabShape_bracket

/-- info: 'Navier.Semantics.DriftStepProfile.slabShape_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.slabShape_remainder

/-- info: 'Navier.Semantics.DriftStepProfile.continuous_slabImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.continuous_slabImage

/-- info: 'Navier.Semantics.DriftStepProfile.slabShape_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.slabShape_continuousOn

/-- info: 'Navier.Semantics.DriftStepProfile.slabShape_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.slabShape_nonneg

/-- info: 'Navier.Semantics.DriftStepProfile.slabShape_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.slabShape_le

/-- info: 'Navier.Semantics.DriftStepProfile.gaussBracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.gaussBracket

/-- info: 'Navier.Semantics.DriftStepProfile.curveImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.curveImage

/-- info: 'Navier.Semantics.DriftStepProfile.slabCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.slabCurve

/-- info: 'Navier.Semantics.DriftStepProfile.curveImage_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.curveImage_eq

/-- info: 'Navier.Semantics.DriftStepProfile.gauss_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.gauss_anti

/-- info: 'Navier.Semantics.DriftStepProfile.gaussBracket_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.gaussBracket_antitone

/-- info: 'Navier.Semantics.DriftStepProfile.tendsto_gauss_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.tendsto_gauss_image

/-- info: 'Navier.Semantics.DriftStepProfile.gaussBracket_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.gaussBracket_tendsto

/-- info: 'Navier.Semantics.DriftStepProfile.slabCurve_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.slabCurve_split

/-- info: 'Navier.Semantics.DriftStepProfile.slabCurve_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.slabCurve_bracket

/-- info: 'Navier.Semantics.DriftStepProfile.abs_slabCurve_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.abs_slabCurve_le

/-- info: 'Navier.Semantics.DriftStepProfile.slabCurve_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.slabCurve_remainder

/-- info: 'Navier.Semantics.DriftStepProfile.slabCurve_tendstoUniformlyOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.slabCurve_tendstoUniformlyOn

/-- info: 'Navier.Semantics.DriftStepProfile.slabCurve_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.slabCurve_continuousOn

/-- info: 'Navier.Semantics.DriftStepProfile.hasDerivAt_slabImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.hasDerivAt_slabImage

/-- info: 'Navier.Semantics.DriftStepProfile.tendsto_slabImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.tendsto_slabImage

/-- info: 'Navier.Semantics.DriftStepProfile.hasDerivAt_slabShape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.hasDerivAt_slabShape

/-- info: 'Navier.Semantics.DriftStepProfile.clamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.clamp

/-- info: 'Navier.Semantics.DriftStepProfile.clamp_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.clamp_mem

/-- info: 'Navier.Semantics.DriftStepProfile.clamp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.clamp_eq

/-- info: 'Navier.Semantics.DriftStepProfile.continuous_clamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.continuous_clamp

/-- info: 'Navier.Semantics.DriftStepProfile.cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.cut

/-- info: 'Navier.Semantics.DriftStepProfile.cutSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.cutSlope

/-- info: 'Navier.Semantics.DriftStepProfile.cutCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.cutCurve

/-- info: 'Navier.Semantics.DriftStepProfile.cutThird' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.cutThird

/-- info: 'Navier.Semantics.DriftStepProfile.stepScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepScale

/-- info: 'Navier.Semantics.DriftStepProfile.stepRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepRatio

/-- info: 'Navier.Semantics.DriftStepProfile.stepDepth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepDepth

/-- info: 'Navier.Semantics.DriftStepProfile.stepShear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepShear

/-- info: 'Navier.Semantics.DriftStepProfile.stepSpeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepSpeed

/-- info: 'Navier.Semantics.DriftStepProfile.stepCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepCurve

/-- info: 'Navier.Semantics.DriftStepProfile.stepJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepJet

/-- info: 'Navier.Semantics.DriftStepProfile.stepCarry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepCarry

/-- info: 'Navier.Semantics.DriftStepProfile.stepLiftReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepLiftReal

/-- info: 'Navier.Semantics.DriftStepProfile.stepLiftImag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepLiftImag

/-- info: 'Navier.Semantics.DriftStepProfile.stepVerticalReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepVerticalReal

/-- info: 'Navier.Semantics.DriftStepProfile.stepVerticalImag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepVerticalImag

/-- info: 'Navier.Semantics.DriftStepProfile.stepRatio_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepRatio_nonneg

/-- info: 'Navier.Semantics.DriftStepProfile.stepDepth_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepDepth_mem

/-- info: 'Navier.Semantics.DriftStepProfile.continuous_stepDepth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.continuous_stepDepth

/-- info: 'Navier.Semantics.DriftStepProfile.continuous_stepShear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.continuous_stepShear

/-- info: 'Navier.Semantics.DriftStepProfile.hasDerivAt_stepSpeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.hasDerivAt_stepSpeed

/-- info: 'Navier.Semantics.DriftStepProfile.continuous_stepSpeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.continuous_stepSpeed

/-- info: 'Navier.Semantics.DriftStepProfile.continuous_stepCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.continuous_stepCurve

/-- info: 'Navier.Semantics.DriftStepProfile.continuous_stepJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.continuous_stepJet

/-- info: 'Navier.Semantics.DriftStepProfile.continuous_stepCarry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.continuous_stepCarry

/-- info: 'Navier.Semantics.DriftStepProfile.continuous_stepLiftReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.continuous_stepLiftReal

/-- info: 'Navier.Semantics.DriftStepProfile.continuous_stepLiftImag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.continuous_stepLiftImag

/-- info: 'Navier.Semantics.DriftStepProfile.continuous_stepVerticalReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.continuous_stepVerticalReal

/-- info: 'Navier.Semantics.DriftStepProfile.continuous_stepVerticalImag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.continuous_stepVerticalImag

/-- info: 'Navier.Semantics.DriftStepProfile.toL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.toL2

/-- info: 'Navier.Semantics.DriftStepProfile.continuous_memLp_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.continuous_memLp_top

/-- info: 'Navier.Semantics.DriftStepProfile.toLinf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.toLinf

/-- info: 'Navier.Semantics.DriftStepProfile.toL2_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.toL2_coe

/-- info: 'Navier.Semantics.DriftStepProfile.toLinf_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.toLinf_coe

/-- info: 'Navier.Semantics.DriftStepProfile.profileCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.profileCoefficients

/-- info: 'Navier.Semantics.DriftStepProfile.speed_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.speed_profile

/-- info: 'Navier.Semantics.DriftStepProfile.shear_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.shear_profile

/-- info: 'Navier.Semantics.DriftStepProfile.jet_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.jet_profile

/-- info: 'Navier.Semantics.DriftStepProfile.surface_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.surface_profile

/-- info: 'Navier.Semantics.DriftStepProfile.stepShear_eq_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepShear_eq_slab

/-- info: 'Navier.Semantics.DriftStepProfile.shear_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.shear_slab

/-- info: 'Navier.Semantics.DriftStepProfile.slabShear_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.slabShear_scaled

/-- info: 'Navier.Semantics.DriftStepProfile.stepScale_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepScale_pos

/-- info: 'Navier.Semantics.DriftStepProfile.stepRatio_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepRatio_pos

/-- info: 'Navier.Semantics.DriftStepProfile.stepSpeed_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepSpeed_layer

/-- info: 'Navier.Semantics.DriftStepProfile.shape_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.shape_reflect

/-- info: 'Navier.Semantics.DriftStepProfile.shape_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.shape_shift

/-- info: 'Navier.Semantics.DriftStepProfile.integral_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.integral_reflect

/-- info: 'Navier.Semantics.DriftStepProfile.integral_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.integral_shift

/-- info: 'Navier.Semantics.DriftStepProfile.slab_speed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.slab_speed_le

/-- info: 'Navier.Semantics.DriftStepProfile.slab_speed_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.slab_speed_nonneg

/-- info: 'Navier.Semantics.DriftStepProfile.slab_surface_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.slab_surface_le

/-- info: 'Navier.Semantics.DriftStepProfile.surface_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.surface_le

/-- info: 'Navier.Semantics.DriftStepProfile.hasDerivAt_stepShear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.hasDerivAt_stepShear

/-- info: 'Navier.Semantics.DriftStepProfile.integral_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.integral_layer

/-- info: 'Navier.Semantics.DriftStepProfile.setIntegral_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.setIntegral_unit

/-- info: 'Navier.Semantics.DriftStepProfile.stepHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepHalf

/-- info: 'Navier.Semantics.DriftStepProfile.stepDepth_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepDepth_eq

/-- info: 'Navier.Semantics.DriftStepProfile.depth_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.depth_eq

/-- info: 'Navier.Semantics.DriftStepProfile.stepHalf_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepHalf_pos

/-- info: 'Navier.Semantics.DriftStepProfile.stepShear_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepShear_bounds

/-- info: 'Navier.Semantics.DriftStepProfile.stepSpeed_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepSpeed_bounds

/-- info: 'Navier.Semantics.DriftStepProfile.abs_stepCurve_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.abs_stepCurve_le

/-- info: 'Navier.Semantics.DriftStepProfile.stepWeight_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepWeight_bounds
