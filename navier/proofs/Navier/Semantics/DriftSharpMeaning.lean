import Navier.Semantics.DriftSharpPort
import Navier.Semantics.DriftAssembly

/-! The words and rows of the sharp drift kernel on real numbers, and the reduction of the
step-profile premises to its checked words.

`SharpBasis` and `SharpCell` are the words of `kernel/drift/sharp/words.rs`: the lane
parameters `h, ρ, μ, g, γ, k0`, the shear `S`, the pi and moment words, the split
`d, θ, e2, ε` and the constant words `ψ, g0, f0, aa, a2, s3, s15, η`; per cell
`t0, t1, λ, a1, a*, k, r, σ` and per along-wind mode `k_J, k_C, k_s, K`. The kernel derives
`ν = μ ρ⁻¹`, `α = k0`, `q² = k0² |n|²`, `R = ρ g + γ q²`, `aJ = g0 (s15 + 6 s3 ψ)`,
`aA = g0 (6 s3 ψ + 18 + 12 ψ)`, `X = α² S² ν t1`, the majorants `Jp`, `Cp`,
`s² = 4 S² ψ² ν t1` and the strain `d (1 + θ) ν q⁴ h² / (2 θ)`. `SharpBasisRows`,
`SharpCellRows` and `SharpModeRows` are the checks of `setting.rs`, `tail.rs`, `ports.rs`,
`assembly.rs` and `definite.rs` as coded.

The analytic premises keep their exact constants: `ψ* = π^(-1/2)`, `g0* = (π / 2)^(1/4)`,
`f0* = (4 ψ* / 3)^(1/2)`, `aa* = (54 ψ*³)^(1/2)`, `a2* = 8 (√2 - 1) ψ* / 3`,
`aJ* = g0* (√15 + 6 √3 ψ*)`, `aA* = g0* (6 √3 ψ* + 18 + 12 ψ*)`, `η* = √h`, and the layer
root `δ(t)^(1/2) = (ν t)^(1/4)` (`StepAt` at one time, `ErfcProfile` for the shape). Under
`π_lo ≤ π ≤ π_hi` the constant rows put each exact constant below its word, and the root row
`σ⁴ ≥ ν t1` gives `δ(t)^(j/2) ≤ σ^j` for `t ≤ t1`; every majorant is monotone, so the premises
give the word hypotheses of `sharp_cellPort_of_checks` at `J = Jp / √h`, `Cw = Cp / √h` and
`s = k0 2 S ψ √(ν t1)`, and `SharpProfile` at `C = 1 - 2 / π_hi`, `T = 2^-128 / (64 π_lo)`
through `exp (-128) ≤ 2^-128`. -/

namespace Navier.Semantics.DriftSharpMeaning

open Set Filter MeasureTheory Real
open FreeSurfaceVertical FreeSurfaceModeFamily DriftLoad DriftPort DriftRows DriftSharpPort
open DriftRelaxation DriftGalerkin DefiniteCertificate DriftSharp DriftAssembly

set_option autoImplicit false

noncomputable section

/-! ### The words -/

/-- The basis words of `SharpBasisV1` as real numbers: the lane parameters `h, ρ, μ, g, γ, k0`
in that order, the shear word `S`, the pi words, the moment words `lower k m ≤ F_m (k / 5) ≤
upper k m`, the split `d` (`budget`), `θ` (`young`), `e2` (`surface`), `ε` (`spent`) and the
constant words `ψ` (`inverse_root_pi`), `g0`, `f0`, `aa`, `a2`, `s3`, `s15`, `η`. -/
structure SharpBasis where
  parameters : Fin 6 → ℝ
  shear : ℝ
  piLower : ℝ
  piUpper : ℝ
  lower : ℕ → ℕ → ℝ
  upper : ℕ → ℕ → ℝ
  budget : ℝ
  young : ℝ
  surface : ℝ
  spent : ℝ
  psi : ℝ
  g0 : ℝ
  f0 : ℝ
  aa : ℝ
  a2 : ℝ
  rootThree : ℝ
  rootFifteen : ℝ
  rootDepth : ℝ

/-- The words of one cell of `SharpCellWordsV1` as real numbers: `t0, t1`, `λ`, the amplitude
`a1` (`scale`), `a*` (`norm`), `k` (`relaxed`), `r` (`remote`), `σ` (`root`), and per catalogue
mode the rate words `k_J, k_C, k_s, K`; those of the crosswind mode `1` are not read. -/
structure SharpCell where
  start : ℝ
  stop : ℝ
  lam : ℝ
  scale : ℝ
  norm : ℝ
  relaxed : ℝ
  remote : ℝ
  root : ℝ
  jet : Fin 3 → ℝ
  coupling : Fin 3 → ℝ
  surface : Fin 3 → ℝ
  rate : Fin 3 → ℝ

namespace SharpBasis

variable (b : SharpBasis)

/-- `h`. -/
def depth : ℝ := b.parameters 0
/-- `ρ`. -/
def density : ℝ := b.parameters 1
/-- `μ`. -/
def viscosity : ℝ := b.parameters 2
/-- `g`. -/
def gravity : ℝ := b.parameters 3
/-- `γ`. -/
def tension : ℝ := b.parameters 4
/-- `k0`, which is also `α` of both along-wind modes. -/
def base : ℝ := b.parameters 5
/-- `ν = μ ρ⁻¹`. -/
def kinematic : ℝ := b.viscosity * b.density⁻¹
/-- `q² = k0² |n|²` of the mode with integer wavevector `n`. -/
def waveSq (k : Frequency) : ℝ := b.base ^ 2 * waveSquare k
/-- `R = ρ g + γ q²`. -/
def restoring (k : Frequency) : ℝ := b.density * b.gravity + b.tension * b.waveSq k
/-- `aJ = g0 (s15 + 6 s3 ψ)`. -/
def jetConstant : ℝ := b.g0 * (b.rootFifteen + 6 * (b.rootThree * b.psi))
/-- `aA = g0 (6 s3 ψ + 18 + 12 ψ)`. -/
def liftConstant : ℝ := b.g0 * (6 * (b.rootThree * b.psi) + 18 + 12 * b.psi)
/-- The strain term of S2, `d (1 + θ) ν q⁴ h² / 2 θ⁻¹`. -/
def strain (k : Frequency) : ℝ :=
  b.budget * (1 + b.young) * b.kinematic * (b.waveSq k ^ 2 * b.depth ^ 2) / 2 * b.young⁻¹
/-- The norm constant `C = 1 - 2 / π_hi` of `SharpProfile`. -/
def normConstant : ℝ := 1 - 2 / b.piUpper
/-- The tail constant `T = 2^-128 / (64 π_lo)` of `SharpProfile`. -/
def tailConstant : ℝ := (2 ^ 128 : ℝ)⁻¹ / (64 * b.piLower)

end SharpBasis

/-- `X = α² S² ν t1` (`drive`). -/
def drive (b : SharpBasis) (w : SharpCell) : ℝ :=
  b.base ^ 2 * b.shear ^ 2 * (b.kinematic * w.stop)

/-- `Jp = S (aJ σ⁷ / h³ + q² f0 σ⁵)`. -/
def jetMajorant (b : SharpBasis) (w : SharpCell) (k : Frequency) : ℝ :=
  b.shear * (b.jetConstant * w.root ^ 7 * (b.depth ^ 3)⁻¹ + b.waveSq k * b.f0 * w.root ^ 5)

/-- `Cp = ν S (q² g0 σ + (aA σ³ + q² aJ σ⁷) / h³) + ν S q² η (q² σ⁴ + 24 ψ σ⁶ / h³)
+ α S² (aa σ⁹ / h³ + q² η a2 σ⁶)`. -/
def liftMajorant (b : SharpBasis) (w : SharpCell) (k : Frequency) : ℝ :=
  b.kinematic * b.shear * (b.waveSq k * b.g0 * w.root +
      (b.liftConstant * w.root ^ 3 + b.waveSq k * b.jetConstant * w.root ^ 7) * (b.depth ^ 3)⁻¹) +
    b.kinematic * b.shear * b.waveSq k * b.rootDepth *
      (b.waveSq k * w.root ^ 4 + 24 * b.psi * w.root ^ 6 * (b.depth ^ 3)⁻¹) +
    b.base * b.shear ^ 2 * (b.aa * w.root ^ 9 * (b.depth ^ 3)⁻¹ +
      b.waveSq k * b.rootDepth * b.a2 * w.root ^ 6)

/-- `s² = 4 S² ψ² ν t1`. -/
def speedSquare (b : SharpBasis) (w : SharpCell) : ℝ :=
  4 * (b.shear ^ 2 * b.psi ^ 2 * b.kinematic * w.stop)

/-- The model layer scale `δ₁ = k0 √(ν t1)`. -/
def layerScale (b : SharpBasis) (w : SharpCell) : ℝ := b.base * Real.sqrt (b.kinematic * w.stop)

/-- The model surface word `s = k0 2 S ψ √(ν t1)`. -/
def speedWord (b : SharpBasis) (w : SharpCell) : ℝ :=
  b.base * (2 * b.shear * b.psi * Real.sqrt (b.kinematic * w.stop))

/-- The native jet word `J = Jp / √h`. -/
def jetNative (b : SharpBasis) (w : SharpCell) (k : Frequency) : ℝ :=
  jetMajorant b w k / Real.sqrt b.depth

/-- The native lift word `Cw = Cp / √h`. -/
def liftNative (b : SharpBasis) (w : SharpCell) (k : Frequency) : ℝ :=
  liftMajorant b w k / Real.sqrt b.depth

/-! ### The rows as coded -/

/-- The basis rows of `setting.rs` and `ports.rs` (`setting`, `split`, `constants`): positive
finite words, ordered pi words, `d (1 + θ) + e2 ≤ ε`, `2 ε ≤ 1`, and the power checks
`word ^ n * factor ≥ target` of the constants. -/
structure SharpBasisRows (b : SharpBasis) : Prop where
  parameters : ∀ i, 0 < b.parameters i
  shearWord : 0 < b.shear
  piLowerWord : 0 < b.piLower
  piUpperWord : 0 < b.piUpper
  piOrder : b.piLower ≤ b.piUpper
  budgetWord : 0 < b.budget
  youngWord : 0 < b.young
  surfaceWord : 0 < b.surface
  spentWord : 0 < b.spent
  within : b.budget * (1 + b.young) + b.surface ≤ b.spent
  half : 2 * b.spent ≤ 1
  psiWord : 0 < b.psi
  g0Word : 0 < b.g0
  f0Word : 0 < b.f0
  aaWord : 0 < b.aa
  a2Word : 0 < b.a2
  threeWord : 0 < b.rootThree
  fifteenWord : 0 < b.rootFifteen
  depthWord : 0 < b.rootDepth
  psiRow : 1 ≤ b.psi ^ 2 * b.piLower
  g0Row : b.piUpper ≤ b.g0 ^ 4 * 2
  f0Row : 4 * b.psi ≤ b.f0 ^ 2 * 3
  aaRow : 54 * b.psi ^ 3 ≤ b.aa ^ 2
  a2Row : 128 * b.psi ^ 2 ≤ (3 * b.a2 + 8 * b.psi) ^ 2
  threeRow : 3 ≤ b.rootThree ^ 2
  fifteenRow : 15 ≤ b.rootFifteen ^ 2
  depthRow : b.depth ≤ b.rootDepth ^ 2

/-- The cell rows of `setting.rs` (`instant`), `assembly.rs`, `definite.rs` and `tail.rs`
(`relaxation_rows`), in refusal order: the cell words, the interval, the window
`256 ν t1 ≤ h²`, the scale `a1² ≥ X`, the moment order, the enclosure of the box, its
certificate, the norm, margin, TAIL, remote and root rows. -/
structure SharpCellRows (b : SharpBasis) (w : SharpCell) (cert : Certificate) : Prop where
  startWord : 0 ≤ w.start
  stopWord : 0 < w.stop
  lamWord : 0 < w.lam
  scaleWord : 0 < w.scale
  normWord : 0 < w.norm
  relaxedWord : 0 < w.relaxed
  remoteWord : 0 < w.remote
  rootWord : 0 < w.root
  interval : w.start < w.stop
  window : 256 * (b.kinematic * w.stop) ≤ b.depth ^ 2
  scale : drive b w ≤ w.scale ^ 2
  ordered : ∀ k ≤ 80, ∀ m < 3, b.lower k m ≤ b.upper k m
  enclosure : EnclosureRows 80 cert b.lower b.upper w.lam w.scale b.budget w.stop
  definite : cert.Checks 81
  norm : b.piUpper * w.scale ^ 2 ≤ 4 * (b.piUpper * w.norm ^ 2) + 2 * w.scale ^ 2
  margin : w.norm * w.stop < 150 * b.budget
  tail : w.stop * (w.relaxed + w.norm) ^ 2 + w.relaxed * (w.norm * w.stop) +
      150 * b.budget * w.lam ≤ 150 * b.budget * w.relaxed + w.lam * (w.norm * w.stop)
  remote : drive b w / 2 ^ 128 ≤ 64 * (b.piLower * w.remote ^ 2)
  root : b.kinematic * w.stop ≤ (w.root ^ 2) ^ 2

/-- The rows of one along-wind mode of `tail.rs` (`rate_row`) and `ports.rs` (`port_rows`): the
positive words `K, k_J, k_C, k_s`, the port rows in physical form `α⁴ Jp⁴ ≤ k_J⁴ q²`,
`α² ρ Cp² ≤ 4 k_C² q² R`, `μ² α⁴ q² (s²)² ≤ 64 e2² R² k_s²`, and the rate row
`K ≥ k + r + strain + k_J + k_C + k_s`. -/
structure SharpModeRows (b : SharpBasis) (w : SharpCell) (k : Frequency) (kJ kC ks K : ℝ) :
    Prop where
  rateWord : 0 < K
  jetWord : 0 < kJ
  couplingWord : 0 < kC
  surfaceWord : 0 < ks
  jet : (b.base * jetMajorant b w k) ^ 4 ≤ kJ ^ 4 * b.waveSq k
  lift : b.base ^ 2 * b.density * liftMajorant b w k ^ 2 ≤ 4 * (kC ^ 2 * b.waveSq k * b.restoring k)
  surface : (b.viscosity * b.base ^ 2) ^ 2 * b.waveSq k * speedSquare b w ^ 2 ≤
    64 * (b.surface * b.restoring k * ks) ^ 2
  rate : w.relaxed + w.remote + b.strain k + kJ + kC + ks ≤ K

/-! ### The exact constants and the analytic premises -/

/-- `ψ* = π^(-1/2)`. -/
def psiStar : ℝ := (Real.sqrt π)⁻¹
/-- `g0* = (π / 2)^(1/4)`. -/
def g0Star : ℝ := Real.sqrt (Real.sqrt (π / 2))
/-- `f0* = (4 / (3 √π))^(1/2)`. -/
def f0Star : ℝ := Real.sqrt (4 * psiStar / 3)
/-- `aa* = 12 √(3 √π / 8) / π = (54 π^(-3/2))^(1/2)`. -/
def aaStar : ℝ := Real.sqrt (54 * psiStar ^ 3)
/-- `a2* = 8 (√2 - 1) / (3 √π)`. -/
def a2Star : ℝ := 8 * (Real.sqrt 2 - 1) * psiStar / 3
/-- `aJ* = (π / 2)^(1/4) (√15 + 6 √3 / √π)`. -/
def jetStar : ℝ := g0Star * (Real.sqrt 15 + 6 * (Real.sqrt 3 * psiStar))
/-- `aA* = (π / 2)^(1/4) (6 √3 / √π + 18 + 12 / √π)`. -/
def liftStar : ℝ := g0Star * (6 * (Real.sqrt 3 * psiStar) + 18 + 12 * psiStar)
/-- The layer root `δ(t)^(1/2) = (ν t)^(1/4)` of the layer scale `δ = √(ν t)`. -/
def layerRoot (ν t : ℝ) : ℝ := Real.sqrt (Real.sqrt (ν * t))

/-- The jet power sum at time `t` with exact constants, `S (aJ* δ^(7/2) / h³ + q² f0* δ^(5/2))`. -/
def jetExact (b : SharpBasis) (k : Frequency) (t : ℝ) : ℝ :=
  b.shear * (jetStar * layerRoot b.kinematic t ^ 7 * (b.depth ^ 3)⁻¹ +
    b.waveSq k * f0Star * layerRoot b.kinematic t ^ 5)

/-- The four lift power sums at time `t` with exact constants and `α = k0 n_x`. -/
def liftExact (b : SharpBasis) (k : Frequency) (t : ℝ) : ℝ :=
  b.kinematic * b.shear * (b.waveSq k * g0Star * layerRoot b.kinematic t +
      (liftStar * layerRoot b.kinematic t ^ 3 +
        b.waveSq k * jetStar * layerRoot b.kinematic t ^ 7) * (b.depth ^ 3)⁻¹) +
    b.kinematic * b.shear * b.waveSq k * Real.sqrt b.depth *
      (b.waveSq k * layerRoot b.kinematic t ^ 4 +
        24 * psiStar * layerRoot b.kinematic t ^ 6 * (b.depth ^ 3)⁻¹) +
    b.base * windWave k * b.shear ^ 2 * (aaStar * layerRoot b.kinematic t ^ 9 * (b.depth ^ 3)⁻¹ +
      b.waveSq k * Real.sqrt b.depth * a2Star * layerRoot b.kinematic t ^ 6)

/-- The step profile at time `t`, at the point `p` and mode `k`: the native jet and lift norms
of the coefficients `c`, times `√h`, are below the power sums with exact constants, and the
model surface speed is below `k0 U_s`, `U_s = 2 S √(ν t / π)`. -/
structure StepAt (p : Point) (k : Frequency) (b : SharpBasis) (c : DriftCoefficients) (t : ℝ) :
    Prop where
  jetBound : Real.sqrt b.depth * ‖jetKernel p k (DriftLoad.jet c)‖ ≤ jetExact b k t
  liftBound : Real.sqrt b.depth * liftNorm p k (DriftLoad.lift c) ≤ liftExact b k t
  speedBound : |DriftLoad.surface c| ≤ b.base * (2 * b.shear * Real.sqrt (b.kinematic * t / π))

/-- The shape `γ = erfc (· / 2)` of the step layer: continuous on `[0, 16]`, the near moment
`∫_0^16 x γ² ≤ 1 - 2 / π`, every far moment `∫_16^X x γ² ≤ exp (-128) / (64 π)`, and the
moment words enclose the nodal moments `F_m (k / 5)`. -/
structure ErfcProfile (γ : ℝ → ℝ) (lo hi : ℕ → ℕ → ℝ) : Prop where
  continuous : ContinuousOn γ (Icc 0 16)
  near : ∫ x in (0 : ℝ)..16, x * γ x ^ 2 ≤ 1 - 2 / π
  far : ∀ X, 16 ≤ X → ∫ x in (16 : ℝ)..X, x * γ x ^ 2 ≤ Real.exp (-128) / (64 * π)
  moments : MomentPremise γ 80 16 lo hi

/-! ### Word algebra -/

/-- Pi words below and above the Mathlib decimals enclose `π`. -/
theorem pi_words_of_decimal {lo hi : ℝ} (below : lo ≤ 3.14159265358979323846)
    (above : 3.14159265358979323847 ≤ hi) : lo ≤ π ∧ π ≤ hi :=
  ⟨below.trans Real.pi_gt_d20.le, Real.pi_lt_d20.le.trans above⟩

/-- `ψ* ≥ 0`. -/
theorem psiStar_nonneg : 0 ≤ psiStar := inv_nonneg.2 (Real.sqrt_nonneg _)

section Constants

variable {b : SharpBasis} (rows : SharpBasisRows b)
include rows

/-- `ψ² π_lo ≥ 1` and `π_lo ≤ π` give `ψ* = π^(-1/2) ≤ ψ`. -/
theorem psiStar_le (pi : b.piLower ≤ π ∧ π ≤ b.piUpper) : psiStar ≤ b.psi := by
  have root := Real.sqrt_pos.2 Real.pi_pos
  have square : 1 ≤ b.psi ^ 2 * π :=
    rows.psiRow.trans (mul_le_mul_of_nonneg_left pi.1 (sq_nonneg _))
  have product : 1 ≤ b.psi * Real.sqrt π := by
    have e : (b.psi * Real.sqrt π) ^ 2 = b.psi ^ 2 * π := by
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
    nlinarith [mul_pos rows.psiWord root]
  rw [psiStar, inv_eq_one_div, div_le_iff₀ root]
  exact product

/-- `2 g0⁴ ≥ π_hi ≥ π` gives `g0* = (π / 2)^(1/4) ≤ g0`. -/
theorem g0Star_le (pi : b.piLower ≤ π ∧ π ≤ b.piUpper) : g0Star ≤ b.g0 := by
  have fourth : π / 2 ≤ (b.g0 ^ 2) ^ 2 := by nlinarith [rows.g0Row, pi.2]
  have inner : Real.sqrt (π / 2) ≤ b.g0 ^ 2 := by
    calc Real.sqrt (π / 2) ≤ Real.sqrt ((b.g0 ^ 2) ^ 2) := Real.sqrt_le_sqrt fourth
      _ = b.g0 ^ 2 := Real.sqrt_sq (sq_nonneg _)
  calc g0Star ≤ Real.sqrt (b.g0 ^ 2) := Real.sqrt_le_sqrt inner
    _ = b.g0 := Real.sqrt_sq rows.g0Word.le

/-- `3 f0² ≥ 4 ψ ≥ 4 ψ*` gives `f0* ≤ f0`. -/
theorem f0Star_le (pi : b.piLower ≤ π ∧ π ≤ b.piUpper) : f0Star ≤ b.f0 := by
  have bound : 4 * psiStar / 3 ≤ b.f0 ^ 2 := by
    have := psiStar_le rows pi
    linarith [rows.f0Row]
  calc f0Star ≤ Real.sqrt (b.f0 ^ 2) := Real.sqrt_le_sqrt bound
    _ = b.f0 := Real.sqrt_sq rows.f0Word.le

/-- `aa² ≥ 54 ψ³ ≥ 54 ψ*³` gives `aa* ≤ aa`. -/
theorem aaStar_le (pi : b.piLower ≤ π ∧ π ≤ b.piUpper) : aaStar ≤ b.aa := by
  have cube : psiStar ^ 3 ≤ b.psi ^ 3 := pow_le_pow_left₀ psiStar_nonneg (psiStar_le rows pi) 3
  have bound : 54 * psiStar ^ 3 ≤ b.aa ^ 2 := by linarith [rows.aaRow]
  calc aaStar ≤ Real.sqrt (b.aa ^ 2) := Real.sqrt_le_sqrt bound
    _ = b.aa := Real.sqrt_sq rows.aaWord.le

/-- `(3 a2 + 8 ψ)² ≥ 128 ψ²` gives `a2 ≥ 8 (√2 - 1) ψ / 3 ≥ a2*`. -/
theorem a2Star_le (pi : b.piLower ≤ π ∧ π ≤ b.piUpper) : a2Star ≤ b.a2 := by
  have two := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have root : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have ψ := rows.psiWord
  have a := rows.a2Word
  have lower : 8 * Real.sqrt 2 * b.psi ≤ 3 * b.a2 + 8 * b.psi := by
    by_contra above
    push Not at above
    have positive : 0 < 3 * b.a2 + 8 * b.psi := by linarith
    have : (3 * b.a2 + 8 * b.psi) ^ 2 < (8 * Real.sqrt 2 * b.psi) ^ 2 :=
      pow_lt_pow_left₀ above positive.le (by norm_num)
    nlinarith [rows.a2Row]
  have star := psiStar_le rows pi
  unfold a2Star
  nlinarith [mul_le_mul_of_nonneg_left star (sub_nonneg.mpr root)]

/-- `s3² ≥ 3` gives `√3 ≤ s3`. -/
theorem rootThree_le : Real.sqrt 3 ≤ b.rootThree := by
  calc Real.sqrt 3 ≤ Real.sqrt (b.rootThree ^ 2) := Real.sqrt_le_sqrt rows.threeRow
    _ = b.rootThree := Real.sqrt_sq rows.threeWord.le

/-- `s15² ≥ 15` gives `√15 ≤ s15`. -/
theorem rootFifteen_le : Real.sqrt 15 ≤ b.rootFifteen := by
  calc Real.sqrt 15 ≤ Real.sqrt (b.rootFifteen ^ 2) := Real.sqrt_le_sqrt rows.fifteenRow
    _ = b.rootFifteen := Real.sqrt_sq rows.fifteenWord.le

/-- `η² ≥ h` gives `√h ≤ η`. -/
theorem rootDepth_le : Real.sqrt b.depth ≤ b.rootDepth := by
  calc Real.sqrt b.depth ≤ Real.sqrt (b.rootDepth ^ 2) := Real.sqrt_le_sqrt rows.depthRow
    _ = b.rootDepth := Real.sqrt_sq rows.depthWord.le

/-- The exact jet constant is below its word: `aJ* ≤ aJ`. -/
theorem jetStar_le (pi : b.piLower ≤ π ∧ π ≤ b.piUpper) : jetStar ≤ b.jetConstant := by
  have := psiStar_le rows pi
  have := psiStar_nonneg
  have := g0Star_le rows pi
  have := rootThree_le rows
  have := rootFifteen_le rows
  have g0 : 0 ≤ g0Star := Real.sqrt_nonneg _
  have s3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have s15 : 0 ≤ Real.sqrt 15 := Real.sqrt_nonneg _
  have := rows.g0Word
  have := rows.threeWord
  have := rows.psiWord
  unfold jetStar SharpBasis.jetConstant
  gcongr

/-- The exact lift constant is below its word: `aA* ≤ aA`. -/
theorem liftStar_le (pi : b.piLower ≤ π ∧ π ≤ b.piUpper) :
    liftStar ≤ b.liftConstant := by
  have := psiStar_le rows pi
  have := psiStar_nonneg
  have := g0Star_le rows pi
  have := rootThree_le rows
  have g0 : 0 ≤ g0Star := Real.sqrt_nonneg _
  have s3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have := rows.g0Word
  have := rows.threeWord
  have := rows.psiWord
  unfold liftStar SharpBasis.liftConstant
  gcongr

end Constants

/-- The root row bounds the layer root on the cell: `ν t ≤ σ⁴` gives `(ν t)^(1/4) ≤ σ`. -/
theorem layerRoot_le {ν t σ : ℝ} (hσ : 0 ≤ σ) (row : ν * t ≤ (σ ^ 2) ^ 2) : layerRoot ν t ≤ σ := by
  unfold layerRoot
  calc Real.sqrt (Real.sqrt (ν * t)) ≤ Real.sqrt (Real.sqrt ((σ ^ 2) ^ 2)) :=
        Real.sqrt_le_sqrt (Real.sqrt_le_sqrt row)
    _ = σ := by rw [Real.sqrt_sq (sq_nonneg σ), Real.sqrt_sq hσ]

/-- The layer root is nonnegative. -/
theorem layerRoot_nonneg (ν t : ℝ) : 0 ≤ layerRoot ν t := Real.sqrt_nonneg _

/-- The jet constant word is positive. -/
theorem SharpBasisRows.jetConstant_pos {b : SharpBasis} (rows : SharpBasisRows b) :
    0 < b.jetConstant := by
  have := rows.g0Word
  have := rows.threeWord
  have := rows.psiWord
  have := rows.fifteenWord
  unfold SharpBasis.jetConstant
  positivity

/-- The lift constant word is positive. -/
theorem SharpBasisRows.liftConstant_pos {b : SharpBasis} (rows : SharpBasisRows b) :
    0 < b.liftConstant := by
  have := rows.g0Word
  have := rows.threeWord
  have := rows.psiWord
  unfold SharpBasis.liftConstant
  positivity

section Reduction

variable {b : SharpBasis} {w : SharpCell} {cert : Certificate}
variable (basis : SharpBasisRows b) (cell : SharpCellRows b w cert)
variable (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)

private theorem kinematic_pos (basis : SharpBasisRows b) : 0 < b.kinematic :=
  mul_pos (basis.parameters 2) (inv_pos.2 (basis.parameters 1))

include basis cell in
private theorem root_on_cell {t : ℝ} (ht : t ≤ w.stop) : layerRoot b.kinematic t ≤ w.root :=
  layerRoot_le cell.rootWord.le
    ((mul_le_mul_of_nonneg_left ht (kinematic_pos basis).le).trans cell.root)

include basis cell pi in
/-- The jet power sum with exact constants at `t ≤ t1` is below the word majorant `Jp`. -/
theorem jetExact_le (k : Frequency) {t : ℝ} (ht : t ≤ w.stop) :
    jetExact b k t ≤ jetMajorant b w k := by
  have ρ := root_on_cell basis cell ht
  have := layerRoot_nonneg b.kinematic t
  have := jetStar_le basis pi
  have := f0Star_le basis pi
  have : 0 ≤ jetStar := mul_nonneg (Real.sqrt_nonneg _)
    (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num)
      (mul_nonneg (Real.sqrt_nonneg _) psiStar_nonneg)))
  have : 0 ≤ f0Star := Real.sqrt_nonneg _
  have : 0 ≤ b.waveSq k := mul_nonneg (sq_nonneg _) (waveSquare_pos k).le
  have : 0 ≤ (b.depth ^ 3)⁻¹ := inv_nonneg.2 (pow_nonneg (basis.parameters 0).le 3)
  have := basis.shearWord
  have := basis.jetConstant_pos
  have := basis.f0Word
  have := cell.rootWord
  unfold jetExact jetMajorant
  gcongr

include basis cell pi in
/-- The lift power sums with exact constants at `t ≤ t1` are below the word majorant `Cp`, for
an along-wind mode `n_x = 1`. -/
theorem liftExact_le (k : Frequency) (wind : windWave k = 1) {t : ℝ} (ht : t ≤ w.stop) :
    liftExact b k t ≤ liftMajorant b w k := by
  have ρ := root_on_cell basis cell ht
  have := layerRoot_nonneg b.kinematic t
  have := g0Star_le basis pi
  have := liftStar_le basis pi
  have := jetStar_le basis pi
  have := psiStar_le basis pi
  have := aaStar_le basis pi
  have := a2Star_le basis pi
  have := rootDepth_le basis
  have := psiStar_nonneg
  have : 0 ≤ g0Star := Real.sqrt_nonneg _
  have : 0 ≤ jetStar := mul_nonneg (Real.sqrt_nonneg _)
    (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num)
      (mul_nonneg (Real.sqrt_nonneg _) psiStar_nonneg)))
  have : 0 ≤ liftStar := mul_nonneg (Real.sqrt_nonneg _)
    (by have := Real.sqrt_nonneg 3; positivity)
  have : 0 ≤ aaStar := Real.sqrt_nonneg _
  have : 0 ≤ a2Star := by
    have : 1 ≤ Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num)
    unfold a2Star
    have := mul_nonneg (sub_nonneg.mpr this) psiStar_nonneg
    linarith
  have : 0 ≤ Real.sqrt b.depth := Real.sqrt_nonneg _
  have : 0 ≤ b.waveSq k := mul_nonneg (sq_nonneg _) (waveSquare_pos k).le
  have : 0 ≤ (b.depth ^ 3)⁻¹ := inv_nonneg.2 (pow_nonneg (basis.parameters 0).le 3)
  have := basis.shearWord
  have := kinematic_pos basis
  have := basis.parameters 5
  have := basis.jetConstant_pos
  have := basis.liftConstant_pos
  have := basis.g0Word
  have := basis.aaWord
  have := basis.a2Word
  have := basis.psiWord
  have := basis.depthWord
  have := cell.rootWord
  unfold liftExact liftMajorant SharpBasis.base at *
  rw [wind, mul_one]
  gcongr

include basis cell pi in
/-- **Jet word.** The step premise at `t ≤ t1` gives the native jet word `Jp / √h`. -/
theorem jet_word_of_step {p : Point} {k : Frequency} {c : DriftCoefficients} {t : ℝ}
    (step : StepAt p k b c t) (ht : t ≤ w.stop) :
    ‖jetKernel p k (DriftLoad.jet c)‖ ≤ jetNative b w k := by
  have root : 0 < Real.sqrt b.depth := Real.sqrt_pos.2 (basis.parameters 0)
  unfold jetNative
  rw [le_div_iff₀ root, mul_comm]
  exact step.jetBound.trans (jetExact_le basis cell pi k ht)

include basis cell pi in
/-- **Lift word.** The step premise at `t ≤ t1` gives the native lift word `Cp / √h` for an
along-wind mode. -/
theorem lift_word_of_step {p : Point} {k : Frequency} (wind : windWave k = 1)
    {c : DriftCoefficients} {t : ℝ} (step : StepAt p k b c t) (ht : t ≤ w.stop) :
    liftNorm p k (DriftLoad.lift c) ≤ liftNative b w k := by
  have root : 0 < Real.sqrt b.depth := Real.sqrt_pos.2 (basis.parameters 0)
  unfold liftNative
  rw [le_div_iff₀ root, mul_comm]
  exact step.liftBound.trans (liftExact_le basis cell pi k wind ht)

include basis pi in
/-- **Surface word.** `|k0 U_s (t)| ≤ k0 2 S √(ν t / π) ≤ k0 2 S ψ √(ν t1)` for `t ≤ t1`. -/
theorem surface_word_of_step {p : Point} {k : Frequency} {c : DriftCoefficients} {t : ℝ}
    (step : StepAt p k b c t) (ht : t ≤ w.stop) :
    |DriftLoad.surface c| ≤ speedWord b w := by
  have ν := kinematic_pos basis
  have speed : Real.sqrt (b.kinematic * t / π) ≤ b.psi * Real.sqrt (b.kinematic * w.stop) := by
    rw [Real.sqrt_div' _ Real.pi_pos.le, div_eq_mul_inv, mul_comm]
    have star : (Real.sqrt π)⁻¹ ≤ b.psi := psiStar_le basis pi
    have later : Real.sqrt (b.kinematic * t) ≤ Real.sqrt (b.kinematic * w.stop) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht ν.le)
    exact mul_le_mul star later (Real.sqrt_nonneg _) basis.psiWord.le
  refine step.speedBound.trans ?_
  unfold speedWord
  have := basis.parameters 5
  have := basis.shearWord
  unfold SharpBasis.base at *
  nlinarith [mul_le_mul_of_nonneg_left speed
    (mul_nonneg (basis.parameters 5).le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) this.le))]

end Reduction

/-- `exp (-128) ≤ 2^-128`, from `2 ≤ e`. -/
theorem exp_neg_le_two_pow : Real.exp (-128) ≤ (2 ^ 128 : ℝ)⁻¹ := by
  rw [Real.exp_neg]
  apply inv_anti₀ (by positivity)
  have e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ 128 ≤ Real.exp 1 ^ 128 := pow_le_pow_left₀ (by norm_num) e 128
    _ = Real.exp 128 := by rw [← Real.exp_nat_mul]; norm_num

/-- **The profile words.** The exact near and far moments of the shape with `π_lo ≤ π ≤ π_hi`
give `SharpProfile` at `C = 1 - 2 / π_hi` and `T = 2^-128 / (64 π_lo)`. -/
theorem sharpProfile_of_erfc {b : SharpBasis} {γ : ℝ → ℝ} (basis : SharpBasisRows b)
    (pi : b.piLower ≤ π ∧ π ≤ b.piUpper) (profile : ErfcProfile γ b.lower b.upper) :
    SharpProfile γ 16 b.normConstant b.tailConstant where
  continuous := profile.continuous
  near := by
    refine profile.near.trans ?_
    unfold SharpBasis.normConstant
    have : 2 / b.piUpper ≤ 2 / π :=
      div_le_div_of_nonneg_left (by norm_num) Real.pi_pos pi.2
    linarith
  far X hX := by
    refine (profile.far X hX).trans ?_
    unfold SharpBasis.tailConstant
    have lower := basis.piLowerWord
    calc Real.exp (-128) / (64 * π) ≤ (2 ^ 128 : ℝ)⁻¹ / (64 * π) :=
          div_le_div_of_nonneg_right exp_neg_le_two_pow (by positivity [Real.pi_pos])
      _ ≤ (2 ^ 128 : ℝ)⁻¹ / (64 * b.piLower) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left pi.1 (by norm_num))

end

end Navier.Semantics.DriftSharpMeaning

/-! Axiom pins. -/

/-- info: 'Navier.Semantics.DriftSharpMeaning.SharpBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.SharpBasis

/-- info: 'Navier.Semantics.DriftSharpMeaning.SharpCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.SharpCell

/-- info: 'Navier.Semantics.DriftSharpMeaning.SharpBasis.depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.SharpBasis.depth

/-- info: 'Navier.Semantics.DriftSharpMeaning.SharpBasis.density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.SharpBasis.density

/-- info: 'Navier.Semantics.DriftSharpMeaning.SharpBasis.viscosity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.SharpBasis.viscosity

/-- info: 'Navier.Semantics.DriftSharpMeaning.SharpBasis.gravity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.SharpBasis.gravity

/-- info: 'Navier.Semantics.DriftSharpMeaning.SharpBasis.tension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.SharpBasis.tension

/-- info: 'Navier.Semantics.DriftSharpMeaning.SharpBasis.base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.SharpBasis.base

/-- info: 'Navier.Semantics.DriftSharpMeaning.SharpBasis.kinematic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.SharpBasis.kinematic

/-- info: 'Navier.Semantics.DriftSharpMeaning.SharpBasis.waveSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.SharpBasis.waveSq

/-- info: 'Navier.Semantics.DriftSharpMeaning.SharpBasis.restoring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.SharpBasis.restoring

/-- info: 'Navier.Semantics.DriftSharpMeaning.SharpBasis.jetConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.SharpBasis.jetConstant

/-- info: 'Navier.Semantics.DriftSharpMeaning.SharpBasis.liftConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.SharpBasis.liftConstant

/-- info: 'Navier.Semantics.DriftSharpMeaning.SharpBasis.strain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.SharpBasis.strain

/-- info: 'Navier.Semantics.DriftSharpMeaning.SharpBasis.normConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.SharpBasis.normConstant

/-- info: 'Navier.Semantics.DriftSharpMeaning.SharpBasis.tailConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.SharpBasis.tailConstant

/-- info: 'Navier.Semantics.DriftSharpMeaning.drive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.drive

/-- info: 'Navier.Semantics.DriftSharpMeaning.jetMajorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.jetMajorant

/-- info: 'Navier.Semantics.DriftSharpMeaning.liftMajorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.liftMajorant

/-- info: 'Navier.Semantics.DriftSharpMeaning.speedSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.speedSquare

/-- info: 'Navier.Semantics.DriftSharpMeaning.layerScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.layerScale

/-- info: 'Navier.Semantics.DriftSharpMeaning.speedWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.speedWord

/-- info: 'Navier.Semantics.DriftSharpMeaning.jetNative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.jetNative

/-- info: 'Navier.Semantics.DriftSharpMeaning.liftNative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.liftNative

/-- info: 'Navier.Semantics.DriftSharpMeaning.SharpBasisRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.SharpBasisRows

/-- info: 'Navier.Semantics.DriftSharpMeaning.SharpCellRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.SharpCellRows

/-- info: 'Navier.Semantics.DriftSharpMeaning.SharpModeRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.SharpModeRows

/-- info: 'Navier.Semantics.DriftSharpMeaning.psiStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.psiStar

/-- info: 'Navier.Semantics.DriftSharpMeaning.g0Star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.g0Star

/-- info: 'Navier.Semantics.DriftSharpMeaning.f0Star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.f0Star

/-- info: 'Navier.Semantics.DriftSharpMeaning.aaStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.aaStar

/-- info: 'Navier.Semantics.DriftSharpMeaning.a2Star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.a2Star

/-- info: 'Navier.Semantics.DriftSharpMeaning.jetStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.jetStar

/-- info: 'Navier.Semantics.DriftSharpMeaning.liftStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.liftStar

/-- info: 'Navier.Semantics.DriftSharpMeaning.layerRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.layerRoot

/-- info: 'Navier.Semantics.DriftSharpMeaning.jetExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.jetExact

/-- info: 'Navier.Semantics.DriftSharpMeaning.liftExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.liftExact

/-- info: 'Navier.Semantics.DriftSharpMeaning.StepAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.StepAt

/-- info: 'Navier.Semantics.DriftSharpMeaning.ErfcProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.ErfcProfile

/-- info: 'Navier.Semantics.DriftSharpMeaning.pi_words_of_decimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.pi_words_of_decimal

/-- info: 'Navier.Semantics.DriftSharpMeaning.psiStar_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.psiStar_nonneg

/-- info: 'Navier.Semantics.DriftSharpMeaning.psiStar_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.psiStar_le

/-- info: 'Navier.Semantics.DriftSharpMeaning.g0Star_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.g0Star_le

/-- info: 'Navier.Semantics.DriftSharpMeaning.f0Star_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.f0Star_le

/-- info: 'Navier.Semantics.DriftSharpMeaning.aaStar_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.aaStar_le

/-- info: 'Navier.Semantics.DriftSharpMeaning.a2Star_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.a2Star_le

/-- info: 'Navier.Semantics.DriftSharpMeaning.rootThree_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.rootThree_le

/-- info: 'Navier.Semantics.DriftSharpMeaning.rootFifteen_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.rootFifteen_le

/-- info: 'Navier.Semantics.DriftSharpMeaning.rootDepth_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.rootDepth_le

/-- info: 'Navier.Semantics.DriftSharpMeaning.jetStar_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.jetStar_le

/-- info: 'Navier.Semantics.DriftSharpMeaning.liftStar_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.liftStar_le

/-- info: 'Navier.Semantics.DriftSharpMeaning.layerRoot_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.layerRoot_le

/-- info: 'Navier.Semantics.DriftSharpMeaning.layerRoot_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.layerRoot_nonneg

/-- info: 'Navier.Semantics.DriftSharpMeaning.SharpBasisRows.jetConstant_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.SharpBasisRows.jetConstant_pos

/-- info: 'Navier.Semantics.DriftSharpMeaning.SharpBasisRows.liftConstant_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.SharpBasisRows.liftConstant_pos

/-- info: 'Navier.Semantics.DriftSharpMeaning.jetExact_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.jetExact_le

/-- info: 'Navier.Semantics.DriftSharpMeaning.liftExact_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.liftExact_le

/-- info: 'Navier.Semantics.DriftSharpMeaning.jet_word_of_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.jet_word_of_step

/-- info: 'Navier.Semantics.DriftSharpMeaning.lift_word_of_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.lift_word_of_step

/-- info: 'Navier.Semantics.DriftSharpMeaning.surface_word_of_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.surface_word_of_step

/-- info: 'Navier.Semantics.DriftSharpMeaning.exp_neg_le_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.exp_neg_le_two_pow

/-- info: 'Navier.Semantics.DriftSharpMeaning.sharpProfile_of_erfc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.sharpProfile_of_erfc
