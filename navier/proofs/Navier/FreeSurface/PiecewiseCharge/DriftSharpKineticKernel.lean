import Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel
import Navier.Semantics.DriftSharpKinetic

/-! The kinetic rate rows of the sharp drift kernel, and the height bound of a drift history
from them.

The kernel's rate row `K ≥ k + r + strain + k_J + k_C + k_s`, `strain = d (1 + θ) ν q⁴ h² / (2 θ)`,
becomes two rows on the rate word `K` and `κ' = K - k_J - k_C - k_s`, in the physical words
`ν = μ ρ⁻¹`, `q² = k0² |n|²`, `h`:

  `rate`     `k + r + k_J + k_C + k_s ≤ K`
  `kinetic`  `2 θ (k + r) + d (1 + θ) ν q⁴ h² + θ (2 + q² h²) (k_J + k_C + k_s) ≤ θ (2 + q² h²) K`

the rows of `DriftSharpKinetic` at the main word `2 κ'`. The landed rate row passes both
(`SharpModeRows.kinetic`), and so do the max-form rows `κ' ≥ k + r`, `θ κ' ≥ d (1 + θ) ν q²`
(`kineticModeRows_of_max`). At the model point the kinetic row is the physical one: `q h` is
unit free and `ν q²`, `ν q⁴ h²` are rates (`sharp_kinetic_rows_scaled`).

The cell rows that the relaxation does not read are `LayerCellRows`: the words, the interval,
the window, the scale, remote and root rows. With them and the mode rows a cell gives
`KineticLayerRows` (`kineticLayerRows_of_kernel_scaled`), whatever supplies its relaxation; with
the pencil rows of `SharpCellRows` it gives `SharpRowsKinetic`. `along_height_history` chains
the along-wind ports of the cells of a history, the crosswind mode at rate zero;
`sharp_kinetic_height_history` is `sharp_kernel_height_history` on the kinetic rows. -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftSharpKineticKernel

open Set Filter MeasureTheory Finset Real
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.DriftLoad Navier.Semantics.DriftPort Navier.Semantics.DriftRows
open Navier.Semantics.DriftGalerkin Navier.Semantics.DefiniteCertificate
open Navier.Semantics.DriftSharp Navier.Semantics.DriftSharpPort Navier.Semantics.DriftAssembly
open Navier.Semantics.DriftRelaxation (width)
open Navier.Semantics.DriftSharpMeaning Navier.Semantics.DriftSharpKinetic
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open TensorCell PhysicalModeAdapter ModalCandidate EnergyHistory
open DriftEnvelope DriftSharpEnvelope DriftHistory DriftSharpKernel
open History (semanticStart semanticStart_real_succ errorRoot)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The kinetic row at the model point -/

/-- At the model point (depth `k0 h`, density `ρ / k0`, viscosity `k0 μ`) the kinetic row of
`KineticLayerRows` is the physical row at `q² = k0² |n|²`. -/
theorem sharp_kinetic_rows_scaled (p : Point) (k0 : ℝ) (hk0 : 0 < k0) (k : Frequency)
    (θ kr d K : ℝ) :
    (4 * θ * (scaledPoint p k0 hk0).1.density * kr +
        2 * d * (θ + 1) * (scaledPoint p k0 hk0).1.viscosity * waveSquare k ^ 2 *
          (scaledPoint p k0 hk0).1.depth ^ 2 ≤
        θ * (scaledPoint p k0 hk0).1.density *
          (2 + waveSquare k * (scaledPoint p k0 hk0).1.depth ^ 2) * K) ↔
      4 * θ * p.1.density * kr + 2 * d * (θ + 1) * p.1.viscosity * (k0 ^ 2 * waveSquare k) ^ 2 *
          p.1.depth ^ 2 ≤
        θ * p.1.density * (2 + k0 ^ 2 * waveSquare k * p.1.depth ^ 2) * K := by
  simp only [scaledPoint]
  rw [← mul_le_mul_iff_right₀ hk0]
  have ne := hk0.ne'
  have left : k0 * (4 * θ * (p.1.density / k0) * kr + 2 * d * (θ + 1) * (k0 * p.1.viscosity) *
      waveSquare k ^ 2 * (k0 * p.1.depth) ^ 2) = 4 * θ * p.1.density * kr +
        2 * d * (θ + 1) * p.1.viscosity * (k0 ^ 2 * waveSquare k) ^ 2 * p.1.depth ^ 2 := by
    field_simp
  have right : k0 * (θ * (p.1.density / k0) * (2 + waveSquare k * (k0 * p.1.depth) ^ 2) * K) =
      θ * p.1.density * (2 + k0 ^ 2 * waveSquare k * p.1.depth ^ 2) * K := by
    field_simp
  rw [left, right]

/-! ### The rows of one mode -/

/-- The rows of one along-wind mode on the kinetic route: the positive words and port rows of
`SharpModeRows`, the rate row `k + r + k_J + k_C + k_s ≤ K` and the kinetic row
`2 θ (k + r) + d (1 + θ) ν q⁴ h² + θ (2 + q² h²) (k_J + k_C + k_s) ≤ θ (2 + q² h²) K`. -/
structure SharpModeRowsKinetic (b : SharpBasis) (w : SharpCell) (k : Frequency) (kJ kC ks K : ℝ) :
    Prop where
  rateWord : 0 < K
  jetWord : 0 < kJ
  couplingWord : 0 < kC
  surfaceWord : 0 < ks
  jet : (b.base * jetMajorant b w k) ^ 4 ≤ kJ ^ 4 * b.waveSq k
  lift : b.base ^ 2 * b.density * liftMajorant b w k ^ 2 ≤ 4 * (kC ^ 2 * b.waveSq k * b.restoring k)
  surface : (b.viscosity * b.base ^ 2) ^ 2 * b.waveSq k * speedSquare b w ^ 2 ≤
    64 * (b.surface * b.restoring k * ks) ^ 2
  rate : w.relaxed + w.remote + kJ + kC + ks ≤ K
  kinetic : 2 * b.young * (w.relaxed + w.remote) +
      b.budget * (1 + b.young) * b.kinematic * b.waveSq k ^ 2 * b.depth ^ 2 +
      b.young * (2 + b.waveSq k * b.depth ^ 2) * (kJ + kC + ks) ≤
    b.young * (2 + b.waveSq k * b.depth ^ 2) * K

/-- **The landed rate row passes the kinetic rows.** -/
theorem _root_.Navier.Semantics.DriftSharpMeaning.SharpModeRows.kinetic {b : SharpBasis} {w : SharpCell} {k : Frequency} {kJ kC ks K : ℝ}
    (mode : SharpModeRows b w k kJ kC ks K) (basis : SharpBasisRows b) (relaxed : 0 ≤ w.relaxed)
    (remote : 0 ≤ w.remote) : SharpModeRowsKinetic b w k kJ kC ks K := by
  have θ := basis.youngWord
  have hd := basis.budgetWord
  have ν : 0 < b.kinematic := mul_pos (basis.parameters 2) (inv_pos.2 (basis.parameters 1))
  have strain0 : 0 ≤ b.strain k := by unfold SharpBasis.strain; positivity
  have twice : b.budget * (1 + b.young) * b.kinematic * b.waveSq k ^ 2 * b.depth ^ 2 =
      2 * b.young * b.strain k := by
    unfold SharpBasis.strain
    field_simp
  have small : 0 ≤ kJ + kC + ks := by
    have := mode.jetWord; have := mode.couplingWord; have := mode.surfaceWord; positivity
  have x0 : 0 ≤ b.waveSq k * b.depth ^ 2 := by
    unfold SharpBasis.waveSq
    have := waveSquare_pos k
    positivity
  have rest : 0 ≤ K - (kJ + kC + ks) := by linarith [mode.rate]
  refine
    { rateWord := mode.rateWord
      jetWord := mode.jetWord
      couplingWord := mode.couplingWord
      surfaceWord := mode.surfaceWord
      jet := mode.jet
      lift := mode.lift
      surface := mode.surface
      rate := by linarith [mode.rate]
      kinetic := ?_ }
  rw [twice]
  have main := mode.rate
  nlinarith [mul_nonneg (mul_nonneg θ.le x0) rest,
    mul_le_mul_of_nonneg_left main (by positivity : (0 : ℝ) ≤ 2 * b.young)]

/-- **The max-form rows pass the kinetic row.** `κ' ≥ k + r` and `θ κ' ≥ d (1 + θ) ν q²` at
`κ' = K - k_J - k_C - k_s`. -/
theorem kineticModeRows_of_max {b : SharpBasis} {w : SharpCell} {k : Frequency} {kJ kC ks K : ℝ}
    (basis : SharpBasisRows b)
    (relaxed : w.relaxed + w.remote + kJ + kC + ks ≤ K)
    (kinetic : b.budget * (1 + b.young) * b.kinematic * b.waveSq k +
      b.young * (kJ + kC + ks) ≤ b.young * K) :
    2 * b.young * (w.relaxed + w.remote) +
        b.budget * (1 + b.young) * b.kinematic * b.waveSq k ^ 2 * b.depth ^ 2 +
        b.young * (2 + b.waveSq k * b.depth ^ 2) * (kJ + kC + ks) ≤
      b.young * (2 + b.waveSq k * b.depth ^ 2) * K := by
  have θ := basis.youngWord
  have x0 : 0 ≤ b.waveSq k * b.depth ^ 2 := by
    unfold SharpBasis.waveSq
    have := waveSquare_pos k
    positivity
  nlinarith [mul_le_mul_of_nonneg_left kinetic x0,
    mul_le_mul_of_nonneg_left relaxed (by positivity : (0 : ℝ) ≤ 2 * b.young)]

/-! ### The layer rows of a cell -/

/-- The rows of one cell that the relaxation does not read, as coded in `setting.rs` and
`tail.rs`: the words `t0, t1, a1, k, r, σ`, the interval, the window `256 ν t1 ≤ h²`, the scale
`a1² ≥ X`, the remote row `64 π_lo r² ≥ 2^-128 X` and the root row `σ⁴ ≥ ν t1`. -/
structure LayerCellRows (b : SharpBasis) (w : SharpCell) : Prop where
  startWord : 0 ≤ w.start
  stopWord : 0 < w.stop
  scaleWord : 0 < w.scale
  relaxedWord : 0 < w.relaxed
  remoteWord : 0 < w.remote
  rootWord : 0 < w.root
  interval : w.start < w.stop
  window : 256 * (b.kinematic * w.stop) ≤ b.depth ^ 2
  scale : drive b w ≤ w.scale ^ 2
  remote : drive b w / 2 ^ 128 ≤ 64 * (b.piLower * w.remote ^ 2)
  root : b.kinematic * w.stop ≤ (w.root ^ 2) ^ 2

/-- The layer rows of a sharp cell. -/
theorem _root_.Navier.Semantics.DriftSharpMeaning.SharpCellRows.layer {b : SharpBasis} {w : SharpCell} {cert : Certificate}
    (rows : SharpCellRows b w cert) : LayerCellRows b w :=
  ⟨rows.startWord, rows.stopWord, rows.scaleWord, rows.relaxedWord, rows.remoteWord,
    rows.rootWord, rows.interval, rows.window, rows.scale, rows.remote, rows.root⟩

section Reduction

variable {b : SharpBasis} {w : SharpCell}
variable (basis : SharpBasisRows b) (cell : LayerCellRows b w)
variable (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)

private theorem kinematic_pos (basis : SharpBasisRows b) : 0 < b.kinematic :=
  mul_pos (basis.parameters 2) (inv_pos.2 (basis.parameters 1))

include basis cell in
private theorem root_on_cell {t : ℝ} (ht : t ≤ w.stop) : layerRoot b.kinematic t ≤ w.root :=
  layerRoot_le cell.rootWord.le
    ((mul_le_mul_of_nonneg_left ht (kinematic_pos basis).le).trans cell.root)

include basis cell pi in
private theorem jetExact_le_layer (k : Frequency) {t : ℝ} (ht : t ≤ w.stop) :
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
private theorem liftExact_le_layer (k : Frequency) (wind : windWave k = 1) {t : ℝ}
    (ht : t ≤ w.stop) : liftExact b k t ≤ liftMajorant b w k := by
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
/-- **Jet word from the layer rows.** `jet_word_of_step` with the root rows of `LayerCellRows`. -/
theorem jet_word_of_layer {p : Point} {k : Frequency} {c : DriftCoefficients} {t : ℝ}
    (step : StepAt p k b c t) (ht : t ≤ w.stop) :
    ‖jetKernel p k (jet c)‖ ≤ jetNative b w k := by
  have root : 0 < Real.sqrt b.depth := Real.sqrt_pos.2 (basis.parameters 0)
  unfold jetNative
  rw [le_div_iff₀ root, mul_comm]
  exact step.jetBound.trans (jetExact_le_layer basis cell pi k ht)

include basis cell pi in
/-- **Lift word from the layer rows.** `lift_word_of_step` with the root rows of
`LayerCellRows`. -/
theorem lift_word_of_layer {p : Point} {k : Frequency} (wind : windWave k = 1)
    {c : DriftCoefficients} {t : ℝ} (step : StepAt p k b c t) (ht : t ≤ w.stop) :
    liftNorm p k (lift c) ≤ liftNative b w k := by
  have root : 0 < Real.sqrt b.depth := Real.sqrt_pos.2 (basis.parameters 0)
  unfold liftNative
  rw [le_div_iff₀ root, mul_comm]
  exact step.liftBound.trans (liftExact_le_layer basis cell pi k wind ht)

end Reduction

/-! ### The meaning of the rows -/

section Meaning

variable {b : SharpBasis} {w : SharpCell} {cert : Certificate}

/-- **The meaning of the layer and kinetic rows at a scaled point.** For a physical point `p`
whose parameters are the basis words and `k0` the base word, the basis rows, the layer rows of a
cell and the kinetic rows of an along-wind mode give `KineticLayerRows` at `scaledPoint p k0` at
`L = 16`, `T = 2^-128 / (64 π_lo)`, `a = a1`, `b = d / t1`, `δ₁ = k0 √(ν t1)`, the main word
`2 (K - k_J - k_C - k_s)` and `kSmall = k_J + k_C + k_s`, with the history's `range` and
`growth` rows. -/
theorem kineticLayerRows_of_kernel_scaled (p : Point) (k0 : ℝ) (hk0 : 0 < k0)
    (depth : b.depth = p.1.depth) (density : b.density = p.1.density)
    (viscosity : b.viscosity = p.1.viscosity) (gravity : b.gravity = p.1.gravity)
    (tension : b.tension = p.1.surfaceTension) (base : b.base = k0)
    (basis : SharpBasisRows b) (rows : LayerCellRows b w) (k : Frequency)
    (wind : windWave k = 1) {kJ kC ks K D g : ℝ} (mode : SharpModeRowsKinetic b w k kJ kC ks K)
    (range : K * D ≤ 1) (growth : 1 + K * D + (K * D) ^ 2 ≤ g) :
    KineticLayerRows (scaledPoint p k0 hk0) k 16 b.tailConstant w.scale (b.budget / w.stop)
      w.relaxed w.remote b.budget b.young (layerScale b w) b.shear b.surface
      (2 * (K - (kJ + kC + ks))) D (waveNumber k) (jetNative b w k) (liftNative b w k)
      (speedWord b w) kJ kC ks (kJ + kC + ks) K g := by
  have hh := p.2.depth
  have hρ := p.2.density
  have hμ := p.2.viscosity
  have t1 := rows.stopWord
  have ν : b.kinematic = p.1.viscosity / p.1.density := by
    rw [SharpBasis.kinematic, viscosity, density, div_eq_mul_inv]
  have νpos : 0 < b.kinematic := by rw [ν]; positivity
  have layer : 0 ≤ b.kinematic * w.stop := (mul_pos νpos t1).le
  have rootSq := Real.sq_sqrt layer
  have layers := sharp_layer_rows_scaled p k0 hk0 k 16 w.scale (b.budget / w.stop) b.budget
    w.remote b.tailConstant b.young (Real.sqrt (b.kinematic * w.stop)) b.shear 0
  have ports := sharp_port_rows_scaled p k0 hk0 k wind (jetMajorant b w k) (liftMajorant b w k)
    (2 * b.shear * b.psi * Real.sqrt (b.kinematic * w.stop)) kJ kC ks b.surface
  have kinetic := sharp_kinetic_rows_scaled p k0 hk0 k b.young (w.relaxed + w.remote) b.budget
    (2 * (K - (kJ + kC + ks)))
  have hq : b.waveSq k = k0 ^ 2 * waveSquare k := by rw [SharpBasis.waveSq, base]
  have hR : b.restoring k = p.1.density * p.1.gravity +
      p.1.surfaceTension * (k0 ^ 2 * waveSquare k) := by
    rw [SharpBasis.restoring, density, gravity, tension, hq]
  have hlayer : layerScale b w = k0 * Real.sqrt (b.kinematic * w.stop) := by
    rw [layerScale, base]
  have hspeed : speedWord b w = k0 * (2 * b.shear * b.psi * Real.sqrt (b.kinematic * w.stop)) := by
    rw [speedWord, base]
  have hdrive : drive b w = k0 ^ 2 * b.shear ^ 2 * (b.kinematic * w.stop) := by
    rw [drive, base]
  have small : 0 < kJ + kC + ks := by
    have := mode.jetWord; have := mode.couplingWord; have := mode.surfaceWord; positivity
  refine
    { length := by norm_num
      ratio := basis.youngWord
      penaltyWord := (div_pos basis.budgetWord t1).le
      inside := ?_
      amplitude := ?_
      penalty := ?_
      remoteWord := rows.remoteWord
      remote := ?_
      main := by linarith [mode.rate]
      kinetic := ?_
      supplied :=
        { fraction := by have := basis.budgetWord; have := basis.youngWord; positivity
          share := basis.surfaceWord
          main := by have := rows.relaxedWord; have := rows.remoteWord; linarith [mode.rate]
          traceWord := (waveNumber_pos k).le
          trace := (waveNumber_sq k).ge
          jetWord := mode.jetWord.le
          jet := ?_
          liftWord := mode.couplingWord.le
          lift := ?_
          surfaceWord := mode.surfaceWord.le
          surface := ?_
          small := le_rfl
          split := by linarith [basis.within, basis.half]
          rate := by linarith
          range := range
          growth := growth } }
  · -- inside: `256 ν t1 ≤ h²`
    rw [hlayer]
    refine layers.1.mpr ?_
    rw [← depth]
    have := basis.parameters 0
    have h16 : (Real.sqrt (b.kinematic * w.stop) * 16) ^ 2 ≤ b.depth ^ 2 := by
      rw [mul_pow, rootSq]
      linarith [rows.window]
    exact (sq_le_sq₀ (by positivity) this.le).mp h16
  · -- amplitude: `a1² ≥ k0² S² ν t1`
    rw [hlayer, wind, one_mul]
    have square : (|b.shear| * (k0 * Real.sqrt (b.kinematic * w.stop))) ^ 2 = drive b w := by
      rw [hdrive, mul_pow, mul_pow, sq_abs, rootSq]
      ring
    exact (sq_le_sq₀ (by positivity) rows.scaleWord.le).mp (square.trans_le rows.scale)
  · -- penalty, with equality
    rw [hlayer]
    refine layers.2.2.1.mpr (le_of_eq ?_)
    rw [rootSq, ν]
    field_simp
  · -- remote: `64 π_lo r² ≥ 2^-128 X`
    rw [hlayer, wind]
    have hπ := basis.piLowerWord
    have e : (1 : ℝ) ^ 2 * b.shear ^ 2 * (k0 * Real.sqrt (b.kinematic * w.stop)) ^ 2 *
        b.tailConstant = drive b w / 2 ^ 128 / (64 * b.piLower) := by
      rw [hdrive, SharpBasis.tailConstant, mul_pow, rootSq]
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    linarith [rows.remote]
  · -- kinetic: twice `ρ` times the kernel row
    refine kinetic.mpr ?_
    have row := mode.kinetic
    rw [ν, hq, depth] at row
    have e : 2 * p.1.density * (2 * b.young * (w.relaxed + w.remote) +
        b.budget * (1 + b.young) * (p.1.viscosity / p.1.density) * (k0 ^ 2 * waveSquare k) ^ 2 *
          p.1.depth ^ 2) = 4 * b.young * p.1.density * (w.relaxed + w.remote) +
        2 * b.budget * (b.young + 1) * p.1.viscosity * (k0 ^ 2 * waveSquare k) ^ 2 *
          p.1.depth ^ 2 := by
      field_simp
      ring
    have e' : 2 * p.1.density * (b.young * (2 + k0 ^ 2 * waveSquare k * p.1.depth ^ 2) *
        (K - (kJ + kC + ks))) = b.young * p.1.density *
          (2 + k0 ^ 2 * waveSquare k * p.1.depth ^ 2) * (2 * (K - (kJ + kC + ks))) := by
      ring
    rw [← e, ← e']
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : b.young * (2 + k0 ^ 2 * waveSquare k * p.1.depth ^ 2) * (K - (kJ + kC + ks)) =
        b.young * (2 + k0 ^ 2 * waveSquare k * p.1.depth ^ 2) * K -
          b.young * (2 + k0 ^ 2 * waveSquare k * p.1.depth ^ 2) * (kJ + kC + ks) := by ring
    rw [this]
    linarith
  · -- jet
    unfold jetNative
    rw [depth]
    refine ports.1.mp ?_
    have e := mode.jet
    rw [hq, base] at e
    exact e
  · -- lift
    unfold liftNative
    rw [depth]
    refine ports.2.1.mp ?_
    have e := mode.lift
    rw [hR, hq, base, density] at e
    exact e
  · -- surface
    rw [hspeed]
    refine ports.2.2.mp ?_
    have e := mode.surface
    have s2 : speedSquare b w = (2 * b.shear * b.psi * Real.sqrt (b.kinematic * w.stop)) ^ 2 := by
      rw [speedSquare, mul_pow, mul_pow, mul_pow, rootSq]
      ring
    rw [hR, hq, base, viscosity, s2] at e
    exact e

/-- **The meaning of the kinetic kernel rows at a scaled point.** The basis rows, the cell rows
of `SharpCellRows` and the kinetic rows of an along-wind mode give `SharpRowsKinetic` at
`scaledPoint p k0`. -/
theorem sharpRowsKinetic_of_kernel_scaled (p : Point) (k0 : ℝ) (hk0 : 0 < k0)
    (depth : b.depth = p.1.depth) (density : b.density = p.1.density)
    (viscosity : b.viscosity = p.1.viscosity) (gravity : b.gravity = p.1.gravity)
    (tension : b.tension = p.1.surfaceTension) (base : b.base = k0)
    (basis : SharpBasisRows b) (rows : SharpCellRows b w cert) (k : Frequency)
    (wind : windWave k = 1) {kJ kC ks K D g : ℝ} (mode : SharpModeRowsKinetic b w k kJ kC ks K)
    (range : K * D ≤ 1) (growth : 1 + K * D + (K * D) ^ 2 ≤ g) :
    SharpRowsKinetic (scaledPoint p k0 hk0) k 80 16 b.normConstant b.tailConstant w.scale
      (b.budget / w.stop) w.lam w.relaxed w.norm (1 / 150) w.remote b.budget b.young
      (layerScale b w) b.shear b.surface (2 * (K - (kJ + kC + ks))) D (waveNumber k)
      (jetNative b w k) (liftNative b w k) (speedWord b w) kJ kC ks (kJ + kC + ks) K g := by
  have t1 := rows.stopWord
  refine
    { toKineticLayerRows := kineticLayerRows_of_kernel_scaled p k0 hk0 depth density viscosity
        gravity tension base basis rows.layer k wind mode range growth
      elements := by norm_num
      normWord := rows.normWord
      norm := ?_
      element := by norm_num
      tail := ⟨?_, ?_⟩ }
  · -- norm: `a1² (1 - 2 / π_hi) ≤ 4 a*²` from `4 π_hi a*² + 2 a1² ≥ π_hi a1²`
    have hπ := basis.piUpperWord
    have key : w.scale ^ 2 * b.normConstant * b.piUpper =
        b.piUpper * w.scale ^ 2 - 2 * w.scale ^ 2 := by
      unfold SharpBasis.normConstant
      field_simp
    refine le_of_mul_le_mul_right ?_ hπ
    rw [key]
    linarith [rows.norm]
  · -- gap: `a* / 150 < d / t1` from `150 d > a* t1`
    rw [lt_div_iff₀ t1]
    linarith [rows.margin]
  · -- schur, times `150 t1`
    have e : (w.relaxed - w.lam) * (b.budget / w.stop - w.norm * (1 / 150)) =
        (w.relaxed - w.lam) * (150 * b.budget - w.norm * w.stop) / (150 * w.stop) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith [rows.tail]

/-- The rows one call of the kinetic sharp cell checks besides the basis rows: the cell rows
and, for both along-wind modes `0` and `2`, the port, rate and kinetic rows. -/
structure SharpKernelRowsKinetic (b : SharpBasis) (w : SharpCell) (cert : Certificate) : Prop where
  cell : SharpCellRows b w cert
  modes : ∀ m : Fin 3, m ≠ 1 →
    SharpModeRowsKinetic b w (frequency m) (w.jet m) (w.coupling m) (w.surface m) (w.rate m)

/-- The landed kernel rows pass the kinetic kernel rows. -/
theorem _root_.Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel.SharpKernelRows.kinetic (basis : SharpBasisRows b) (rows : SharpKernelRows b w cert) :
    SharpKernelRowsKinetic b w cert :=
  ⟨rows.cell, fun m along => (rows.modes m along).kinetic basis rows.cell.relaxedWord.le
    rows.cell.remoteWord.le⟩

/-- **The meaning of the kinetic kernel rows.** As `sharpRows_of_kernel` on the kinetic rows. -/
theorem sharpRowsKinetic_of_kernel (c : CellData) (hc : c.Valid)
    (parameters : ∀ i, (c.parameters i : ℝ) = b.parameters i) (basis : SharpBasisRows b)
    (rows : SharpKernelRowsKinetic b w cert) {m : Fin 3} (along : m ≠ 1) {D g : ℝ}
    (range : w.rate m * D ≤ 1) (growth : 1 + w.rate m * D + (w.rate m * D) ^ 2 ≤ g) :
    SharpRowsKinetic (point c hc) (frequency m) 80 16 b.normConstant b.tailConstant w.scale
      (b.budget / w.stop) w.lam w.relaxed w.norm (1 / 150) w.remote b.budget b.young
      (layerScale b w) b.shear b.surface
      (2 * (w.rate m - (w.jet m + w.coupling m + w.surface m))) D (waveNumber (frequency m))
      (jetNative b w (frequency m)) (liftNative b w (frequency m)) (speedWord b w) (w.jet m)
      (w.coupling m) (w.surface m) (w.jet m + w.coupling m + w.surface m) (w.rate m) g :=
  sharpRowsKinetic_of_kernel_scaled (originalPoint c hc) (c.parameters 5)
    (by exact_mod_cast hc.1 5) (parameters 0).symm (parameters 1).symm (parameters 2).symm
    (parameters 3).symm (parameters 4).symm (parameters 5).symm basis rows.cell (frequency m)
    (windWave_along along) (rows.modes m along) range growth

/-- **The meaning of the layer and kinetic rows.** `kineticLayerRows_of_kernel_scaled` at the
model point `point c hc` of a cell whose lane parameters are the basis words. -/
theorem kineticLayerRows_of_kernel (c : CellData) (hc : c.Valid)
    (parameters : ∀ i, (c.parameters i : ℝ) = b.parameters i) (basis : SharpBasisRows b)
    (rows : LayerCellRows b w) {m : Fin 3} (along : m ≠ 1)
    (mode : SharpModeRowsKinetic b w (frequency m) (w.jet m) (w.coupling m) (w.surface m)
      (w.rate m)) {D g : ℝ}
    (range : w.rate m * D ≤ 1) (growth : 1 + w.rate m * D + (w.rate m * D) ^ 2 ≤ g) :
    KineticLayerRows (point c hc) (frequency m) 16 b.tailConstant w.scale (b.budget / w.stop)
      w.relaxed w.remote b.budget b.young (layerScale b w) b.shear b.surface
      (2 * (w.rate m - (w.jet m + w.coupling m + w.surface m))) D (waveNumber (frequency m))
      (jetNative b w (frequency m)) (liftNative b w (frequency m)) (speedWord b w) (w.jet m)
      (w.coupling m) (w.surface m) (w.jet m + w.coupling m + w.surface m) (w.rate m) g :=
  kineticLayerRows_of_kernel_scaled (originalPoint c hc) (c.parameters 5)
    (by exact_mod_cast hc.1 5) (parameters 0).symm (parameters 1).symm (parameters 2).symm
    (parameters 3).symm (parameters 4).symm (parameters 5).symm basis rows (frequency m)
    (windWave_along along) mode range growth

end Meaning

/-! ### The history -/

/-- **The height history from along-wind ports.** Per cell `n < N` of the history a checked port
of each along-wind mode `m ∈ {0, 2}` on the cell, at rate `κ n m` and growth word `g n`; the
crosswind mode carries the port at rate zero. With the actual solution, the allowances, exact
joins, the entry once, the growth-free recursion, the joint exponent
`∑_{n < N} max (κ n 0) (κ n 2) D n ≤ X ≤ 1` and `1 + X + X² ≤ G`, the joint height error root is
at most `G R (n + 1)` on every cell. -/
theorem along_height_history (h : History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (ε κ : ℕ → Fin 3 → ℝ) (g : ℕ → ℝ)
    (ports : ∀ n, n < N → ∀ m : Fin 3, m ≠ 1 → CellPort (History.point h hv) (frequency m) (cf m)
      (semanticStart h initial n) (semanticStart h initial (n + 1)) (ε n m) (κ n m) (g n))
    (allowance : ℕ → Fin 3 → ℝ)
    (allowed : ∀ n, n < N → ∀ m, driftAllowance (h.cell n) (h.cell_valid hv n) m
      (semanticStart h initial n) (cf m) ≤ allowance n m)
    (R : ℕ → ℝ) (entry : errorRoot h hv initial U 0 (initial : ℝ) ≤ R 0)
    (outward : ∀ n, n < N → Real.sqrt (R n ^ 2 + ((h.cell n).I : ℝ) / 2) +
      Real.sqrt ((h.duration n : ℝ) * ((h.cell n).K : ℝ) / 2) +
      Real.sqrt (∑ m, allowance n m ^ 2) / Real.sqrt 2 ≤ R (n + 1))
    (X G : ℝ)
    (exponent : ∑ n ∈ range N, max (κ n 0) (κ n 2) * (h.duration n : ℝ) ≤ X) (range : X ≤ 1)
    (growth : 1 + X + X ^ 2 ≤ G) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤
        G * R (n + 1) := by
  have succ (n : ℕ) := semanticStart_real_succ h initial n
  have all (n : ℕ) (hn : n < N) (m : Fin 3) : CellPort (History.point h hv) (frequency m) (cf m)
      (semanticStart h initial n) (semanticStart h initial (n + 1))
      (![ε n 0, 0, ε n 2] m) (![κ n 0, 0, κ n 2] m) (g n) := by
    have along := ports n hn 0 (by decide)
    have oblique := ports n hn 2 (by decide)
    rw [succ] at along oblique ⊢
    exact benchmark_cells (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) (ε n) (κ n)
      cf along oblique m
  have dominated (n : ℕ) (hn : n < N) (m : Fin 3) :
      ![κ n 0, 0, κ n 2] m ≤ max (κ n 0) (κ n 2) := by
    fin_cases m
    · exact le_max_left _ _
    · exact (all n hn 0).rate.trans (le_max_left _ _)
    · exact le_max_right _ _
  exact drift_height_history h hv initial N joined cf τ u U solution
    (fun n => ![ε n 0, 0, ε n 2]) (fun n => ![κ n 0, 0, κ n 2]) (fun n _ => g n)
    (fun n => max (κ n 0) (κ n 2)) all dominated allowance allowed R entry outward X G exponent
    range growth

/-- The range and growth rows of a cell from the history rows: radius cell `n` read at the words
of certificate cell `cell n`, `κ D ≤ X ≤ 1` and `1 + κ D + (κ D)² ≤ 1 + x + x²` with
`x = max (κ 0) (κ 2) D`. -/
theorem along_cell_words {N M : ℕ} (h : History.Data) (hv : h.Valid) (w : ℕ → SharpCell)
    (cell : ℕ → ℕ) (X : ℝ) (rateWord : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → 0 < (w c).rate m)
    (inside : ∀ n, n < N → cell n < M)
    (exponent : ∑ n ∈ Finset.range N, max ((w (cell n)).rate 0) ((w (cell n)).rate 2) *
      (h.duration n : ℝ) ≤ X) (range : X ≤ 1) (n : ℕ) (hn : n < N) (m : Fin 3) (along : m ≠ 1) :
    (w (cell n)).rate m * (h.duration n : ℝ) ≤ 1 ∧
      1 + (w (cell n)).rate m * (h.duration n : ℝ) + ((w (cell n)).rate m * (h.duration n : ℝ)) ^ 2 ≤
        1 + max ((w (cell n)).rate 0) ((w (cell n)).rate 2) * (h.duration n : ℝ) +
          (max ((w (cell n)).rate 0) ((w (cell n)).rate 2) * (h.duration n : ℝ)) ^ 2 := by
  set x : ℕ → ℝ := fun n => max ((w (cell n)).rate 0) ((w (cell n)).rate 2) * (h.duration n : ℝ)
  have part (j : ℕ) (hj : j < N) : 0 ≤ x j :=
    mul_nonneg ((rateWord (cell j) (inside j hj) 0 (by decide)).le.trans (le_max_left _ _))
      (by exact_mod_cast (hv.2 j).le)
  have single : x n ≤ X :=
    (single_le_sum (fun j hj => part j (mem_range.mp hj)) (mem_range.mpr hn)).trans exponent
  have mode : (w (cell n)).rate m * (h.duration n : ℝ) ≤ x n := by
    refine mul_le_mul_of_nonneg_right ?_ (by exact_mod_cast (hv.2 n).le)
    fin_cases m
    · exact le_max_left _ _
    · exact absurd rfl along
    · exact le_max_right _ _
  have lower : 0 ≤ (w (cell n)).rate m * (h.duration n : ℝ) :=
    mul_nonneg (rateWord (cell n) (inside n hn) m along).le (by exact_mod_cast (hv.2 n).le)
  exact ⟨mode.trans (single.trans range), by nlinarith⟩

/-- **The drift height history from the kinetic sharp kernel.** `sharp_kernel_height_history`
with the kinetic rows: hypotheses in the same four groups (kernel rows: basis, every cell
`SharpKernelRowsKinetic`, history; alignment; `StepProfilePremise`; modelling premises; words
no kernel checks yet). Then on every cell `n < N` the joint height error root is at most
`G R (n + 1)`. -/
theorem sharp_kinetic_height_history (h : History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (b : SharpBasis) (w : ℕ → SharpCell) (cert : ℕ → Certificate) {γ : ℝ → ℝ}
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (reserve X G : ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (cells : ∀ n, n < N → SharpKernelRowsKinetic b (w n) (cert n))
    (history : SharpHistoryRows w N reserve X G)
    -- alignment
    (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i)
    (times : ∀ n, n < N → (semanticStart h initial n : ℝ) = (w n).start ∧
      (semanticStart h initial (n + 1) : ℝ) = (w n).stop)
    (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)
    -- analytic premises
    (premise : StepProfilePremise h hv initial N b γ cf)
    -- modelling premises
    (slices : ∀ n, n < N → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        SharpSlice (History.point h hv) (shear (cf m t)) γ (layerScale b (w n)) b.shear)
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    -- words not yet checked by a kernel
    (allowance : ℕ → Fin 3 → ℝ)
    (allowed : ∀ n, n < N → ∀ m, driftAllowance (h.cell n) (h.cell_valid hv n) m
      (semanticStart h initial n) (cf m) ≤ allowance n m)
    (R : ℕ → ℝ) (entry : errorRoot h hv initial U 0 (initial : ℝ) ≤ R 0)
    (outward : ∀ n, n < N → Real.sqrt (R n ^ 2 + ((h.cell n).I : ℝ) / 2) +
      Real.sqrt ((h.duration n : ℝ) * ((h.cell n).K : ℝ) / 2) +
      Real.sqrt (∑ m, allowance n m ^ 2) / Real.sqrt 2 ≤ R (n + 1)) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤
        G * R (n + 1) := by
  have duration (n : ℕ) (hn : n < N) : (h.duration n : ℝ) = (w n).stop - (w n).start := by
    have := semanticStart_real_succ h initial n
    rw [(times n hn).1, (times n hn).2] at this
    linarith
  have rateWord (n : ℕ) (hn : n < N) (m : Fin 3) (along : m ≠ 1) : 0 < (w n).rate m :=
    ((cells n hn).modes m along).rateWord
  have exponent : ∑ n ∈ Finset.range N, max ((w n).rate 0) ((w n).rate 2) *
      (h.duration n : ℝ) ≤ X := by
    have e : ∑ n ∈ Finset.range N, max ((w n).rate 0) ((w n).rate 2) * (h.duration n : ℝ) =
        ∑ n ∈ Finset.range N, max ((w n).rate 0) ((w n).rate 2) * ((w n).stop - (w n).start) :=
      sum_congr rfl fun n hn => by rw [duration n (mem_range.mp hn)]
    rw [e]
    linarith [history.exponent, history.reserveWord]
  have words := along_cell_words (M := N) h hv w id X rateWord (fun n hn => hn) exponent history.range
  have upto (n : ℕ) (hn : n < N) : ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)), t ≤ (w n).stop := by
    refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
    rw [← (times n hn).2]
    exact ht.2
  have ports (n : ℕ) (hn : n < N) (m : Fin 3) (along : m ≠ 1) :=
    sharp_cellPort_of_checks_kinetic (History.point h hv) (frequency m)
      (t0 := semanticStart h initial n) (t1 := semanticStart h initial (n + 1))
      (by rw [semanticStart_real_succ]; ring)
      (sharpRowsKinetic_of_kernel (h.cell 0) (h.cell_valid hv 0) parameters basis (cells n hn)
        along (words n hn m along).1 (words n hn m along).2)
      (sharpProfile_of_erfc basis pi premise.profile) (cert n)
      (sharpBox_of_kernel (cells n hn).cell premise.profile) (cells n hn).cell.definite
      (slices n hn m along)
      (((premise.step n hn m along).and (upto n hn)).mono
        fun t ⟨step, ht⟩ => jet_word_of_step basis (cells n hn).cell pi step ht)
      (((premise.step n hn m along).and (upto n hn)).mono
        fun t ⟨step, ht⟩ => lift_word_of_step basis (cells n hn).cell pi (windWave_along along)
          step ht)
      (((premise.step n hn m along).and (upto n hn)).mono
        fun t ⟨step, ht⟩ => surface_word_of_step basis pi step ht)
  exact along_height_history h hv initial N joined cf τ u U solution
    (fun _ _ => b.budget * (1 + b.young) + b.surface) (fun n m => (w n).rate m)
    (fun n => 1 + max ((w n).rate 0) ((w n).rate 2) * (h.duration n : ℝ) +
      (max ((w n).rate 0) ((w n).rate 2) * (h.duration n : ℝ)) ^ 2)
    ports allowance allowed R entry outward X G exponent history.range history.growth

end

end Navier.FreeSurface.PiecewiseCharge.DriftSharpKineticKernel

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSharpKineticKernel.sharp_kinetic_rows_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSharpKineticKernel.sharp_kinetic_rows_scaled

/-- info: 'Navier.Semantics.DriftSharpMeaning.SharpModeRows.kinetic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpMeaning.SharpModeRows.kinetic

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSharpKineticKernel.kineticModeRows_of_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSharpKineticKernel.kineticModeRows_of_max

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSharpKineticKernel.kineticLayerRows_of_kernel_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSharpKineticKernel.kineticLayerRows_of_kernel_scaled

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSharpKineticKernel.sharpRowsKinetic_of_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSharpKineticKernel.sharpRowsKinetic_of_kernel

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSharpKineticKernel.kineticLayerRows_of_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSharpKineticKernel.kineticLayerRows_of_kernel

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSharpKineticKernel.jet_word_of_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSharpKineticKernel.jet_word_of_layer

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSharpKineticKernel.along_height_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSharpKineticKernel.along_height_history

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSharpKineticKernel.sharp_kinetic_height_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSharpKineticKernel.sharp_kinetic_height_history
