import Navier.FreeSurface.PiecewiseCharge.DriftHistory
import Navier.Semantics.DriftSharpMeaning

/-! The rows of the sharp drift kernel read at the scaled model point, and the height bound of a
whole drift history from them.

At the model point (depth `k0 h`, density `ρ / k0`, viscosity `k0 μ`, gravity `k0 g`, tension
`k0² γ`, integer wavevector `n` with `n_x = 1`) the restoring weight is the physical `R`, and
the kernel's port rows in physical form are the rows of `SuppliedRows` at the trace word
`Tw = |n|`, the native words `J = Jp / √h`, `Cw = Cp / √h` and the model surface word
`s = k0 s0`, `s0² = 4 S² ψ² ν t1` (`sharp_port_rows_scaled`): the jet row is the square of the
Lean row times `k0 / |n|`, the lift row the Lean row times `k0²`, the surface row the same
polynomial. With `δ₁ = k0 √(ν t1)`, `b = d / t1`, `c2 = 1/150`, `C = 1 - 2 / π_hi`,
`T = 2^-128 / (64 π_lo)`, `kCurve` the strain, `K = 2 (k + r + strain)`,
`kSmall = k_J + k_C + k_s` and `κ` the kernel's rate word, the kernel rows give `SharpRows`
(`sharpRows_of_kernel`), the enclosure rows the box (`sharpBox_of_kernel`), the definiteness
rows the certificate check. The growth rows of `SharpRows` come from the history: per cell the
rate times the duration is below the joint exponent, and the cell's quadratic word is never
chained (`DriftHistory`).

`sharp_kernel_height_history` is the theorem an extraction contact targets: kernel rows of the
basis, of every cell and of the history; the alignment of the parameters and times; the pi
enclosure; the analytic premises in one declaration (`StepProfilePremise`); the modelling
premises; and the words no kernel checks yet, the drift allowance, the growth-free radius
recursion and the entry. -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel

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
open Navier.Semantics.DriftSharpMeaning
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open TensorCell PhysicalModeAdapter ModalCandidate EnergyHistory
open DriftEnvelope DriftSharpEnvelope DriftHistory
open History (semanticStart semanticStart_real_succ errorRoot)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The kernel rows of one cell -/

/-- The rows one call of `evaluate_sharp_cell` checks for one cell besides the basis rows: the
cell rows, and for both along-wind modes `0` and `2` the port and rate rows. -/
structure SharpKernelRows (b : SharpBasis) (w : SharpCell) (cert : Certificate) : Prop where
  cell : SharpCellRows b w cert
  modes : ∀ m : Fin 3, m ≠ 1 →
    SharpModeRows b w (frequency m) (w.jet m) (w.coupling m) (w.surface m) (w.rate m)

/-- The along-wind modes `(1, 0)` and `(1, 2)` have `n_x = 1`. -/
theorem windWave_along {m : Fin 3} (along : m ≠ 1) : windWave (frequency m) = 1 := by
  fin_cases m
  · simp [windWave, frequency, waveX]
  · exact absurd rfl along
  · simp [windWave, frequency, waveX]

/-! ### The port rows at the model point -/

/-- **The port rows in model units.** At the model point and an along-wind mode, the kernel's
jet, lift and surface rows in physical form are the rows of `SuppliedRows` at `Tw = |n|`,
`J = Jp / √h`, `Cw = Cp / √h` and `s = k0 s0`. -/
theorem sharp_port_rows_scaled (p : Point) (k0 : ℝ) (hk0 : 0 < k0) (k : Frequency)
    (wind : windWave k = 1) (Jp Cp s0 kJ kC ks e2 : ℝ) :
    ((k0 * Jp) ^ 4 ≤ kJ ^ 4 * (k0 ^ 2 * waveSquare k) ↔
      windWave k ^ 2 * (scaledPoint p k0 hk0).1.depth * waveNumber k *
        (Jp / Real.sqrt p.1.depth) ^ 2 ≤ kJ ^ 2 * waveSquare k) ∧
    (k0 ^ 2 * p.1.density * Cp ^ 2 ≤ 4 * (kC ^ 2 * (k0 ^ 2 * waveSquare k) *
        (p.1.density * p.1.gravity + p.1.surfaceTension * (k0 ^ 2 * waveSquare k))) ↔
      windWave k ^ 2 * (scaledPoint p k0 hk0).1.density * (scaledPoint p k0 hk0).1.depth *
        (Cp / Real.sqrt p.1.depth) ^ 2 ≤
          4 * kC ^ 2 * waveSquare k * restoringWeight (scaledPoint p k0 hk0) k) ∧
    ((p.1.viscosity * k0 ^ 2) ^ 2 * (k0 ^ 2 * waveSquare k) * (s0 ^ 2) ^ 2 ≤
        64 * (e2 * (p.1.density * p.1.gravity + p.1.surfaceTension * (k0 ^ 2 * waveSquare k)) *
          ks) ^ 2 ↔
      (scaledPoint p k0 hk0).1.viscosity ^ 2 * windWave k ^ 4 * waveSquare k * (k0 * s0) ^ 4 ≤
        64 * e2 ^ 2 * restoringWeight (scaledPoint p k0 hk0) k ^ 2 * ks ^ 2) := by
  have depth := p.2.depth
  have q := waveNumber_pos k
  have square := waveNumber_sq k
  have root := Real.sq_sqrt depth.le
  have rootPos := Real.sqrt_pos.2 depth
  have restoring : restoringWeight (scaledPoint p k0 hk0) k =
      p.1.density * p.1.gravity + p.1.surfaceTension * (k0 ^ 2 * waveSquare k) := by
    rw [restoringWeight_scaled, mul_pow, square]
  rw [wind, restoring]
  simp only [scaledPoint]
  refine ⟨?_, ?_, ?_⟩
  · have lean : (1 : ℝ) ^ 2 * (k0 * p.1.depth) * waveNumber k * (Jp / Real.sqrt p.1.depth) ^ 2 =
        k0 * Jp ^ 2 * waveNumber k := by
      rw [div_pow, root]
      field_simp
    have word : kJ ^ 2 * waveSquare k = kJ ^ 2 * waveNumber k * waveNumber k := by
      rw [← square]
      ring
    have rust : (k0 * Jp) ^ 4 = (k0 * Jp ^ 2) ^ 2 * k0 ^ 2 := by ring
    have rust' : kJ ^ 4 * (k0 ^ 2 * waveSquare k) = (kJ ^ 2 * waveNumber k) ^ 2 * k0 ^ 2 := by
      rw [← square]
      ring
    rw [lean, word, rust, rust', mul_le_mul_iff_of_pos_right (by positivity),
      mul_le_mul_iff_of_pos_right q, sq_le_sq₀ (by positivity) (by positivity)]
  · have lean : (1 : ℝ) ^ 2 * (p.1.density / k0) * (k0 * p.1.depth) *
        (Cp / Real.sqrt p.1.depth) ^ 2 = p.1.density * Cp ^ 2 := by
      rw [div_pow, root]
      field_simp
    have rust : k0 ^ 2 * p.1.density * Cp ^ 2 = p.1.density * Cp ^ 2 * k0 ^ 2 := by ring
    have rust' : 4 * (kC ^ 2 * (k0 ^ 2 * waveSquare k) *
        (p.1.density * p.1.gravity + p.1.surfaceTension * (k0 ^ 2 * waveSquare k))) =
        4 * kC ^ 2 * waveSquare k *
          (p.1.density * p.1.gravity + p.1.surfaceTension * (k0 ^ 2 * waveSquare k)) * k0 ^ 2 := by
      ring
    rw [lean, rust, rust', mul_le_mul_iff_of_pos_right (by positivity)]
  · have lean : (k0 * p.1.viscosity) ^ 2 * (1 : ℝ) ^ 4 * waveSquare k * (k0 * s0) ^ 4 =
        (p.1.viscosity * k0 ^ 2) ^ 2 * (k0 ^ 2 * waveSquare k) * (s0 ^ 2) ^ 2 := by ring
    have rust : 64 * (e2 * (p.1.density * p.1.gravity +
        p.1.surfaceTension * (k0 ^ 2 * waveSquare k)) * ks) ^ 2 =
        64 * e2 ^ 2 * (p.1.density * p.1.gravity +
          p.1.surfaceTension * (k0 ^ 2 * waveSquare k)) ^ 2 * ks ^ 2 := by ring
    rw [lean, rust]

/-! ### The meaning of the rows -/

section Meaning

variable {b : SharpBasis} {w : SharpCell} {cert : Certificate}

/-- **The meaning of the kernel rows at a scaled point.** For a physical point `p` whose
parameters are the basis words and `k0` the base word, the basis rows, the cell rows and the
rows of an along-wind mode give `SharpRows` at `scaledPoint p k0` and the instantiation of the
module documentation, with the history's `range` and `growth` rows for the duration `D` and
the growth word `g`. -/
theorem sharpRows_of_kernel_scaled (p : Point) (k0 : ℝ) (hk0 : 0 < k0)
    (depth : b.depth = p.1.depth) (density : b.density = p.1.density)
    (viscosity : b.viscosity = p.1.viscosity) (gravity : b.gravity = p.1.gravity)
    (tension : b.tension = p.1.surfaceTension) (base : b.base = k0)
    (basis : SharpBasisRows b) (rows : SharpCellRows b w cert) (k : Frequency)
    (wind : windWave k = 1) {kJ kC ks K D g : ℝ} (mode : SharpModeRows b w k kJ kC ks K)
    (range : K * D ≤ 1) (growth : 1 + K * D + (K * D) ^ 2 ≤ g) :
    SharpRows (scaledPoint p k0 hk0) k 80 16 b.normConstant b.tailConstant w.scale
      (b.budget / w.stop) w.lam w.relaxed w.norm (1 / 150) w.remote b.budget b.young
      (layerScale b w) b.shear (b.strain k) b.surface (2 * (w.relaxed + w.remote + b.strain k)) D
      (waveNumber k) (jetNative b w k) (liftNative b w k) (speedWord b w) kJ kC ks
      (kJ + kC + ks) K g := by
  have hh := p.2.depth
  have hρ := p.2.density
  have hμ := p.2.viscosity
  have t1 := rows.stopWord
  have ν : b.kinematic = p.1.viscosity / p.1.density := by
    rw [SharpBasis.kinematic, viscosity, density, div_eq_mul_inv]
  have νpos : 0 < b.kinematic := by rw [ν]; positivity
  have layer : 0 ≤ b.kinematic * w.stop := (mul_pos νpos t1).le
  have rootSq := Real.sq_sqrt layer
  have strain0 : 0 ≤ b.strain k := by
    have := basis.budgetWord
    have := basis.youngWord
    unfold SharpBasis.strain
    positivity
  have layers := sharp_layer_rows_scaled p k0 hk0 k 16 w.scale (b.budget / w.stop) b.budget
    w.remote b.tailConstant b.young (Real.sqrt (b.kinematic * w.stop)) b.shear (b.strain k)
  have ports := sharp_port_rows_scaled p k0 hk0 k wind (jetMajorant b w k) (liftMajorant b w k)
    (2 * b.shear * b.psi * Real.sqrt (b.kinematic * w.stop)) kJ kC ks b.surface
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
  refine
    { elements := by norm_num
      length := by norm_num
      ratio := basis.youngWord
      normWord := rows.normWord
      norm := ?_
      element := by norm_num
      tail := ⟨?_, ?_⟩
      inside := ?_
      amplitude := ?_
      penalty := ?_
      remoteWord := rows.remoteWord
      remote := ?_
      curvature := ?_
      main := le_rfl
      supplied :=
        { fraction := by have := basis.budgetWord; have := basis.youngWord; positivity
          share := basis.surfaceWord
          main := by have := rows.relaxedWord; have := rows.remoteWord; positivity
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
          rate := by linarith [mode.rate]
          range := range
          growth := growth } }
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
  · -- curvature, with equality
    refine layers.2.2.2.2.mpr (le_of_eq ?_)
    unfold SharpBasis.strain
    rw [ν, hq, depth]
    have := basis.youngWord.ne'
    field_simp
    ring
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

/-- **The meaning of the kernel rows.** The rows of one cell and the basis, for a cell whose
lane parameters are the basis words, give `SharpRows` at the model point `point c hc` for each
along-wind mode `m ∈ {0, 2}`, with the history's `range` and `growth`. -/
theorem sharpRows_of_kernel (c : CellData) (hc : c.Valid)
    (parameters : ∀ i, (c.parameters i : ℝ) = b.parameters i) (basis : SharpBasisRows b)
    (rows : SharpKernelRows b w cert) {m : Fin 3} (along : m ≠ 1) {D g : ℝ}
    (range : w.rate m * D ≤ 1) (growth : 1 + w.rate m * D + (w.rate m * D) ^ 2 ≤ g) :
    SharpRows (point c hc) (frequency m) 80 16 b.normConstant b.tailConstant w.scale
      (b.budget / w.stop) w.lam w.relaxed w.norm (1 / 150) w.remote b.budget b.young
      (layerScale b w) b.shear (b.strain (frequency m)) b.surface
      (2 * (w.relaxed + w.remote + b.strain (frequency m))) D (waveNumber (frequency m))
      (jetNative b w (frequency m)) (liftNative b w (frequency m)) (speedWord b w) (w.jet m)
      (w.coupling m) (w.surface m) (w.jet m + w.coupling m + w.surface m) (w.rate m) g :=
  sharpRows_of_kernel_scaled (originalPoint c hc) (c.parameters 5) (by exact_mod_cast hc.1 5)
    (parameters 0).symm (parameters 1).symm (parameters 2).symm (parameters 3).symm
    (parameters 4).symm (parameters 5).symm basis rows.cell (frequency m) (windWave_along along)
    (rows.modes m along) range growth

/-- **The box of the kernel rows.** Under the moment premise the enclosure rows put the pencil
`λ M - (a1 G - (d / t1) K)` of `80` hats on `[0, 16]` in the box of the certificate. -/
theorem sharpBox_of_kernel {γ : ℝ → ℝ} (rows : SharpCellRows b w cert)
    (profile : ErfcProfile γ b.lower b.upper) :
    cert.Encloses ((w.lam : ℂ) • massMatrix 80 16 - ((w.scale : ℂ) • shearMatrix γ 80 16 -
      ((b.budget / w.stop : ℝ) : ℂ) • stiffnessMatrix 80 16)) :=
  encloses_of_rows width_kernel (profile.continuous.intervalIntegrable_of_Icc (by norm_num))
    profile.moments rows.enclosure rows.stopWord rows.scaleWord.le rfl

end Meaning

/-! ### The history rows -/

/-- The rows of `history.rs` (`evaluate_sharp_history`) on real words, for the cells `w n`,
`n < N`: a history of at least one cell, contact `t0 (0) = 0` and `t0 (n + 1) = t1 (n)`, the
reserve `≥ 0`, positive exponent and growth words, the exponent over the per-cell maximum of the
two along-wind rates, and `growth_check` at the duration word one: `X ≤ 1`,
`1 + X + X² ≤ G`. -/
structure SharpHistoryRows (w : ℕ → SharpCell) (N : ℕ) (reserve X G : ℝ) : Prop where
  nonempty : 0 < N
  first : (w 0).start = 0
  contact : ∀ n, n + 1 < N → (w (n + 1)).start = (w n).stop
  reserveWord : 0 ≤ reserve
  exponentWord : 0 < X
  growthWord : 0 < G
  exponent : ∑ n ∈ range N, max ((w n).rate 0) ((w n).rate 2) * ((w n).stop - (w n).start) +
    reserve ≤ X
  range : X ≤ 1
  growth : 1 + X + X ^ 2 ≤ G

/-! ### The analytic premises of a history -/

/-- The analytic premises that remain, in one declaration: the shape `γ` of the step layer is
the erfc profile of `ErfcProfile` on the basis moment words, and at almost every time of each
cell the step profile of each along-wind mode obeys the exact power sums and the surface speed
formula of `StepAt`. -/
structure StepProfilePremise (h : History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (b : SharpBasis) (γ : ℝ → ℝ) (cf : Fin 3 → ℝ → DriftCoefficients) : Prop where
  profile : ErfcProfile γ b.lower b.upper
  step : ∀ n, n < N → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
    (semanticStart h initial (n + 1)), StepAt (History.point h hv) (frequency m) b (cf m t) t

/-! ### The history from the kernel -/

/-- **The drift height history from the sharp kernel.** Hypotheses, in four groups.

Kernel rows: the basis rows, the rows of every cell `n < N` (`SharpKernelRows` on the words
`w n` and the box `cert n`) and the history rows. Alignment of the contact: the lane parameters
of the history are the basis words, cell `n` runs from `t0 (n)` to `t1 (n)`, and the pi words
enclose `π` (`pi_words_of_decimal`). Analytic premises: `StepProfilePremise`. Modelling
premises: the slice of every along-wind mode at almost every time of each cell, at
`δ₁ = k0 √(ν t1)` and `S₁ = S`; the actual solution on each cell; exact joins. Words no kernel
checks yet: the drift allowances, the entry `errorRoot ≤ R 0` and the growth-free radius
recursion.

Then on every cell `n < N` the joint height error root is at most `G R (n + 1)`. -/
theorem sharp_kernel_height_history (h : History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (b : SharpBasis) (w : ℕ → SharpCell) (cert : ℕ → Certificate) {γ : ℝ → ℝ}
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (reserve X G : ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (cells : ∀ n, n < N → SharpKernelRows b (w n) (cert n))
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
  -- durations and the per-cell exponent
  have duration (n : ℕ) (hn : n < N) : (h.duration n : ℝ) = (w n).stop - (w n).start := by
    have := semanticStart_real_succ h initial n
    rw [(times n hn).1, (times n hn).2] at this
    linarith
  set x : ℕ → ℝ := fun n => max ((w n).rate 0) ((w n).rate 2) * (h.duration n : ℝ)
  have rateWord (n : ℕ) (hn : n < N) (m : Fin 3) (along : m ≠ 1) : 0 < (w n).rate m :=
    ((cells n hn).modes m along).rateWord
  have part (n : ℕ) (hn : n < N) : 0 ≤ x n :=
    mul_nonneg ((rateWord n hn 0 (by decide)).le.trans (le_max_left _ _))
      (by exact_mod_cast (hv.2 n).le)
  have exponent : ∑ n ∈ Finset.range N, max ((w n).rate 0) ((w n).rate 2) *
      (h.duration n : ℝ) ≤ X := by
    have e : ∑ n ∈ Finset.range N, max ((w n).rate 0) ((w n).rate 2) * (h.duration n : ℝ) =
        ∑ n ∈ Finset.range N, max ((w n).rate 0) ((w n).rate 2) * ((w n).stop - (w n).start) :=
      sum_congr rfl fun n hn => by rw [duration n (mem_range.mp hn)]
    rw [e]
    linarith [history.exponent, history.reserveWord]
  have single (n : ℕ) (hn : n < N) : x n ≤ X :=
    (single_le_sum (fun j hj => part j (mem_range.mp hj)) (mem_range.mpr hn)).trans exponent
  have modeRange (n : ℕ) (hn : n < N) (m : Fin 3) (along : m ≠ 1) :
      (w n).rate m * (h.duration n : ℝ) ≤ x n := by
    refine mul_le_mul_of_nonneg_right ?_ (by exact_mod_cast (hv.2 n).le)
    fin_cases m
    · exact le_max_left _ _
    · exact absurd rfl along
    · exact le_max_right _ _
  have modeGrowth (n : ℕ) (hn : n < N) (m : Fin 3) (along : m ≠ 1) :
      1 + (w n).rate m * (h.duration n : ℝ) + ((w n).rate m * (h.duration n : ℝ)) ^ 2 ≤
        1 + x n + x n ^ 2 := by
    have lower : 0 ≤ (w n).rate m * (h.duration n : ℝ) :=
      mul_nonneg (rateWord n hn m along).le (by exact_mod_cast (hv.2 n).le)
    have := modeRange n hn m along
    nlinarith
  -- the cell words on each cell
  have upto (n : ℕ) (hn : n < N) : ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)), t ≤ (w n).stop := by
    refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
    rw [← (times n hn).2]
    exact ht.2
  have rows (n : ℕ) (hn : n < N) (m : Fin 3) (along : m ≠ 1) :=
    sharpRows_of_kernel (h.cell 0) (h.cell_valid hv 0) parameters basis (cells n hn) along
      (D := (h.duration n : ℝ)) (g := 1 + x n + x n ^ 2)
      ((modeRange n hn m along).trans ((single n hn).trans history.range)) (modeGrowth n hn m along)
  refine sharp_height_history h hv initial N joined cf τ u U solution
    (g := fun n => 1 + x n + x n ^ 2) (Nn := fun _ _ => 80) (L := fun _ _ => 16)
    (C := fun _ _ => b.normConstant) (T := fun _ _ => b.tailConstant)
    (a := fun n _ => (w n).scale) (b := fun n _ => b.budget / (w n).stop)
    (lam := fun n _ => (w n).lam) (kRelax := fun n _ => (w n).relaxed)
    (astar := fun n _ => (w n).norm) (c2 := fun _ _ => 1 / 150) (r := fun n _ => (w n).remote)
    (d := fun _ _ => b.budget) (θ := fun _ _ => b.young) (δ₁ := fun n _ => layerScale b (w n))
    (S₁ := fun _ _ => b.shear) (kCurve := fun _ m => b.strain (frequency m))
    (e2 := fun _ _ => b.surface)
    (K := fun n m => 2 * ((w n).relaxed + (w n).remote + b.strain (frequency m)))
    (Tw := fun _ m => waveNumber (frequency m)) (J := fun n m => jetNative b (w n) (frequency m))
    (Cw := fun n m => liftNative b (w n) (frequency m)) (s := fun n _ => speedWord b (w n))
    (kJet := fun n m => (w n).jet m) (kLift := fun n m => (w n).coupling m)
    (kSurface := fun n m => (w n).surface m)
    (kSmall := fun n m => (w n).jet m + (w n).coupling m + (w n).surface m)
    (κ := fun n m => (w n).rate m) (γ := fun _ _ => γ) (fun n _ => cert n)
    rows
    (fun n hn m along => sharpProfile_of_erfc basis pi premise.profile)
    (fun n hn m along => sharpBox_of_kernel (cells n hn).cell premise.profile)
    (fun n hn m along => (cells n hn).cell.definite)
    slices
    (fun n hn m along => ((premise.step n hn m along).and (upto n hn)).mono
      fun t ⟨step, ht⟩ => jet_word_of_step basis (cells n hn).cell pi step ht)
    (fun n hn m along => ((premise.step n hn m along).and (upto n hn)).mono
      fun t ⟨step, ht⟩ =>
        lift_word_of_step basis (cells n hn).cell pi (windWave_along along) step ht)
    (fun n hn m along => ((premise.step n hn m along).and (upto n hn)).mono
      fun t ⟨step, ht⟩ => surface_word_of_step basis pi step ht)
    allowance allowed R entry outward X G exponent history.range history.growth

end

end Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel.SharpKernelRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel.SharpKernelRows

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel.windWave_along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel.windWave_along

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel.sharp_port_rows_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel.sharp_port_rows_scaled

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel.sharpRows_of_kernel_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel.sharpRows_of_kernel_scaled

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel.sharpRows_of_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel.sharpRows_of_kernel

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel.sharpBox_of_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel.sharpBox_of_kernel

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel.SharpHistoryRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel.SharpHistoryRows

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel.StepProfilePremise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel.StepProfilePremise

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel.sharp_kernel_height_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel.sharp_kernel_height_history
