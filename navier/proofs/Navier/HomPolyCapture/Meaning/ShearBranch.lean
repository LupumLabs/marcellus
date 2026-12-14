import Navier.Analysis.ShearOptimizedTaylor
import Navier.HomPolyCapture.Meaning.ShearRetiming
import Navier.Analysis.ShearRotation
import Navier.Analysis.ShearFourierObservation
import Navier.HomPolyCapture.Meaning.StrictRatio

/-!
#. Strict margins for the real mild equations

The grid is measured in units of 10⁻⁹ in amplitude. For the forward
equation and the first contraction row we compare the nonlinear term
with the slack left by the propagated normalization. The backward
equation is the first constraint to fail on this grid.
-/

namespace Navier.HomPolyCapture.Meaning.ShearBranch

open Navier.Shear.Nonlinear.MildSystem

set_option autoImplicit false

def forward (n : ℕ) : StrictRatio := ⟨n * 50 * 250^2, 10^9, 88, 5⟩

def backward (n : ℕ) : StrictRatio := ⟨n * 100 * 250 * 62, 5 * 10^9, 2, 5⟩

def row₁ (n : ℕ) : StrictRatio := ⟨n * 50 * 500, 10^9, 9, 250⟩

def row₂ (n : ℕ) : StrictRatio := ⟨n * 100 * (250 + 250 * 62 / 5), 10^9, 43, 50⟩

def Fits (n : ℕ) : Prop :=
  (forward n).Fits ∧ (backward n).Fits ∧ (row₁ n).Fits ∧ (row₂ n).Fits

def Accepted (n : ℕ) : Prop :=
  (forward n).Accepted ∧ (backward n).Accepted ∧ (row₁ n).Accepted ∧ (row₂ n).Accepted

private theorem fits : Fits 1290 ∧ Fits 1291 ∧ Fits 10000000 := by
  unfold Fits StrictRatio.Fits
  repeat' first | rfl | constructor

/-- For any grid point with lossless encoding, strict acceptance is
equivalent to staying at or below the last passing tick. -/
theorem accepted_iff {n : ℕ} (fit : Fits n) : Accepted n ↔ n ≤ 1290 := by
  rw [Accepted, (forward n).accepted_iff fit.1, (backward n).accepted_iff fit.2.1,
    (row₁ n).accepted_iff fit.2.2.1, (row₂ n).accepted_iff fit.2.2.2]
  norm_num [forward, backward, row₁, row₂]
  omega

theorem margins : Accepted 1290 := (accepted_iff fits.1).mpr le_rfl

theorem next_tick :
    (forward 1291).Accepted ∧ ¬ (backward 1291).Accepted ∧
    (row₁ 1291).Accepted ∧ (row₂ 1291).Accepted := by
  obtain ⟨f, b, x, y⟩ := fits.2.1
  rw [(forward 1291).accepted_iff f, (backward 1291).accepted_iff b,
    (row₁ 1291).accepted_iff x, (row₂ 1291).accepted_iff y]
  decide

theorem one_percent :
    ¬ (forward 10000000).Accepted ∧ ¬ (backward 10000000).Accepted ∧
    ¬ (row₁ 10000000).Accepted ∧ ¬ (row₂ 10000000).Accepted := by
  obtain ⟨f, b, x, y⟩ := fits.2.2
  rw [(forward 10000000).accepted_iff f, (backward 10000000).accepted_iff b,
    (row₁ 10000000).accepted_iff x, (row₂ 10000000).accepted_iff y]
  decide

/-- Convert the four checked ratios to real estimates for every
amplitude below the checked endpoint. -/
theorem checks_of_accepted {n : ℕ} {ε : ℝ} (fit : Fits n) (ok : Accepted n)
    (h : ε ≤ (n : ℝ) / 10^9) : RealChecks ε := by
  obtain ⟨f, b, x, y⟩ := fit
  obtain ⟨hf, hb, hx, hy⟩ := ok
  constructor
  · have a := (forward n).bound f hf (by change 0 < 5; decide) rfl
    norm_num [forward] at a
    linarith only [a, h]
  · have a := (backward n).bound b hb (by change 0 < 5; decide) rfl
    norm_num [backward] at a
    linarith only [a, h]
  · have a := (row₁ n).bound x hx (by change 0 < 250; decide) rfl
    norm_num [row₁] at a
    linarith only [a, h]
  · have a := (row₂ n).bound y hy (by change 0 < 50; decide) rfl
    norm_num [row₂] at a
    linarith only [a, h]

theorem checks {ε : ℝ} (h : ε ≤ 0.00000129) : RealChecks ε :=
  checks_of_accepted fits.1 margins (h.trans (by norm_num))

/-- Rejection at 1291 is strict even for the non-strict real test.
This obstructs the chosen budget, without ruling out a solution. -/
theorem obstruction {ε : ℝ} (h : 0.000001291 ≤ ε) : ¬ RealChecks ε := by
  intro test
  linarith only [h, test.backward]

open Navier.Shear.Nonlinear Set

/-- From checked scalar margins and operator data to a unique mild branch
in the box and quantitative selection in the full weak class. -/
theorem validated {X V H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : EnergyForms V H} {T ε : ℝ} (E : Evolution X P T)
    (hT : T ∈ Icc (0 : ℝ) 0.7) (hε : ε ∈ Icc (0 : ℝ) 0.00000129) :
    ∃! z, E.system.InRealBall z ∧ E.system.Solves ε z ∧
      Selected P T ε (E.eval T E.seed.p) (E.path (ε • z.1)) :=
  E.branch hT hε.1 (checks hε.2)

open Navier.Shear.Nonlinear.Rotation
open scoped InnerProductSpace

/-- An attained optimum with two nonconstant paths and no operator hypotheses. -/
theorem moving_optimizer {T ε : ℝ} (hT : T ∈ Icc (0.598 : ℝ) 0.7)
    (hε : ε ∈ Ioc (0 : ℝ) 0.00000129) :
    ∃ W ψ, Nonempty (RegularPair model W ψ T) ∧ ψ T = detector ∧
      W 0 = ε • NormedSpace.normalize (ψ 0) ∧
      (∃ s ∈ Icc 0 T, W s ≠ W 0) ∧ (∃ s ∈ Icc 0 T, ψ s ≠ ψ 0) ∧
      Selected model T ε detector W ∧
      IsGreatest ((fun v : ℝ → Plane => ⟪detector, v T⟫_ℝ) '' competitors model T ε)
        ⟪detector, W T⟫_ℝ ∧
      ∀ v ∈ competitors model T ε, ⟪detector, v T⟫_ℝ = ⟪detector, W T⟫_ℝ →
        EqOn v W (Icc 0 T) := by
  obtain ⟨W, ψ, pair, terminal, radial, sel, fw, bw⟩ := coupled hT hε.1 (checks hε.2)
  exact ⟨W, ψ, pair, terminal, radial, fw, bw, sel, sel.greatest hε.1, fun _ => sel.unique⟩

/-- The signed Fourier equations and the attained full three-dimensional
weak maximum at each fixed observation time in the real window. -/
theorem fourier {T ε : ℝ} (hT : T ∈ Icc (0.598 : ℝ) 0.7)
    (hε : ε ∈ Ioc (0 : ℝ) 0.00000129) :
    ∃! z, (Fourier.system hT).InRealBall z ∧ (Fourier.system hT).Solves ε z ∧
      Fourier.Coupled hT ε (ε • z.1) z.2 ∧ Fourier.Maximum hT ε (Fourier.path hT (ε • z.1)) :=
  Fourier.maximum hT hε.1 (checks hε.2)

/-- The positive-mode reading includes the energy normalization. Equal
readings in modulus force equality of paths after one translation. -/
theorem physical {T ε : ℝ} (hT : T ∈ Icc (0.598 : ℝ) 0.7)
    (hε : ε ∈ Ioc (0 : ℝ) 0.00000129) :
    ∃ W ∈ competitors Fourier.forms T ε, ‖W 0‖ = ε ∧
      IsGreatest (energies (competitors Fourier.forms T ε) Fourier.reading T)
        (‖Fourier.reading (W T)‖^2) ∧
      ∀ v ∈ competitors Fourier.forms T ε,
        ‖Fourier.reading (v T)‖^2 = ‖Fourier.reading (W T)‖^2 →
          ∃ q : Circle, EqOn (fun s => Fourier.translateEnergy q (v s)) W (Icc 0 T) := by
  obtain ⟨z, ⟨_, _, _, h⟩, _⟩ := fourier hT hε
  exact ⟨_, h.selected.witness, h.selected.saturated, h.physical, fun _ => h.unique_phase⟩

open Fourier
open scoped ContDiff

theorem valid_margins : ValidMargins := fun h => checks h.2

theorem smooth : ContDiffOn ℝ ∞ normalized window := smooth_optimum valid_margins

/-- Derivative of the physical weak optimum, including its energy scaling. -/
theorem derivative {T ε : ℝ} (ht : T ∈ Ioo (0.598 : ℝ) 0.7)
    (he : ε ∈ Ioo (0:ℝ) 0.00000129) :
    let hT := Ioo_subset_Icc_self ht
    ∃ z v, Realizes hT ε z ∧
      ClockTangent (seed hT) (interaction hT false) (interaction hT true)
        (clock hT false) (clock hT true) T ε z v ∧ ‖v‖ ≤ 310000 ∧
      HasDerivAt (fun t => optimum t ε)
        (ε^2 * (2 * detectorCLM hT z.1 * detectorCLM hT v.1)) T := by
  obtain ⟨z,v,hz,hv,hb,hd⟩ := time_tangent valid_margins ht
    (show |ε| < 0.00000129 by rw [abs_of_pos he.1]; exact he.2)
  exact ⟨z,v,hz,hv,hb,(hd.const_mul (ε^2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => (normalized_physical t he.1).symm)⟩

theorem coefficient {T : ℝ} (ht : T ∈ Ioo (0.598 : ℝ) 0.7) :
    let hT := Ioo_subset_Icc_self ht
    correction T = amplitudeCoeff (seed hT) (interaction hT false)
      (interaction hT true) (detectorCLM hT) :=
  correction_formula valid_margins ht

theorem taylor {t ε : ℝ} (ht : t ∈ Ioo (0.598 : ℝ) 0.7)
    (he : |ε| < 0.00000129) (i : ℕ) (hi : i ≤ 2) :
    |iteratedDeriv i (fun s => normalized (s,ε)) t - iteratedDeriv i G t -
      ε^2 * iteratedDeriv i correction t| ≤ 24 * 10^40 * (10^6:ℝ)^i * ε^4 :=
  taylor_bound valid_margins ht he i hi

theorem secants {ε : ℝ} (he : |ε| ≤ 1 / 10^19) :
    Retiming.Curvature (fun t => normalized (t,ε)) 0.62329 0.67330 8 10 :=
  Fourier.curvature valid_margins he

/-- The time maximizer is strict on the entire closed Fourier window.
The estimates compare its detector energy to the reading at the linear peak. -/
theorem timing {T ε : ℝ} (peak : LinearPeak T) (he : ε ∈ Ioc (0:ℝ) (1 / 10^19)) :
    let k := deriv correction T
    let g := iteratedDeriv 2 G T
    ∃ p, WindowPeak T ε p ∧
      (∀ t ∈ Icc (0.598:ℝ) 0.7, t ≠ p → optimum t ε < optimum p ε) ∧
      |p-T + ε^2*k/g| ≤ 3 * 10^61 * ε^4 ∧
      |optimum p ε - optimum T ε + ε^6*k^2/(2*g)| ≤ 10^90 * ε^8 := by
  intro k g
  obtain ⟨p,win⟩ := window_peak valid_margins peak ((abs_of_pos he.1).le.trans he.2)
  have h := win.expansion valid_margins peak he (by norm_num) win.distance
  refine ⟨p,win, fun _ ht => win.physical he.1 ht, h.1.trans ?_, h.2.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    have cap := pow_le_pow_left₀ he.1.le he.2 2
    norm_num at cap ⊢
    linarith only [cap]

/-- Only a slope identification at the exact anchor is required to
transfer the checked polynomial sign to this window. -/
theorem earlier_of_identification {T ε : ℝ} (peak : LinearPeak T)
    (he : ε ∈ Ioc (0:ℝ) (1 / 10^25)) (identify : deriv correction T = deriv quartic T) :
    ∃ p, WindowPeak T ε p ∧ T-p ∈ Icc (0.0746 * ε^2) (0.094 * ε^2) := by
  obtain ⟨p,win⟩ := window_peak valid_margins peak
    ((abs_of_pos he.1).le.trans (he.2.trans (by norm_num)))
  exact ⟨p,win,win.earlier valid_margins peak he (identify.symm ▸ ShearRetiming.slope peak)⟩

end Navier.HomPolyCapture.Meaning.ShearBranch

/-- info: 'Navier.HomPolyCapture.Meaning.ShearBranch.accepted_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearBranch.accepted_iff

/-- info: 'Navier.HomPolyCapture.Meaning.ShearBranch.margins' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearBranch.margins

/-- info: 'Navier.HomPolyCapture.Meaning.ShearBranch.next_tick' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearBranch.next_tick

/-- info: 'Navier.HomPolyCapture.Meaning.ShearBranch.one_percent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearBranch.one_percent

/-- info: 'Navier.HomPolyCapture.Meaning.ShearBranch.checks_of_accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearBranch.checks_of_accepted

/-- info: 'Navier.HomPolyCapture.Meaning.ShearBranch.checks' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearBranch.checks

/-- info: 'Navier.HomPolyCapture.Meaning.ShearBranch.obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearBranch.obstruction

/-- info: 'Navier.HomPolyCapture.Meaning.ShearBranch.validated' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearBranch.validated

/-- info: 'Navier.HomPolyCapture.Meaning.ShearBranch.moving_optimizer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearBranch.moving_optimizer

/-- info: 'Navier.HomPolyCapture.Meaning.ShearBranch.fourier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearBranch.fourier

/-- info: 'Navier.HomPolyCapture.Meaning.ShearBranch.physical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearBranch.physical

/-- info: 'Navier.HomPolyCapture.Meaning.ShearBranch.valid_margins' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearBranch.valid_margins

/-- info: 'Navier.HomPolyCapture.Meaning.ShearBranch.smooth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearBranch.smooth

/-- info: 'Navier.HomPolyCapture.Meaning.ShearBranch.derivative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearBranch.derivative

/-- info: 'Navier.HomPolyCapture.Meaning.ShearBranch.coefficient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearBranch.coefficient

/-- info: 'Navier.HomPolyCapture.Meaning.ShearBranch.taylor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearBranch.taylor

/-- info: 'Navier.HomPolyCapture.Meaning.ShearBranch.secants' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearBranch.secants

/-- info: 'Navier.HomPolyCapture.Meaning.ShearBranch.timing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearBranch.timing

/-- info: 'Navier.HomPolyCapture.Meaning.ShearBranch.earlier_of_identification' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearBranch.earlier_of_identification
