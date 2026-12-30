import Navier.RK3Capture.EnergyWord
import Navier.RK3Capture.KineticReports
import Navier.RK3Capture.Wide

/-! From discrete energy balance to the finite binary64 residual.
The kinetic measurements round once. The extended stage rates may
differ from exact evaluations on the sampled velocities. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Finset Weighted Kinetic

namespace EnergyWord

/-- Stage reductions already include cell volume, before the time
factor and final conversion in EnergyRatesSum::weighted_total. -/
structure Rates where
  dissipation : Stage → Wide
  wallPower : Stage → Wide

def Rates.loss (r : Rates) := Wide.values r.dissipation

def Rates.wall (r : Rates) := Wide.values r.wallPower

variable {A C : Type} [Fintype A] [Fintype C] {m : Mesh A C}
  (w : Walls m) (ends : Ends A) (nu : ℝ) (v : A → Step C) (p : Stage → C → ℝ)
  (f : Stage → A → C → ℝ) (dt volume : Sample) (rates : Rates) (r : EnergyWord)

def applied (s : Stage) := work (velocity v s) (f s)

/-- Observe the two kinetic measurements and three weighted reports. -/
structure Recorded : Prop where
  before : Measured (velocity v .First) volume r.before.bits
  after : Measured (fun a => (v a).after) volume r.after.bits
  driven : ∃ left right scratch,
    Reports left right dt.bits volume.bits (applied v f) ∧
      converted left dt.bits volume.bits scratch = ok r.driven.bits
  dissipated : ∃ buf, Wide.read rates.dissipation dt buf = ok r.dissipated.bits
  wall : ∃ buf, Wide.read rates.wallPower dt buf = ok r.wall.bits

theorem Recorded.dissipated_nonneg (h : Recorded v f dt volume rates r)
    (time : 0 ≤ dt.value) (loss : ∀ s, 0 ≤ rates.loss s) : 0 ≤ r.dissipated.value := by
  obtain ⟨_, read⟩ := h.dissipated
  exact Wide.nonnegative rates.dissipation dt time loss read

def pushWork := volume.value * integrate dt.value (applied v f)

theorem Recorded.work (h : Recorded v f dt volume rates r) :
    Correct (pushWork v f dt volume)
      (Report.productSign (numerator (applied v f)) dt.bits volume.bits) r.driven.bits := by
  obtain ⟨left, right, scratch, ⟨word, correct, runs⟩, read⟩ := h.driven
  rw [Result.ok.inj ((runs scratch).1.symm.trans read)] at correct
  exact correct

/-- Common face samples and stage rates fix all five fields and the
residual word, including a possible overflow. -/
theorem Recorded.agree (left : Recorded v f dt volume rates r) {s : EnergyWord}
    (right : Recorded v f dt volume rates s) :
    r.before.bits = s.before.bits ∧ r.after.bits = s.after.bits ∧
    r.driven.bits = s.driven.bits ∧ r.dissipated.bits = s.dissipated.bits ∧
    r.wall.bits = s.wall.bits ∧
    ∃ word, ∀ a b, Ledger.read r.terms a = ok word ∧ Ledger.read s.terms b = ok word := by
  have before := left.before.agree right.before
  have after := left.after.agree right.after
  have driven := left.work.unique right.work
  obtain ⟨_, first⟩ := left.dissipated
  obtain ⟨_, second⟩ := right.dissipated
  have lost := (Wide.observed _ _ first).unique (Wide.observed _ _ second)
  obtain ⟨_, wall₁⟩ := left.wall
  obtain ⟨_, wall₂⟩ := right.wall
  have wall := (Wide.observed _ _ wall₁).unique (Wide.observed _ _ wall₂)
  have eq : r.remainder = s.remainder := by
    simp only [remainder, Sample.value, before, after, driven, lost, wall]
  obtain ⟨word, a⟩ := r.residual
  obtain ⟨other, b⟩ := s.residual
  rw [← eq] at b
  rw [b.correct.unique a.correct] at b
  exact ⟨before, after, driven, lost, wall, word, fun i j => ⟨a.runs i, b.runs j⟩⟩

def kineticGap : ℝ :=
  (r.after.value - volume.value * ∑ a, energy (v a).after) -
    (r.before.value - volume.value * ∑ a, energy (velocity v .First a))

def kineticBounds : ℝ :=
  errorBound (volume.value * ∑ a, energy (v a).after) +
    errorBound (volume.value * ∑ a, energy (velocity v .First a))

theorem Recorded.kinetic_bound (h : Recorded v f dt volume rates r) :
    |kineticGap v volume r| ≤ kineticBounds v volume :=
  (abs_sub _ _).trans (add_le_add (h.after.correct.error r.after.finite)
    (h.before.correct.error r.before.finite))

def conversionGap : ℝ :=
  (r.dissipated.value - integrate dt.value rates.loss) -
    (r.driven.value - pushWork v f dt volume) -
    (r.wall.value - integrate dt.value rates.wall)

def conversions : ℝ :=
  errorBound (integrate dt.value rates.loss) + errorBound (pushWork v f dt volume) +
    errorBound (integrate dt.value rates.wall)

theorem Recorded.bound (h : Recorded v f dt volume rates r) :
    |conversionGap v f dt volume rates r| ≤ conversions v f dt volume rates := by
  have driven := h.work
  obtain ⟨_, readWall⟩ := h.wall
  obtain ⟨_, readLoss⟩ := h.dissipated
  have wall := Wide.observed _ _ readWall
  have lost := Wide.observed _ _ readLoss
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (lost.error r.dissipated.finite) (driven.error r.driven.finite)))
    (wall.error r.wall.finite))

variable [DecidableEq A]

def reductionGap (s : Stage) : ℝ :=
  (rates.loss s - volume.value * w.dissipation ends nu (velocity v s)) -
    (rates.wall s - volume.value * w.wallPower ends nu (velocity v s))

/-- Signed identity before the last rounding. Includes an explicit
correction for nonzero divergence and all stage perturbations. -/
theorem decomposition (closed : ∀ s, w.Closed (velocity v s)) :
    r.remainder =
      defectEnergy v dt.value volume.value +
      perturbation w ends nu v p f dt.value volume.value +
      kineticGap v volume r + integrate dt.value (reductionGap w ends nu v volume rates) +
      conversionGap v f dt volume rates r := by
  rw [← Kinetic.balance w ends nu v p f dt.value volume.value closed]
  simp only [remainder, kineticGap, conversionGap, pushWork, applied, integrate, reductionGap]
  ring

/-- Bound the residual relative to the RK3 time defect. Six rounding
bounds accompany the stage perturbations and rate reduction gap. -/
theorem ledger_error (closed : ∀ s, w.Closed (velocity v s))
    (entries : Recorded v f dt volume rates r)
    {word : U64} {scratch : Storage} (actual : Ledger.read r.terms scratch = ok word)
    (finite : exponent word < 2047) :
    |realValue word - defectEnergy v dt.value volume.value| ≤
      errorBound r.remainder + (conversions v f dt volume rates +
        (|perturbation w ends nu v p f dt.value volume.value| + kineticBounds v volume +
          |integrate dt.value (reductionGap w ends nu v volume rates)|)) := by
  have total := r.observed actual
  apply (abs_sub_le _ r.remainder _).trans
  apply add_le_add (total.correct.error finite)
  rw [decomposition w ends nu v p f dt volume rates r closed,
    show ∀ a b c d e : ℝ, a + b + c + d + e - a = e + (b + c + d) by intros; ring]
  exact (abs_add_le _ _).trans (add_le_add entries.bound ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl entries.kinetic_bound)) le_rfl)))

theorem exact_stages (closed : ∀ s, w.Closed (velocity v s))
    (steps : ∀ a, (v a).Follows dt.value) (sol : ∀ s, m.Solenoidal (velocity v s))
    (evolution : ∀ s a, (v a).rate s = w.momentum ends nu (velocity v s) (p s) (f s) a)
    (loss : ∀ s, rates.loss s = volume.value * w.dissipation ends nu (velocity v s))
    (wall : ∀ s, rates.wall s = volume.value * w.wallPower ends nu (velocity v s))
    (entries : Recorded v f dt volume rates r)
    {word : U64} {scratch : Storage} (actual : Ledger.read r.terms scratch = ok word)
    (finite : exponent word < 2047) :
    |realValue word - defectEnergy v dt.value volume.value| ≤
      errorBound r.remainder + (conversions v f dt volume rates + kineticBounds v volume) := by
  have bound := ledger_error w ends nu v p f dt volume rates r closed entries actual finite
  have rates_exact : integrate dt.value (reductionGap w ends nu v volume rates) = 0 := by
    simp [reductionGap, integrate, loss, wall]
  rwa [perturbation_zero w ends nu v p f _ _ steps sol evolution, rates_exact, abs_zero,
    zero_add, add_zero] at bound

end EnergyWord

/-- info: 'Navier.RK3Capture.EnergyWord.decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.decomposition

/-- info: 'Navier.RK3Capture.EnergyWord.Recorded.dissipated_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Recorded.dissipated_nonneg

/-- info: 'Navier.RK3Capture.EnergyWord.Recorded.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Recorded.agree

/-- info: 'Navier.RK3Capture.EnergyWord.Recorded.kinetic_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Recorded.kinetic_bound

/-- info: 'Navier.RK3Capture.EnergyWord.Recorded.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Recorded.bound

/-- info: 'Navier.RK3Capture.EnergyWord.ledger_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.ledger_error

/-- info: 'Navier.RK3Capture.EnergyWord.exact_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.exact_stages

end
end Navier.RK3Capture
