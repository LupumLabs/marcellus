import Navier.Analysis.ShearJetBudget
import Navier.Analysis.ShearObservable
import Navier.HomPolyCapture.Meaning.StrictRatio

/-!
# Strict margins for the nonlinear shear law

Compare the enclosed coefficient magnitude with the optimized remainder.
The normalized trial uses a tighter peak enclosure than the earlier jets.
Rejecting a larger amplitude leaves its sign unresolved.
-/

namespace Navier.HomPolyCapture.Meaning.ShearQuartic

open Navier.Shear.Nonlinear Set

set_option autoImplicit false

def coefficient : StrictRatio := ⟨3, 10, 7302860031, 23600000000⟩

def remainder (tick : ℕ) : StrictRatio := ⟨54 * 10^35 * tick^2, 10^38, 3, 10⟩

private theorem fits : coefficient.Fits ∧ (remainder 2).Fits ∧ (remainder 3).Fits := by
  unfold StrictRatio.Fits
  repeat' first | rfl | constructor

theorem margins : coefficient.Accepted ∧ (remainder 2).Accepted ∧ ¬ (remainder 3).Accepted := by
  rw [coefficient.accepted_iff fits.1, (remainder 2).accepted_iff fits.2.1,
    (remainder 3).accepted_iff fits.2.2]
  decide

def absorption (tick : ℕ) : StrictRatio := ⟨16 * 12 * 404^2 * tick, 10^8, 4, 5⟩

def jetRemainder : StrictRatio := ⟨26 * 10^11 * 2^2, 10^16, 3, 10⟩

private theorem jet_fits : (absorption 2).Fits ∧ (absorption 3).Fits ∧ jetRemainder.Fits := by
  unfold StrictRatio.Fits
  repeat' first | rfl | constructor

theorem jet_margins :
    (absorption 2).Accepted ∧ ¬ (absorption 3).Accepted ∧ jetRemainder.Accepted := by
  rw [(absorption 2).accepted_iff jet_fits.1, (absorption 3).accepted_iff jet_fits.2.1,
    jetRemainder.accepted_iff jet_fits.2.2]
  decide

variable {T ε : ℝ}

/-- Sign for the specified terminal polynomial, independent of PDE existence. -/
theorem negative (p : LinearPeak T) : quartic T < -3 / 10 := by
  have lower : (3 : ℝ) / 10 < 7302860031 / 23600000000 := by
    simpa only [coefficient, Nat.cast_ofNat] using
      coefficient.bound fits.1 margins.1 (by decide) rfl
  refine lt_of_le_of_lt ?_ (show -(7302860031 / 23600000000 : ℝ) < -3 / 10 by
    rw [neg_div]; exact neg_lt_neg lower)
  unfold quartic
  rw [div_le_iff₀ (by linarith [p.height.1] : 0 < G T)]
  linarith only [p.height.2, p.numerator_bound]

private theorem sign_of_margin (p : LinearPeak T) {value D r : ℝ} (hD : 0 ≤ D)
    (err : |value - ε^2 * G T - ε^4 * quartic T| ≤ D * ε^6)
    (hε : ε ∈ Ioc (0 : ℝ) r) (margin : D * r^2 < 3 / 10) :
    value < ε^2 * G T := by
  have small := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.1.le hε.2 2)
    hD) margin
  have neg : quartic T + D * ε^2 < 0 := by linarith [negative p]
  have := hε.1
  linarith only [(abs_le.mp err).2, mul_neg_of_pos_of_neg (show 0 < ε^4 by positivity) neg]

/-- The analytic input concerns all competitors at each fixed time.
No assumption about attainment or differentiability of the supremum. -/
theorem below_linear (p : LinearPeak T) {J : ℝ → ℝ} (err : Timewise J ε)
    (hε : ε ∈ Ioc (0 : ℝ) (2 / 10^19)) :
    sSup (J '' Icc (0 : ℝ) 1) < ε^2 * G T := by
  apply sign_of_margin p (by positivity) (p.optimized err) hε
  convert (remainder 2).bound fits.2.1 margins.2.1 (by decide) rfl using 1 <;>
    norm_num [remainder]

/-- A finite trial for every terminal time suffices, conditional on the
weak comparisons, coefficient identification and feasible lower inputs. -/
theorem below_linear_of_jets {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Set (ℝ → H)} {C : H → ℂ} (p : LinearPeak T)
    (hε : ε ∈ Ioc (0 : ℝ) (2 / 10^8)) (cover : JetCover S C ε) :
    sSup ((fun t => sSup (energies S C t)) '' Icc (0 : ℝ) 1) < ε^2 * G T := by
  apply sign_of_margin p (by positivity) (p.jet_optimized hε cover) hε
  convert jetRemainder.bound jet_fits.2.2 jet_margins.2.2 (by decide) rfl using 1 <;>
    norm_num [jetRemainder]

/-- Keep the tighter height bound. Rounding G(T) up to 2.36 loses
the last digits needed for the 0.30954 comparison. -/
def peakLoss : StrictRatio := ⟨30954, 100000, 7302860031, 23592606130⟩

def residualCost (tick : ℕ) : StrictRatio := ⟨241200 * tick^2, 10^8, 30954, 100000⟩

private theorem residual_fits :
    peakLoss.Fits ∧ (residualCost 11).Fits ∧ (residualCost 12).Fits := by
  unfold StrictRatio.Fits
  repeat' first | rfl | constructor

theorem residual_margins :
    peakLoss.Accepted ∧ (residualCost 11).Accepted ∧ ¬ (residualCost 12).Accepted := by
  rw [peakLoss.accepted_iff residual_fits.1, (residualCost 11).accepted_iff residual_fits.2.1,
    (residualCost 12).accepted_iff residual_fits.2.2]
  decide

theorem peak_loss (p : LinearPeak T) : quartic T ≤ -0.30954 := by
  have lower : (30954 : ℝ) / 100000 < 7302860031 / 23592606130 := by
    simpa only [peakLoss, Nat.cast_ofNat] using
      peakLoss.bound residual_fits.1 residual_margins.1 (by decide) rfl
  refine le_trans (b := -(7302860031 / 23592606130 : ℝ)) ?_ (by linarith only [lower])
  rw [quartic, div_le_iff₀ (by linarith [p.height.1] : 0 < G T)]
  linarith only [p.height.2, p.numerator_bound]

/-- The comparison must cover the full ball at every terminal time. -/
theorem below_linear_of_residuals {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Set (ℝ → H)} {C : H → ℂ} (p : LinearPeak T)
    (he : ε ∈ Ioc (0 : ℝ) (11 / 10000)) (cover : ResidualCover S C ε) :
    sSup ((fun t => sSup (energies S C t)) '' Icc (0 : ℝ) 1) < ε^2 * G T := by
  have margin : 241200 * (11 / 10000 : ℝ)^2 < 0.30954 := by
    convert (residualCost 11).bound residual_fits.2.1 residual_margins.2.1 (by decide) rfl
      using 1 <;> norm_num [residualCost]
  have remain : 0 < 0.30954 - 241200 * ε^2 := by
    linarith only [margin, pow_le_pow_left₀ he.1.le he.2 2]
  exact (p.residual_upper he cover (peak_loss p)).trans_lt
    (sub_lt_self _ (mul_pos (pow_pos he.1 4) remain))

def solenoidalCost (tick : ℕ) : StrictRatio := ⟨109040 * tick^2, 10^8, 30954, 100000⟩

private theorem solenoidal_fits :
    (solenoidalCost 16).Fits ∧ (solenoidalCost 17).Fits := by
  unfold StrictRatio.Fits
  repeat' first | rfl | constructor

theorem solenoidal_margins :
    (solenoidalCost 16).Accepted ∧ ¬ (solenoidalCost 17).Accepted := by
  rw [(solenoidalCost 16).accepted_iff solenoidal_fits.1,
    (solenoidalCost 17).accepted_iff solenoidal_fits.2]
  decide

/-- Use the full lattice form and initial-time weak tests. The finite
reference and its pointwise estimates remain physical inputs. -/
theorem below_linear_of_observable {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : EnergyForms V H} {S : Set (ℝ → H)} {C : H → ℂ} (p : LinearPeak T)
    (he : ε ∈ Ioc (0 : ℝ) (1/625)) (fourier : P.Fourier) (cover : ObservableCover P S C ε) :
    sSup ((fun t => sSup (energies S C t)) '' Icc (0 : ℝ) 1) < ε^2 * G T := by
  have margin : 109040 * (1/625 : ℝ)^2 < 0.30954 := by
    convert (solenoidalCost 16).bound solenoidal_fits.1 solenoidal_margins.1 (by decide) rfl
      using 1 <;> norm_num [solenoidalCost]
  have remain : 0 < 0.30954 - 109040 * ε^2 := by
    linarith only [margin, pow_le_pow_left₀ he.1.le he.2 2]
  exact (p.solenoidal_upper he (cover.residual fourier he) (peak_loss p)).trans_lt
    (sub_lt_self _ (mul_pos (pow_pos he.1 4) remain))

end Navier.HomPolyCapture.Meaning.ShearQuartic

/-- info: 'Navier.HomPolyCapture.Meaning.ShearQuartic.margins' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearQuartic.margins

/-- info: 'Navier.HomPolyCapture.Meaning.ShearQuartic.negative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearQuartic.negative

/-- info: 'Navier.HomPolyCapture.Meaning.ShearQuartic.below_linear' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearQuartic.below_linear

/-- info: 'Navier.HomPolyCapture.Meaning.ShearQuartic.jet_margins' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearQuartic.jet_margins

/-- info: 'Navier.HomPolyCapture.Meaning.ShearQuartic.below_linear_of_jets' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearQuartic.below_linear_of_jets

/-- info: 'Navier.HomPolyCapture.Meaning.ShearQuartic.residual_margins' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearQuartic.residual_margins

/-- info: 'Navier.HomPolyCapture.Meaning.ShearQuartic.peak_loss' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearQuartic.peak_loss

/-- info: 'Navier.HomPolyCapture.Meaning.ShearQuartic.below_linear_of_residuals' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearQuartic.below_linear_of_residuals

/-- info: 'Navier.HomPolyCapture.Meaning.ShearQuartic.solenoidal_margins' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearQuartic.solenoidal_margins

/-- info: 'Navier.HomPolyCapture.Meaning.ShearQuartic.below_linear_of_observable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearQuartic.below_linear_of_observable
