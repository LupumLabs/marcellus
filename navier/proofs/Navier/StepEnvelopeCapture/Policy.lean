import Navier.StepEnvelopeCapture.Arithmetic
import Navier.StepLimit.Stability

/-! From nonnegative channel bounds through the extracted policy to
a binary64 step and the frozen RK3 response. -/

namespace Navier.StepEnvelopeCapture

open Aeneas Aeneas.Std Result WP NavierStepSignificandCapture NavierStepEnvelopeCapture
open Navier.StepReciprocalCapture Navier.StepLimit Navier.RK3Capture NavierRK3Capture

set_option autoImplicit false
set_option exponentiation.threshold 4096
noncomputable section

def decode (w : U64) : Result Amount := do
  let p ← significand.decode w
  if w.val = 0 then ok .zero else upper 0 p

theorem positive (w : U64) (lo : w.val ≠ 0) (hi : w.val < infinity) :
    ∃ a : Positive, decode w = ok (.finite a) ∧ a.value = seconds w := by
  obtain ⟨p, run, value⟩ := spec_imp_exists (StepSignificandCapture.decode_spec w hi)
  rw [if_neg lo] at value
  obtain ⟨low, high, m, norm, eq⟩ := value
  obtain ⟨a, up, rep⟩ := stored p 0 m norm (by unfold bottom top; omega)
  refine ⟨a, ?_, ?_⟩
  · simp only [decode, run, bind_tc_ok, if_neg lo, up]
  · rw [rep, zero_add, eq]

def region : Result (envelope.Region Amount) := do
  let real ← decode rk3.REAL_REACH_BITS
  let imaginary ← decode 4613937818241073152#u64
  let change ← decode 4621819117588971520#u64
  ok ⟨real, imaginary, change⟩

theorem constants :
    ∃ a b c : Positive, region = ok ⟨.finite a, .finite b, .finite c⟩ ∧
      a.value = realAxis ∧ b.value = imaginarySq ∧ c.value = changeWeight := by
  obtain ⟨a, real, eq⟩ := positive rk3.REAL_REACH_BITS
    (by unfold rk3.REAL_REACH_BITS; decide) (by unfold rk3.REAL_REACH_BITS; decide)
  obtain ⟨b, im, three⟩ := positive 4613937818241073152#u64 (by decide) (by decide)
  obtain ⟨c, change, ten⟩ := positive 4621819117588971520#u64 (by decide) (by decide)
  obtain ⟨_, _, _, _, _, ieq⟩ := axes
  refine ⟨a, b, c, ?_, eq, ?_, ?_⟩
  · simp only [region, real, im, change, bind_tc_ok]
  · rw [three, ieq, seconds, show Navier.SourceProofs.Word.magnitude 4613937818241073152#u64 =
      3 * 2 ^ 1074 by decide]
    norm_num
  · rw [ten, weight, seconds, show Navier.SourceProofs.Word.magnitude 4621819117588971520#u64 =
      10 * 2 ^ 1074 by decide]
    norm_num

structure Damping where
  viscosity : ℝ
  diffusivity : ℝ
  drag : ℝ
  viscosity_nonneg : 0 ≤ viscosity
  diffusivity_nonneg : 0 ≤ diffusivity
  drag_nonneg : 0 ≤ drag

structure Encloses (c : envelope.Channels Amount) (r : Rates) (d : Damping) : Prop where
  damping : r.damping ≤ max (d.viscosity + d.drag) d.diffusivity
  viscosity : Covers c.viscosity d.viscosity
  diffusivity : Covers c.diffusivity d.diffusivity
  drag : Covers c.drag d.drag
  advection : Covers c.advection r.advection
  change : Covers c.change_root (Real.sqrt r.change)
  flux : Covers c.flux r.flux

def inverse (h : Hints) (c : envelope.Channels Amount) : Result Amount := do
  let axes ← region
  envelope.inverse_limit (arithmetic h) c axes


theorem policy (h : Hints) {c : envelope.Channels Amount} {r : Rates} {d : Damping}
    (bounds : Encloses c r d) : inverse h c ⦃ a => Covers a r.inverseLimit ⦄ := by
  obtain ⟨real, im, change, inputs, ra, ia, wt⟩ := constants
  obtain ⟨_, inward, _, _, _, three⟩ := axes
  obtain ⟨v, addDrag, vd⟩ := spec_imp_exists (add_spec
    d.viscosity_nonneg d.drag_nonneg bounds.viscosity bounds.drag)
  obtain ⟨damped, choose, maximum⟩ := spec_imp_exists (max_spec
    (add_nonneg d.viscosity_nonneg d.drag_nonneg) d.diffusivity_nonneg vd bounds.diffusivity)
  obtain ⟨w, root, up⟩ := square_spec h .Up change
  have w0 : 0 ≤ changeWeight := by rw [weight]; norm_num
  have wle : Real.sqrt changeWeight ≤ w.value :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt w0, ← wt]; exact up) w.pos.le
  obtain ⟨f, combine, scale⟩ := spec_imp_exists
    (hypot_spec h (Real.sqrt_nonneg _) r.flux_nonneg bounds.change bounds.flux)
  rw [Real.sq_sqrt r.change_nonneg] at scale
  obtain ⟨g, times, growth⟩ := spec_imp_exists
    (mul_spec w (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) wle scale)
  rw [← Real.sqrt_mul w0] at growth
  obtain ⟨adv, increase, wave⟩ := spec_imp_exists
    (add_spec r.advection_nonneg (Real.sqrt_nonneg _) bounds.advection growth)
  obtain ⟨den, down, lower⟩ := square_spec h .Down im
  have dle : den.value ≤ Real.sqrt 3 :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), ← three, ← ia]; exact lower)
      (Real.sqrt_nonneg _)
  have wave0 := r.advection_nonneg.trans r.waves
  obtain ⟨y, divideIm, yle⟩ := spec_imp_exists (div_spec den wave0 wave dle)
  obtain ⟨x, divideRe, xle⟩ := spec_imp_exists
    (div_spec real r.damping_nonneg (maximum.weaken bounds.damping) (ra.le.trans inward.le))
  have re0 := div_nonneg r.damping_nonneg (real.pos.le.trans (ra.le.trans inward.le))
  obtain ⟨a, finish, bound⟩ := spec_imp_exists
    (hypot_spec h re0 (div_nonneg wave0 (Real.sqrt_nonneg _)) xle yle)
  rw [div_pow r.wave, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at bound
  simp only [inverse, inputs, envelope.inverse_limit, arithmetic, addDrag, choose, root, combine,
    times, increase, down, divideIm, divideRe, finish, bind_tc_ok, spec_ok]
  exact bound

def step (h : Hints) (c : envelope.Channels Amount) : Result U64 := do
  let a ← inverse h c
  limit a

/-- Every finite time step admitted by the computed word is within the
exact ellipse limit and contracts every frozen mode in the enlarged box. -/
theorem accepted (h : Hints) {c : envelope.Channels Amount} {r : Rates} {d : Damping}
    (bounds : Encloses c r d) :
    step h c ⦃ b => ∀ dt : U64, dt.val < infinity → dt.val ≤ b.val →
      seconds dt * r.inverseLimit ≤ 1 ∧
      ∀ x y : ℝ, 0 ≤ x → x ≤ r.damping → |y| ≤ r.wave → ∀ z : Mode,
        normSq (response (seconds dt*x) (seconds dt*y) z) ≤ normSq z ⦄ := by
  obtain ⟨a, run, covers⟩ := spec_imp_exists (policy h bounds)
  obtain ⟨b, result, safe⟩ := spec_imp_exists (accepts a _ covers)
  simp only [step, run, bind_tc_ok, result, spec_ok]
  intro dt finite fits
  have ok := safe dt finite fits
  refine ⟨ok, fun x y hx small imag z => ?_⟩
  exact contracts _ _ z (r.inside _ x y (duration_nonneg dt) ok hx small imag)

end
/-- info: 'Navier.StepEnvelopeCapture.constants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constants

/-- info: 'Navier.StepEnvelopeCapture.policy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms policy

/-- info: 'Navier.StepEnvelopeCapture.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted

end Navier.StepEnvelopeCapture
