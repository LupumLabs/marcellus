import Navier.RK3Capture.Ellipse
import Navier.StepReciprocalCapture.Floor
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr

/-! From the stability rate to acceptance of a finite binary64 time step.
The spectral box is for frozen modes, not for a changing nonlinear flow. -/

namespace Navier.StepLimit

open Aeneas Aeneas.Std Result WP NavierStepReciprocalCapture NavierRK3Capture
open Navier.StepReciprocalCapture Navier.RK3Capture

set_option autoImplicit false
set_option exponentiation.threshold 4096
noncomputable section

def realAxis : ℝ := seconds rk3.REAL_REACH_BITS
def imaginarySq : ℝ := (rk3.IMAGINARY_REACH_SQUARED.val : ℝ)
def changeWeight : ℝ := (rk3.CHANGE_WEIGHT.val : ℝ)

theorem weight : changeWeight = 10 := by
  unfold changeWeight rk3.CHANGE_WEIGHT
  change ((10 : ℕ) : ℝ) = 10
  norm_num

/-- Both semi-axes are specified by the captured constants. The binary64
real reach lies strictly below the rational endpoint and its successor above. -/
theorem axes :
    0 < realAxis ∧ realAxis < reach ∧
    ∃ next : U64, next.val = rk3.REAL_REACH_BITS.val + 1 ∧
      reach < seconds next ∧ imaginarySq = 3 := by
  have decoded : realAxis = (5658097391846922 : ℝ) / 2 ^ 51 := by
    unfold realAxis seconds rk3.REAL_REACH_BITS
    have h : Navier.SourceProofs.Word.magnitude 4612840516191864330#u64 =
        5658097391846922 * 2 ^ 1023 := by decide
    rw [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
      show (2:ℝ) ^ (1023 : ℕ) = 2 ^ (1023 : ℤ) by rw [← zpow_natCast]; rfl, mul_assoc,
      ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    norm_num [div_eq_mul_inv]
  rw [decoded]
  refine ⟨by norm_num, by norm_num [reach], 4612840516191864331#u64, ?_, ?_, ?_⟩
  · unfold rk3.REAL_REACH_BITS
    rfl
  · have h : Navier.SourceProofs.Word.magnitude 4612840516191864331#u64 =
        5658097391846923 * 2 ^ 1023 := by decide
    unfold seconds reach
    rw [h]
    norm_num
  · unfold imaginarySq rk3.IMAGINARY_REACH_SQUARED
    change ((3 : ℕ) : ℝ) = 3
    norm_num

/-- `V`, `A`, `G`, `F` in `Flow::step_limit`, before rate rounding. -/
structure Rates where
  damping : ℝ
  advection : ℝ
  change : ℝ
  flux : ℝ
  damping_nonneg : 0 ≤ damping
  advection_nonneg : 0 ≤ advection
  change_nonneg : 0 ≤ change
  flux_nonneg : 0 ≤ flux

namespace Rates

variable (r : Rates)

def wave : ℝ := r.advection + Real.sqrt (changeWeight * (r.change + r.flux ^ 2))

def inverseLimit : ℝ := Real.sqrt ((r.damping / reach) ^ 2 + r.wave ^ 2 / 3)

theorem waves : r.advection ≤ r.wave := le_add_of_nonneg_right (Real.sqrt_nonneg _)

theorem nonneg : 0 ≤ r.inverseLimit := Real.sqrt_nonneg _

theorem square :
    r.inverseLimit ^ 2 = (r.damping / reach) ^ 2 + r.wave ^ 2 / 3 := by
  exact Real.sq_sqrt (by positivity)

/-- Upper bounds for the two normalized components and their hypotenuse
suffice. The real semi-axis is rounded inward. -/
theorem enclose (real imaginary total : ℝ) (h : 0 ≤ total)
    (hx : r.damping ≤ real * realAxis) (hy : r.wave ^ 2 ≤ imaginarySq * imaginary ^ 2)
    (hz : real ^ 2 + imaginary ^ 2 ≤ total ^ 2) :
    r.inverseLimit ≤ total := by
  obtain ⟨pos, inward, _, _, _, im⟩ := axes
  have x0 : 0 ≤ r.damping / reach := div_nonneg r.damping_nonneg (pos.trans inward).le
  have x1 : r.damping / reach ≤ real := by
    apply le_trans (div_le_div_of_nonneg_left r.damping_nonneg pos inward.le)
    exact (div_le_iff₀ pos).mpr hx
  have y1 : r.wave ^ 2 / 3 ≤ imaginary ^ 2 := by
    rw [im, mul_comm (3:ℝ)] at hy
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 3)).mpr hy
  have upper : r.inverseLimit ^ 2 ≤ total ^ 2 := by
    rw [r.square]
    exact le_trans (add_le_add (pow_le_pow_left₀ x0 x1 _) y1) hz
  exact le_of_sq_le_sq upper h

theorem inside (dt x y : ℝ) (time : 0 ≤ dt) (fits : dt * r.inverseLimit ≤ 1)
    (damping : 0 ≤ x) (real : x ≤ r.damping) (imag : |y| ≤ r.wave) :
    Inside (dt * x) (dt * y) := by
  have axis : 0 < reach := by unfold reach; norm_num
  have bound : (x / reach) ^ 2 + y ^ 2 / 3 ≤ r.inverseLimit ^ 2 := by
    rw [r.square]
    have iy : y ^ 2 ≤ r.wave ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) imag 2
    gcongr
  have h := pow_le_pow_left₀ (mul_nonneg time r.nonneg) fits 2
  refine ⟨mul_nonneg time damping, ?_⟩
  calc
    _ = dt ^ 2 * ((x / reach) ^ 2 + y ^ 2 / 3) := by ring
    _ ≤ dt ^ 2 * r.inverseLimit ^ 2 := mul_le_mul_of_nonneg_left bound (sq_nonneg _)
    _ ≤ 1 := by simpa only [mul_pow, one_pow] using h

/-- The corner of the box sets the exact ellipse limit. -/
theorem box_iff (dt : ℝ) (time : 0 ≤ dt) :
    (∀ x y : ℝ, 0 ≤ x → x ≤ r.damping → |y| ≤ r.wave → Inside (dt * x) (dt * y)) ↔
    dt * r.inverseLimit ≤ 1 := by
  refine ⟨fun h => ?_, fun h x y => r.inside dt x y time h⟩
  have y0 := r.advection_nonneg.trans r.waves
  obtain ⟨_, arc⟩ := h r.damping r.wave r.damping_nonneg le_rfl (abs_of_nonneg y0).le
  apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 1)
  rw [mul_pow, r.square, one_pow]
  calc
    _ = (dt * r.damping / reach) ^ 2 + (dt * r.wave) ^ 2 / 3 := by ring
    _ ≤ 1 := arc

/-- A vanishing rate imposes no restriction only when all four channels vanish. -/
theorem still_iff :
    r.inverseLimit = 0 ↔ r.damping = 0 ∧ r.advection = 0 ∧ r.change = 0 ∧ r.flux = 0 := by
  constructor
  · intro h
    have eq := r.square
    rw [h, zero_pow (by decide : 2 ≠ 0)] at eq
    have wave0 : r.wave = 0 := by nlinarith [sq_nonneg (r.damping / reach)]
    have v : r.damping / reach = 0 := by nlinarith [sq_nonneg r.wave]
    have a := le_antisymm (r.waves.trans wave0.le) r.advection_nonneg
    rw [wave, weight, a, zero_add] at wave0
    have root := Real.sq_sqrt (show 0 ≤ 10 * (r.change + r.flux ^ 2) by
      have := r.change_nonneg
      positivity)
    rw [wave0] at root
    refine ⟨(div_eq_zero_iff.mp v).resolve_right (by norm_num [reach]), a, ?_, ?_⟩
    · nlinarith [r.change_nonneg, sq_nonneg r.flux]
    · nlinarith [r.change_nonneg]
  · rintro ⟨v, a, g, f⟩
    simp [inverseLimit, wave, v, a, g, f]

/-- Given the directed rate, every admitted finite step contracts every
mode of the box, even if the reciprocal overflows. -/
theorem accepted_modes (s : U64) (e : I32)
    (lo : 1023 * bit ≤ s.val) (hi : s.val < 1024 * bit)
    (upper : r.inverseLimit ≤ seconds s * 2 ^ e.val) :
    reciprocal.bits s e ⦃ limit => ∀ dt : U64, dt.val < infinity → dt.val ≤ limit.val →
      ∀ x y : ℝ, 0 ≤ x → x ≤ r.damping → |y| ≤ r.wave → ∀ z : Mode,
        normSq (response (seconds dt * x) (seconds dt * y) z) ≤ normSq z ⦄ := by
  obtain ⟨b, run, _, allowed⟩ := spec_imp_exists (accepts_only_safe s e lo hi _ upper)
  rw [run, spec_ok]
  intro dt finite fits x y hx small imag z
  exact contracts _ _ z (r.inside _ x y (duration_nonneg dt) (allowed dt finite fits) hx small imag)

end Rates
end
/-- info: 'Navier.StepLimit.axes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms axes

/-- info: 'Navier.StepLimit.Rates.box_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rates.box_iff

/-- info: 'Navier.StepLimit.Rates.still_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rates.still_iff

/-- info: 'Navier.StepLimit.Rates.enclose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rates.enclose

/-- info: 'Navier.StepLimit.Rates.accepted_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rates.accepted_modes

end Navier.StepLimit
