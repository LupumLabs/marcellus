import Navier.ProbeCapture.Funs
import Navier.ExactRoundCapture.Binary
import Navier.StepEnvelopeCapture.Spatial.Saturation

/-! Finite physical brackets produce a binary64 fraction in the closed unit interval.
The shorter distance uses a common power-of-two scale so it survives underflow. -/

namespace Navier.ProbeCapture

open Aeneas Aeneas.Std Result WP NavierProbeCapture interpolate
open Navier.SourceProofs.Word (exponent magnitude)
open Navier.ExactRoundCapture (value_eq signedBy spacing)
open Navier.ExactSumCapture (negative)
open Navier.ExactRoundCapture (Correct nearestEven Op overflow overflow_eq integer)
open Navier.ExactSumCapture (realValue)
open Navier.StepEnvelopeCapture.Spatial.Saturation (maximum largest largest_value)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section
open scoped Classical

def Finite (x : U64) := exponent x < 2047

theorem Finite.bound {x : U64} (h : Finite x) : |realValue x| < overflow := by
  apply (maximum x h).trans_lt
  rw [largest_value, overflow_eq]
  exact sub_lt_sub_left (by norm_num) _

/-- Both interval endpoints are representable, so nearest rounding cannot leave it. -/
theorem interval {lo hi : U64} (lower : Finite lo) (upper : Finite hi) {x : ℝ}
    (left : realValue lo ≤ x) (right : x ≤ realValue hi) {w : U64} {s : Bool}
    (round : Correct x s w) :
    Finite w ∧ realValue lo ≤ realValue w ∧ realValue w ≤ realValue hi := by
  have small : |x| < overflow := abs_lt.mpr
    ⟨(abs_lt.mp lower.bound).1.trans_le left, right.trans_lt (abs_lt.mp upper.bound).2⟩
  have finite := round.finite.mpr small
  have low := (le_abs_self _).trans (round.nearest finite lo lower).minimal
  have high := (neg_le_abs _).trans (round.nearest finite hi upper).minimal
  rw [abs_of_nonneg (sub_nonneg.mpr left)] at low
  rw [abs_of_nonpos (sub_nonpos.mpr right)] at high
  exact ⟨finite, by linarith, by linarith⟩

def UnitWeight (t : U64) : Prop := Finite t ∧ 0 ≤ realValue t ∧ realValue t ≤ 1

def cp : core.marker.Copy U64 := ⟨{ clone := ok }⟩

def byte : core.convert.From U64 U8 := ⟨fun i => ok (nearestEven i.val false)⟩

def compare : core.cmp.PartialOrd U64 U64 where
  partialEqInst := { eq := fun a b => ok (decide (realValue a = realValue b)) }
  partial_cmp := fun a b => ok (some (if realValue a < realValue b then .lt
    else if realValue b < realValue a then .gt else .eq))
  le := fun a b => ok (decide (realValue a ≤ realValue b))
  ge := fun a b => ok (decide (realValue b ≤ realValue a))

def sub : core.ops.arith.Sub U64 U64 U64 := ⟨fun x y => ok (Op.sub.word x y)⟩
def div : core.ops.arith.Div U64 U64 U64 := ⟨fun x y => ok (Op.div.word x y)⟩

theorem fraction_spec {a b : U64} (ha : Finite a) (hb : Finite b) :
    fraction cp byte compare div a b ⦃ t => UnitWeight t ⦄ := by
  obtain ⟨f₀, e₀⟩ := integer (0#u8).val (by decide)
  obtain ⟨f₁, e₁⟩ := integer (1#u8).val (by decide)
  rw [show (0#u8).val = 0 by rfl, Nat.cast_zero] at e₀ f₀
  rw [show (1#u8).val = 1 by rfl, Nat.cast_one] at e₁ f₁
  simp only [fraction, byte, compare, div, bind_tc_ok, decide_eq_true_eq,
    show (0#u8).val = 0 by rfl, show (1#u8).val = 1 by rfl, Nat.cast_zero, Nat.cast_one, e₀]
  split
  · rw [spec_ok]
    exact ⟨f₀, e₀.ge, e₀.trans_le zero_le_one⟩
  next pos =>
    split
    · rw [spec_ok]
      exact ⟨f₁, e₁.symm ▸ zero_le_one, e₁.le⟩
    next small =>
      have positive := lt_of_not_ge pos
      have between := lt_of_not_ge small
      have nonzero := positive.trans between
      have low := div_nonneg positive.le nonzero.le
      have high := (div_le_one nonzero).mpr between.le
      have result := interval f₀ f₁ (e₀.trans_le low) (high.trans_eq e₁.symm)
        (Op.div.correct a b ha hb (.inr nonzero.ne'))
      rw [spec_ok]
      rwa [e₀, e₁] at result

def scale : U64 := 7489486180317134848#u64

theorem scale_value : realValue scale = 2^640 := by
  rw [value_eq, show magnitude scale = 2^1714 by decide,
    show negative scale = false by decide]
  norm_num [signedBy, spacing]

def unit : U64 := 1724878657282899968#u64

theorem unit_value : realValue unit = 1 / 2^640 := by
  rw [value_eq, show magnitude unit = 2^434 by decide,
    show negative unit = false by decide]
  norm_num [signedBy, spacing]

def normal : U64 := 4503599627370496#u64

theorem normal_value : realValue normal = 1 / 2^1022 := by
  rw [value_eq, show magnitude normal = 2^52 by decide,
    show negative normal = false by decide]
  norm_num [signedBy, spacing]

/-- Encoding of the least subnormal multiplied by the common scale. -/
def lifted : U64 := 2652620180521222144#u64

theorem lifted_value : realValue lifted = 1 / 2^434 := by
  rw [value_eq, show magnitude lifted = 2^640 by decide,
    show negative lifted = false by decide]
  norm_num [signedBy, spacing]

def decoded (t : U64) := realValue t * realValue unit

def ScaledWeight (t : U64) := Finite t ∧ 0 ≤ decoded t ∧ decoded t ≤ 1

def Valid : AxisWeight U64 → Prop
  | .FromLow t | .FromHigh t => ScaledWeight t

def mul : core.ops.arith.Mul U64 U64 U64 := ⟨fun x y => ok (Op.mul.word x y)⟩

private theorem finite_scale : Finite scale := by unfold Finite; decide
private theorem finite_normal : Finite normal := by unfold Finite; decide

private theorem bounded {t : U64} (ft : Finite t) (pos : 0 ≤ realValue t)
    (high : realValue t ≤ realValue scale) : ScaledWeight t := by
  rw [scale_value] at high
  unfold ScaledWeight decoded
  rw [unit_value, ← mul_div_assoc, mul_one]
  exact ⟨ft, div_nonneg pos (by positivity), (div_le_one (by positivity)).mpr high⟩

private theorem scale_spec {t : U64} (h : UnitWeight t) :
    ScaledWeight (Op.mul.word t scale) ∧
      (realValue normal ≤ realValue t → realValue normal ≤ realValue (Op.mul.word t scale)) := by
  have pos : 1 ≤ realValue scale := by rw [scale_value]; norm_num
  have low := le_mul_of_one_le_right h.2.1 pos
  have high := mul_le_of_le_one_left (zero_le_one.trans pos) h.2.2
  have result := Op.mul.correct t scale h.1 finite_scale (.inl (by decide))
  obtain ⟨fw, l, u⟩ := interval h.1 finite_scale low high result
  exact ⟨bounded fw (h.2.1.trans l) u, fun ht => ht.trans l⟩

/-- The clamp and division both respect the smallest normal word. -/
private theorem fraction_lower {a b t : U64} (fa : Finite a) (fb : Finite b)
    (out : fraction cp byte compare div a b = ok t) (pos : 0 < realValue a)
    (low : realValue normal * realValue b ≤ realValue a) : realValue normal ≤ realValue t := by
  obtain ⟨_, e₀⟩ := integer (0#u8).val (by decide)
  obtain ⟨f₁, e₁⟩ := integer (1#u8).val (by decide)
  rw [show (0#u8).val = 0 by rfl, Nat.cast_zero] at e₀
  rw [show (1#u8).val = 1 by rfl, Nat.cast_one] at e₁ f₁
  simp only [fraction, byte, compare, div, bind_tc_ok, decide_eq_true_eq,
    show (0#u8).val = 0 by rfl, show (1#u8).val = 1 by rfl, Nat.cast_zero, Nat.cast_one,
    e₀, if_neg pos.not_ge] at out
  split at out
  · cases out
    rw [e₁, normal_value]
    norm_num
  next small =>
    cases out
    have order := lt_of_not_ge small
    have bp := pos.trans order
    exact (interval finite_normal f₁ ((le_div_iff₀ bp).mpr low)
      (((div_le_one bp).mpr order.le).trans_eq e₁.symm)
      (Op.div.correct a b fa fb (.inr bp.ne'))).2.1

/-- Even the least positive gap survives division by a full layout extent. -/
def Preserved (a b t : U64) :=
  1 / 2^1074 ≤ realValue a → realValue b ≤ 2^576 → realValue normal ≤ realValue t

theorem scaled_fraction_spec {a b : U64} (ha : Finite a) (hb : Finite b) :
    scaled_fraction cp byte compare mul div a b scale normal
      ⦃ t => ScaledWeight t ∧ Preserved a b t ⦄ := by
  obtain ⟨t, out, ht⟩ := spec_imp_exists (fraction_spec ha hb)
  obtain ⟨_, e₀⟩ := integer (0#u8).val (by decide)
  rw [show (0#u8).val = 0 by rfl, Nat.cast_zero] at e₀
  have ge (x y : U64) : compare.ge x y = ok (decide (realValue x ≥ realValue y)) := rfl
  have le (x y : U64) : compare.le x y = ok (decide (realValue x ≤ realValue y)) := rfl
  have times (x y : U64) : mul.mul x y = ok (Op.mul.word x y) := rfl
  have z : byte.«from» 0#u8 = ok (nearestEven 0 false) := by
    simp only [byte, show (0#u8).val = 0 by rfl, Nat.cast_zero]
  simp only [scaled_fraction, out, bind_tc_ok, ge, le, times, z, e₀, decide_eq_true_eq]
  split
  next great =>
    rw [spec_ok]
    exact ⟨(scale_spec ht).1, fun _ _ => (scale_spec ht).2 great⟩
  next tiny =>
    split
    next zero =>
      rw [spec_ok]
      exact ⟨(scale_spec ht).1, fun pos _ => False.elim (by have := pos.trans zero; norm_num at this)⟩
    next nonzero =>
      have pos := lt_of_not_ge nonzero
      have small : realValue a < 4 := by
        have less := lt_of_not_ge (mt (fraction_lower ha hb out pos) tiny)
        have bound : realValue b ≤ 2^1024 := by
          apply (abs_lt.mp hb.bound).2.le.trans
          rw [overflow_eq]
          exact sub_le_self _ (by positivity)
        rw [normal_value] at less
        exact less.trans_le ((mul_le_mul_of_nonneg_left bound (by positivity)).trans_eq
          (by norm_num))
      have exactMul := Op.mul.correct a scale ha finite_scale (.inl (by decide))
      have fm : Finite (Op.mul.word a scale) := by
        apply exactMul.finite.mpr
        rw [Op.exact, Op.eval, scale_value, overflow_eq, abs_of_pos (by positivity)]
        exact (mul_lt_mul_of_pos_right small (by positivity)).trans (by norm_num)
      obtain ⟨w, run, hw⟩ := spec_imp_exists (fraction_spec fm hb)
      rw [run, spec_ok]
      refine ⟨bounded hw.1 hw.2.1 (hw.2.2.trans (by rw [scale_value]; norm_num)), ?_⟩
      intro gap span
      have ll : realValue lifted ≤ realValue a * realValue scale := by
        rw [lifted_value, scale_value]
        exact (by norm_num : (1:ℝ) / 2^434 = 1 / 2^1074 * 2^640).trans_le
          (mul_le_mul_of_nonneg_right gap (by positivity))
      have lower := (le_abs_self _).trans (exactMul.nearest fm lifted (by decide)).minimal
      rw [Op.exact, Op.eval, abs_of_nonneg (sub_nonneg.mpr ll)] at lower
      have liftedLow : realValue lifted ≤ realValue (Op.mul.word a scale) := by linarith
      rw [lifted_value] at liftedLow
      refine fraction_lower fm hb run (lt_of_lt_of_le (by positivity) liftedLow) ?_
      rw [normal_value]
      exact (mul_le_mul_of_nonneg_left span (by positivity)).trans
        ((by norm_num : (1:ℝ) / 2^1022 * 2^576 ≤ 1 / 2^434).trans liftedLow)

theorem distance {x y : U64} (fx : Finite x) (fy : Finite y)
    (low : 0 ≤ realValue y) (order : realValue y ≤ realValue x) :
    Finite (Op.sub.word x y) := by
  apply (Op.sub.correct x y fx fy (.inl (by decide))).finite.mpr
  rw [Op.exact, Op.eval, abs_of_nonneg (sub_nonneg.mpr order)]
  exact (sub_le_self _ low).trans_lt (abs_lt.mp fx.bound).2

theorem bracket_spec {low x high : U64} (fl : Finite low) (fx : Finite x) (fh : Finite high)
    (positive : 0 ≤ realValue low) (left : realValue low ≤ realValue x)
    (right : realValue x ≤ realValue high) :
    bracket cp byte compare sub mul div x low high scale normal ⦃ w => Valid w ⦄ := by
  have l := distance fx fl positive left
  have r := distance fh fx (positive.trans left) right
  have span := distance fh fl positive (left.trans right)
  obtain ⟨a, fromLow, validA⟩ := spec_imp_exists (scaled_fraction_spec l span)
  obtain ⟨b, fromHigh, validB⟩ := spec_imp_exists (scaled_fraction_spec r span)
  have le (u v : U64) : compare.le u v = ok (decide (realValue u ≤ realValue v)) := rfl
  have diff (u v : U64) : sub.sub u v = ok (Op.sub.word u v) := rfl
  simp only [bracket, diff, le, bind_tc_ok, fromLow, fromHigh]
  split <;> rw [spec_ok]
  · exact validA.1
  · exact validB.1

end
/-- info: 'Navier.ProbeCapture.fraction_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fraction_spec

/-- info: 'Navier.ProbeCapture.bracket_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bracket_spec

/-- info: 'Navier.ProbeCapture.scaled_fraction_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scaled_fraction_spec

end Navier.ProbeCapture
