import Navier.RatioCapture.Transfer
import Navier.ExactSumCapture.GroupUpdates
import Navier.ExactSumCapture.Order

/-! The residual callbacks. A comparison inserts one scaled denominator.
At a midpoint the two halves are inserted separately. -/

namespace Navier.RatioCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture NavierRatioCapture
open Navier.ExactSumCapture
open Navier.ExactSumCapture.Worker (Good amount Acc Increment OnGrid scaleAdd)
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (nearestEven)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

structure Inputs (n d : Acc) (x y : ℝ) : Prop where
  num : Good n
  den : Good d
  top : amount n / 2^4352 = x
  bottom : amount d / 2^4352 = y
  nonzero : y ≠ 0
  size : |x| ≤ 2^4160
  weight : |y| ≤ 2^2100
  grid : ∃ m ≤ 2176, OnGrid m y

variable {n d : Acc} {x y : ℝ}

private theorem append (h : Inputs n d x y) {dst : Acc} {k : ℕ} (good : Good dst)
    (limit : k+1 < 2^64) (budget : |amount dst| ≤ k * (2:ℝ)^8512)
    {a b : U64} (fa : exponent a < 2047) (fb : exponent b < 2047) :
    scaleAdd a b d dst ⦃ r => Good r ∧ |amount r| ≤ ((k+1 : ℕ) : ℝ) * 2^8512 ∧
      amount r / 2^4352 = amount dst / 2^4352 + realValue a * realValue b * y ⦄ := by
  obtain ⟨m, lo, grid⟩ := h.grid
  have src : Worker.Represents (ok d) y := by
    rw [Worker.Represents, spec_ok]
    exact ⟨h.den, h.bottom⟩
  let inc := Increment.rescale a b fa fb src grid h.weight lo (by decide)
  have step := inc.next dst good limit budget
  simpa only [inc, Increment.rescale, Increment.scaled, bind_tc_ok] using step

private theorem initial (h : Inputs n d x y) : |amount n| ≤ ((1:ℕ) : ℝ) * 2^8512 := by
  rw [(div_eq_iff (by positivity : (2:ℝ)^4352 ≠ 0)).mp h.top, abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < 2^4352), Nat.cast_one, one_mul]
  exact (mul_le_mul_of_nonneg_right h.size (by positivity : (0:ℝ) ≤ 2^4352)).trans
    (by rw [← pow_add])

private theorem orient {r : Acc} (good : Good r) {z : ℝ} (eq : amount r / 2^4352 = z) :
    kulisch.sign r.1 ⦃ s =>
      let t := if x < 0 then -s.val else s.val
      (0 < t ↔ 0 < polarity x * z) ∧ (t = 0 ↔ polarity x * z = 0) ⦄ := by
  obtain ⟨s, call, sign⟩ := spec_imp_exists (sign_spec r.2 r.1 good.1)
  rw [call, spec_ok, ← eq]
  dsimp only
  unfold polarity amount
  rw [sign]
  split <;> simp [Int.sign_neg_iff, Int.sign_pos_iff, div_pos_iff_of_pos_right,
    div_lt_iff₀ (by positivity : (0:ℝ) < 2^4352), div_eq_zero_iff]

def accepts (neg : Bool) (a : U64) (d n : Acc) (w : U64) : Result Bool := do
  let r ← scaleAdd a w d n
  let s ← kulisch.sign r.1
  ok (if neg then decide (s ≤ 0#i8) else decide (0#i8 ≤ s))

def compareWord (neg : Bool) (a : U64) (d n : Acc) : core.ops.function.Fn Unit U64 Bool :=
  let f := accepts neg a d n
  ⟨⟨⟨fun _ => f⟩, fun _ w => do let b ← f w; ok (b, ())⟩, fun _ => f⟩

theorem comparison (h : Inputs n d x y) {a : U64} (fa : exponent a < 2047)
    (factor : realValue a = -(polarity x * polarity y)) (w : U64) (hw : w.val ≤ lastFinite.val) :
    ∃ b, (compareWord (decide (x < 0)) a d n).call () w = ok b ∧
      (b = true ↔ 0 ≤ residual x y (realValue w)) := by
  have fw : exponent w < 2047 := by
    rw [Navier.ExactRoundCapture.finite_iff]
    exact (Nat.mod_le _ _).trans_lt (hw.trans_lt (by decide))
  obtain ⟨r, update, good, _, eq⟩ := spec_imp_exists
    (append h h.num (by decide : 1+1 < 2^64) (initial h) fa fw)
  rw [h.top, factor] at eq
  have diff : amount r / 2^4352 = x - polarity x * polarity y * y * realValue w := by
    rw [eq]; ring
  obtain ⟨s, call, pos, zero⟩ := spec_imp_exists (orient (x := x) good diff)
  simp only [compareWord, accepts, update, call, bind_tc_ok]
  refine ⟨_, rfl, ?_⟩
  conv_rhs => rw [residual, le_iff_lt_or_eq, eq_comm (a := (0:ℝ)), ← pos, ← zero]
  by_cases neg : x < 0 <;> simp only [IScalar.le_equiv, decide_eq_true_eq, neg,
    show (0#i8).val = 0 by rfl, ↓reduceIte] <;> omega

def halves (a b c : U64) (d n : Acc) : Result I8 := do
  let r ← scaleAdd a b d n
  let r ← scaleAdd a c d r
  kulisch.sign r.1

/-- The upper encoding can be infinity. Rust supplies either the two
adjacent values with a half factor, or MAX and 2^970 with a unit factor. -/
theorem rounded (h : Inputs n d x y) {a : U64} (fa : exponent a < 2047)
    (factor : realValue a = -(polarity x * polarity y)) :
    search.floor (compareWord (decide (x < 0)) a d n) lastFinite () ⦃ lo =>
      ∃ le : lo.val ≤ lastFinite.val, ∀ b c e : U64,
        exponent b < 2047 → exponent c < 2047 → exponent e < 2047 →
        realValue e * (realValue b + realValue c) = realValue a * cutoff lo le →
        halves e b c d n ⦃ s => ∀ side : I8,
          side.val = (if x < 0 then -s.val else s.val) →
          search.nearest lo side = ok (nearestEven |x/y| false) ⦄ ⦄ := by
  obtain ⟨lo, run, le, complete⟩ :=
    spec_imp_exists (divide _ _ h.nonzero (comparison h fa factor))
  rw [run, spec_ok]
  refine ⟨le, ?_⟩
  intro b c e fb fc fe mean
  obtain ⟨r, first, gr, bound, er⟩ := spec_imp_exists
    (append h h.num (by decide : 1+1 < 2^64) (initial h) fe fb)
  obtain ⟨q, second, gq, _, eq⟩ := spec_imp_exists
    (append h gr (by decide : 1+1+1 < 2^64) bound fe fc)
  rw [h.top] at er
  rw [factor] at mean
  have diff : amount q / 2^4352 = x - polarity x * polarity y * y * cutoff lo le := by
    rw [eq, er]
    linear_combination y * mean
  obtain ⟨s, call, pos, zero⟩ := spec_imp_exists (orient (x := x) gq diff)
  simp only [halves, first, second, call, bind_tc_ok, spec_ok]
  intro side val
  exact complete side (by rw [val]; exact pos) (by rw [val]; exact zero)

end
/-- info: 'Navier.RatioCapture.comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms comparison

/-- info: 'Navier.RatioCapture.rounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rounded

end Navier.RatioCapture
