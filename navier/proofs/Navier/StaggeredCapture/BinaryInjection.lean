import Navier.StaggeredCapture.Rounded
import Navier.ExactSumCapture.Total

/-! One nearest-even result from either source path, including the exact sign on cancellation. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactSumCapture
open Navier.ExactRoundCapture (Op Correct nearestEven resultSign nearestEven_correct cost overflow)
open Navier.SourceProofs.Word (exponent)

namespace BinaryInjection

/-- Rust compares only with zero. Either sign of zero takes
the fast path. A nonfinite wall rate cannot disappear here. -/
def isZero (w : U64) := decide (exponent w < 2047 ∧ realValue w = 0)

def same (x y : U64) :=
  decide (exponent x < 2047 ∧ exponent y < 2047 ∧ realValue x = realValue y)

theorem same_zero (w : U64) : same w 0#u64 = isZero w := by
  have value : realValue 0#u64 = 0 := Rounded.zero_target
  simp only [same, isZero, value, and_iff_right (by decide : exponent 0#u64 < 2047)]

variable (cell source : U64) (rates : List U64)

def target := realValue cell + realValue source + (rates.map realValue).sum

def valid := exponent cell < 2047 ∧ exponent source < 2047 ∧ FiniteInputs rates

/-- As for the elementary operations, only nonfiniteness is
observed on invalid inputs. A finite sum can still round out. -/
def wide : U64 := by
  classical
  exact if valid cell source rates then nearestEven (target cell source rates) false
    else 9221120237041090560#u64

def word :=
  if rates.all isZero then Op.add.word cell source else wide cell source rates

def zeroSign := rates.all isZero && Op.add.zeroSign cell source

theorem all_zero (h : rates.all isZero = true) :
    FiniteInputs rates ∧ (rates.map realValue).sum = 0 := by
  have each : ∀ x ∈ rates, exponent x < 2047 ∧ realValue x = 0 := by
    simpa only [List.all_eq_true, isZero, decide_eq_true_eq] using h
  exact ⟨fun x hx => (each x hx).1, List.sum_eq_zero fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (each x hx).2⟩

theorem correct (h : valid cell source rates) :
    Correct (target cell source rates) (resultSign (target cell source rates)
      (zeroSign cell source rates)) (word cell source rates) := by
  rw [word, zeroSign]
  split
  · rename_i fast
    rw [target, (all_zero rates fast).2, add_zero, fast, Bool.true_and]
    exact Op.add.correct cell source h.1 h.2.1 (Or.inl (by decide))
  · rename_i slow
    rw [wide, if_pos h, Bool.eq_false_iff.mpr slow, Bool.false_and]
    exact nearestEven_correct _ _

theorem operands (finite : exponent (word cell source rates) < 2047) :
    valid cell source rates := by
  rw [word] at finite
  split at finite
  · rename_i fast
    obtain ⟨hc, hs⟩ := Op.operands finite
    exact ⟨hc, hs, (all_zero rates fast).1⟩
  · rw [wide] at finite
    split at finite
    · assumption
    · exact ((by decide : ¬exponent 9221120237041090560#u64 < 2047) finite).elim

theorem finite_iff :
    exponent (word cell source rates) < 2047 ↔
      valid cell source rates ∧ |target cell source rates| < overflow := by
  constructor
  · intro f
    have h := operands cell source rates f
    exact ⟨h, (correct cell source rates h).finite.mp f⟩
  · rintro ⟨h, room⟩
    exact (correct cell source rates h).finite.mpr room

/-- In the corner callback, `rates` starts with the selected
last-axis rate and ends in the unused positive-zero slot. The two
calls to add_terms accumulate all words before the one conversion. -/
theorem exact_sum (h : valid cell source rates) (count : rates.length ≤ 4) (buf : Storage) :
    report (serial (cell :: source :: rates)).run buf = ok (wide cell source rates) := by
  have finite : FiniteInputs (cell :: source :: rates) := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact h.1
    · exact h.2.1
    · exact h.2.2 x hx
  have size : (cell :: source :: rates).length < 2^192 := by
    simp only [List.length_cons]
    omega
  obtain ⟨w, a, run, good, eq⟩ :=
    serial_exact _ finite (finite_capacity _ finite size)
  have target_eq : Worker.amount (w, a) / 2^4352 = target cell source rates := by
    change (stored a w : ℝ) / 2^4352 = _
    rw [eq]
    simp only [target, List.map_cons, List.sum_cons, add_assoc]
  obtain ⟨v, spec, proof⟩ := same_total run run good target_eq
  have sign (x : ℝ) : resultSign x false = decide (x < 0) := by
    by_cases z : x = 0 <;> simp [resultSign, z]
  have nearest := nearestEven_correct (target cell source rates) false
  rw [sign] at nearest
  rw [(proof buf).1, wide, if_pos h, spec.unique nearest]

end BinaryInjection

/-- info: 'Navier.StaggeredCapture.BinaryInjection.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryInjection.correct

/-- info: 'Navier.StaggeredCapture.BinaryInjection.finite_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryInjection.finite_iff

/-- info: 'Navier.StaggeredCapture.BinaryInjection.exact_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryInjection.exact_sum

end
end Navier.StaggeredCapture
