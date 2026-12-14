import Navier.JunctionSource.Generated
import Navier.JunctionContinuation.Square
import Navier.Semantics.BinaryEncoding

/-! The extracted checker decides strict inwardness for all four incident sectors
from the same four enclosed normal rates. -/

namespace Navier.JunctionSource

open Aeneas Aeneas.Std
open NavierJunctionSource
open Navier.JunctionContinuation (Sector Square)
open Navier.FirstGateTransferSource.AffineFlow (directed)
open Navier.Semantics.BinaryEncoding (decode)

/-- The native adapter stores the sign separately from the IEEE magnitude in
an ordered signed word. Both encodings of zero map to the integer zero. -/
def WordDenotes (word : I64) (value : ℝ) : Prop :=
  ∃ magnitude : Nat, decode .binary64 word.val.natAbs = some magnitude ∧
    value = if word.val < 0 then -(magnitude : ℝ) / 2 ^ (1074 : Nat)
      else (magnitude : ℝ) / 2 ^ (1074 : Nat)

/-- The two finite decoded endpoints enclose a normal of the held field. -/
def Encloses (window : RateWindow) (rate : ℝ) : Prop :=
  ∃ lo hi : ℝ, WordDenotes window.lower lo ∧ WordDenotes window.upper hi ∧
    lo ≤ rate ∧ rate ≤ hi

/-- The four rates name the shared faces of the very same incident square. -/
def SquareEnclosed (rates : EdgeRates) (square : Square) : Prop :=
  Encloses rates.first_low (square.yNormal false) ∧
  Encloses rates.first_high (square.yNormal true) ∧
  Encloses rates.second_low (square.zNormal false) ∧
  Encloses rates.second_high (square.zNormal true)

def enters (sectors : EdgeSectors) : Sector → Bool
  | (false, false) => sectors.low_low
  | (true, false) => sectors.high_low
  | (false, true) => sectors.low_high
  | (true, true) => sectors.high_high

private theorem magnitude_positive {word : I64} {magnitude : Nat}
    (decoded : decode .binary64 word.val.natAbs = some magnitude)
    (nonzero : word.val ≠ 0) : 0 < magnitude :=
  Navier.Semantics.BinaryEncoding.decode_strict_mono
    (by decide : decode .binary64 0 = some 0) decoded (by omega)

private theorem positive_word {word : I64} {value : ℝ}
    (denotes : WordDenotes word value) (strict : 0#i64 < word) : 0 < value := by
  obtain ⟨magnitude, decoded, rfl⟩ := denotes
  have word_pos : 0 < word.val := by scalar_tac
  have magnitude_pos : 0 < (magnitude : ℝ) :=
    Nat.cast_pos.mpr (magnitude_positive decoded word_pos.ne')
  rw [if_neg (not_lt_of_ge word_pos.le)]
  exact div_pos magnitude_pos (pow_pos zero_lt_two _)

private theorem negative_word {word : I64} {value : ℝ}
    (denotes : WordDenotes word value) (strict : word < 0#i64) : value < 0 := by
  obtain ⟨magnitude, decoded, rfl⟩ := denotes
  have word_neg : word.val < 0 := by scalar_tac
  have magnitude_pos : 0 < (magnitude : ℝ) :=
    Nat.cast_pos.mpr (magnitude_positive decoded word_neg.ne)
  rw [if_pos word_neg]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr magnitude_pos) (pow_pos zero_lt_two _)

private abbrev Resolved (rate : RateWindow) : Prop :=
  rate.lower ≤ rate.upper ∧ (0#i64 < rate.lower ∨ rate.upper < 0#i64)

private theorem separated_eq (rate : RateWindow) :
    separated rate = .ok (decide (Resolved rate)) := by
  by_cases ordered : rate.lower ≤ rate.upper <;>
    by_cases positive : 0#i64 < rate.lower <;>
    by_cases negative : rate.upper < 0#i64 <;>
    simp [separated, Resolved, ordered, positive, negative]

private theorem resolved_sign {window : RateWindow} {rate : ℝ}
    (enclosed : Encloses window rate) (resolved : Resolved window) :
    rate ≠ 0 ∧ ((0#i64 < window.lower) ↔ 0 < rate) := by
  obtain ⟨lo, hi, dlo, dhi, lower, upper⟩ := enclosed
  rcases resolved.2 with positive | negative
  · have strict := (positive_word dlo positive).trans_le lower
    simp [positive, strict, strict.ne']
  · have strict := upper.trans_lt (negative_word dhi negative)
    have low_negative := resolved.1.trans_lt negative
    simp [low_negative.not_gt, strict.ne, strict.not_gt]

private def resolvedSectors (rates : EdgeRates) : EdgeSectors :=
  let yLow := decide (0#i64 < rates.first_low.lower)
  let yHigh := decide (0#i64 < rates.first_high.lower)
  let zLow := decide (0#i64 < rates.second_low.lower)
  let zHigh := decide (0#i64 < rates.second_high.lower)
  { low_low := !yLow && !zLow
    high_low := yLow && !zHigh
    low_high := !yHigh && zLow
    high_high := yHigh && zHigh }

private theorem successful_call {rates : EdgeRates} {sectors : EdgeSectors}
    (accepted : check_edge rates = .ok (some sectors)) :
    Resolved rates.first_low ∧ Resolved rates.first_high ∧
      Resolved rates.second_low ∧ Resolved rates.second_high ∧
      sectors = resolvedSectors rates := by
  have unfolded := accepted
  simp only [check_edge, separated_eq, bind_tc_ok] at unfolded
  have yLow : Resolved rates.first_low := by
    by_contra unproved
    simp [unproved] at unfolded
  have yHigh : Resolved rates.first_high := by
    by_contra unproved
    simp [yLow, unproved] at unfolded
  have zLow : Resolved rates.second_low := by
    by_contra unproved
    simp [yLow, yHigh, unproved] at unfolded
  have zHigh : Resolved rates.second_high := by
    by_contra unproved
    simp [yLow, yHigh, zLow, unproved] at unfolded
  have separated_true {window : RateWindow} (resolved : Resolved window) :
      separated window = .ok true :=
    (separated_eq window).trans (congrArg Result.ok (decide_eq_true resolved))
  have value : check_edge rates = .ok (some (resolvedSectors rates)) := by
    simp [check_edge, separated_true yLow, separated_true yHigh, separated_true zLow,
      separated_true zHigh, positive, resolvedSectors, bind_tc_ok]
  exact ⟨yLow, yHigh, zLow, zHigh, Option.some.inj (Result.ok.inj (accepted.symm.trans value))⟩

private theorem nonpositive_iff_negative {rate : ℝ} (nonzero : rate ≠ 0) :
    rate ≤ 0 ↔ rate < 0 :=
  ⟨fun weak => lt_of_le_of_ne weak nonzero, fun strict => strict.le⟩

/-- Every retained bit, and every discarded bit, agrees with the strict
inward test for the exact normal rates on the common square. -/
theorem check_edge_sound_complete {rates : EdgeRates} {square : Square} {sectors : EdgeSectors}
    (enclosed : SquareEnclosed rates square)
    (accepted : check_edge rates = .ok (some sectors)) :
    square.Nonzero ∧ ∀ sector, enters sectors sector = true ↔ square.StrictInward sector := by
  obtain ⟨yLow, yHigh, zLow, zHigh, rfl⟩ := successful_call accepted
  obtain ⟨yl, ylp⟩ := resolved_sign enclosed.1 yLow
  obtain ⟨yh, yhp⟩ := resolved_sign enclosed.2.1 yHigh
  obtain ⟨zl, zlp⟩ := resolved_sign enclosed.2.2.1 zLow
  obtain ⟨zh, zhp⟩ := resolved_sign enclosed.2.2.2 zHigh
  constructor
  · exact ⟨fun side => by cases side <;> assumption, fun side => by cases side <;> assumption⟩
  · rintro ⟨first, second⟩
    cases first <;> cases second <;>
      simp [enters, resolvedSectors, Square.StrictInward, directed, ylp, yhp, zlp, zhp,
        nonpositive_iff_negative yl, nonpositive_iff_negative yh,
        nonpositive_iff_negative zl, nonpositive_iff_negative zh]

end Navier.JunctionSource
