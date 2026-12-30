import Navier.ExactSumCapture.GroupUpdates
import Navier.ExactSumCapture.Population
import Navier.ExactSumCapture.Total

/-! Held-wall flux. The only count division occurs after the wall sum
has been scaled by the diffusivity and twice the grid's inverse spacing. -/

namespace Navier.RatioCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture
open Navier.ExactSumCapture
open Navier.ExactSumCapture.Worker (Acc Good OnGrid Increment Execution)
open Navier.ExactRoundCapture (Correct magnitude signedBy)
open Navier.UnitSignCapture (value value_succ value_eq_zero_iff)
open Navier.SourceProofs.Word (exponent)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

/-- Layout of the temporary slice in ExactSum::divided_total. -/
structure Digits (acc : Acc) (words : Words) : Prop where
  live : acc.1.lo.val ≤ acc.1.hi.val
  width : words.val.length = acc.1.hi.val + 1
  zeros : ∀ i < acc.1.lo.val, words.val[i]! = 0#u64
  copy : ∀ i, acc.1.lo.val ≤ i → i ≤ acc.1.hi.val →
    kulisch.magnitude_digit acc.2.val[i]! (Worker.neg acc.1) (Worker.first acc.1 i) =
      ok words.val[i]!

theorem Digits.absolute {acc : Acc} {words : Words} (good : Good acc) (h : Digits acc words) :
    (magnitude words : ℤ) = |stored acc.2 acc.1| := by
  let s := Navier.ExactSumCapture.direction (Worker.neg acc.1)
  have visit (j : ℕ) (lo : acc.1.lo.val ≤ j) (hi : j ≤ acc.1.hi.val+1) :
      s * (value words.val j : ℤ) = Worker.prefixValue acc.2 acc.1 j := by
    induction j, lo using Nat.le_induction with
    | base =>
      rw [(value_eq_zero_iff _ _).mpr h.zeros, Worker.start _ _ good.1, Nat.cast_zero, mul_zero]
    | succ i left ih =>
      have spec := Worker.digit_spec acc.2 acc.1 i good.1 h.live
      rw [h.copy i left (by omega), spec_ok] at spec
      rw [value_succ, Nat.cast_add, Nat.cast_mul, mul_add, ih (by omega),
        Worker.advance _ _ _ left, ← mul_assoc, Nat.cast_pow]
      exact congrArg (fun t => Worker.prefixValue acc.2 acc.1 i + t * base^i) spec
  have eq := visit _ (Nat.le_succ_of_le h.live) le_rfl
  rw [Worker.finish _ _ h.live] at eq
  have unit : |s| = 1 := by unfold s; cases Worker.neg acc.1 <;> decide
  rw [magnitude, h.width, ← eq, abs_mul, unit, one_mul, abs_of_nonneg (by positivity)]

theorem divide_wall {x : ℝ} {acc : Acc} {words : Words} (faces : U64) (pos : 0 < faces.val)
    (good : Good acc) (sum : Worker.amount acc / 2^4352 = x)
    (grid : OnGrid 3222 x) (digits : Digits acc words) :
    Report.dividedTotal words (Worker.neg acc.1) [faces] ⦃ w =>
      Correct (x / faces.val) (decide (x < 0)) w ⦄ := by
  have raw := digits.absolute good
  have divides := grid.divides (r := acc) (k := 4) sum (by decide)
  change base^4 ∣ stored acc.2 acc.1 at divides
  have deep : magnitude words = 0 ∨ 2^256 ≤ magnitude words := by
    rcases Nat.eq_zero_or_pos (magnitude words) with zero | positive
    · exact Or.inl zero
    have dvd : base^4 ∣ (magnitude words : ℤ) := by rwa [raw, dvd_abs]
    have size := Int.le_of_dvd (by exact_mod_cast positive) dvd
    have eq : base^4 = (2:ℤ)^256 := by decide
    rw [eq] at size
    exact Or.inr (by exact_mod_cast size)
  have width : words.val.length ≤ 136 := by rw [digits.width]; exact good.1.high
  have one : Report.population [faces] = faces.val := by simp [Report.population]
  have bound : Report.population [faces] ≤ 2^192 := by
    have : faces.val < 2^64 := faces.hmax
    rw [one]
    omega
  have sign := sign_of_stored acc.2 acc.1
  change Worker.neg acc.1 = decide (Worker.amount acc / 2^4352 < 0) at sign
  rw [sum] at sign
  have mag : (magnitude words : ℝ) / 2^4352 = |x| := by
    rw [← sum, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^4352)]
    congr 1
    unfold Worker.amount
    exact_mod_cast raw
  have result := Report.divided_guard words (Worker.neg acc.1) [faces]
    width (by simpa using pos) deep bound
  rw [mag, one, sign] at result
  rw [sign]
  rcases lt_or_ge x 0 with neg | nonneg
  · simpa [signedBy, neg, abs_of_neg neg, neg_div] using result
  · simpa [signedBy, not_lt.mpr nonneg, abs_of_nonneg nonneg] using result

abbrev Sample := {w : U64 // exponent w < 2047}

def wallSum (xs : List Sample) : ℝ :=
  (xs.map fun x => realValue x.val).sum

private theorem wall_bound (xs : List Sample) :
    |wallSum xs| ≤ xs.length * (2:ℝ)^1024 := by
  induction xs with
  | nil => simp [wallSum]
  | cons x xs ih =>
    rw [show wallSum (x :: xs) = realValue x.val + wallSum xs from rfl,
      List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm _ ((2:ℝ)^1024)]
    exact (abs_add_le _ _).trans (add_le_add (Worker.real_bound x.val x.property) ih)

def scaledGaps (xs : List Sample) (a b : Sample) : Result Acc := do
  let gaps ← Execution.serial (xs.map fun x => Increment.word x.val x.property)
  Worker.scaleAdd a.val b.val gaps (empty, zeroWords)

/-- Supply the alternating held and negated cell words in traversal order.
The factors are twice the inverse spacing and the diffusivity. -/
theorem held_flux (xs : List Sample) (a b : Sample) (faces : U64)
    (pos : 0 < faces.val) (count : xs.length = 2 * faces.val)
    (fits : xs.length < 2^64) :
    scaledGaps xs a b ⦃ acc =>
      ∀ words, Digits acc words →
        let flux := realValue a.val * realValue b.val * wallSum xs / faces.val
        Report.dividedTotal words (Worker.neg acc.1) [faces] ⦃ w =>
          Correct flux (decide (flux < 0)) w ⦄ ⦄ := by
  let terms := xs.map fun x => Increment.word x.val x.property
  have size : |wallSum xs| ≤ 2^1088 := by
    have n : (2:ℝ) * faces.val ≤ 2^64 := by exact_mod_cast (count ▸ fits : 2 * faces.val < 2^64).le
    apply (wall_bound xs).trans
    rw [count, Nat.cast_mul, Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_right n (by positivity : (0:ℝ) ≤ 2^1024)).trans (by rw [← pow_add])
  have source : Worker.Represents (Execution.serial terms) (wallSum xs) := by
    have h := (Execution.serial_spec terms).represents (by simpa [terms] using fits)
    simpa [terms, Increment.word, wallSum, Function.comp_def] using h
  have grid : OnGrid 1074 (wallSum xs) := OnGrid.sum xs _ fun x => OnGrid.word x.val
  let scale := Increment.rescale a.val b.val a.property b.property source grid size
    (by decide) (by decide)
  have ready : Worker.Represents (scaledGaps xs a b)
      (realValue a.val * realValue b.val * wallSum xs) := by
    have result := (Execution.serial_spec [scale]).represents (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Execution.serial, List.foldl_cons, List.foldl_nil, bind_tc_ok] at result
    exact result
  obtain ⟨acc, run, valid, eq⟩ := spec_imp_exists ready
  rw [run, spec_ok]
  intro words digits
  have units := ((OnGrid.word a.val).mul (OnGrid.word b.val)).mul grid
  have report := divide_wall faces pos valid eq units digits
  have positive : 0 < (faces.val:ℝ) := by exact_mod_cast pos
  simpa only [div_lt_iff₀ positive, zero_mul] using report

end
/-- info: 'Navier.RatioCapture.Digits.absolute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Digits.absolute

/-- info: 'Navier.RatioCapture.divide_wall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms divide_wall

/-- info: 'Navier.RatioCapture.held_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms held_flux

end Navier.RatioCapture
