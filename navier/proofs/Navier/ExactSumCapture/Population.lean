import Navier.ExactSumCapture.Divide
import Navier.ExactRoundCapture.Correct

/-! Plane and time counts may overflow a machine word when multiplied.
Keep each Euclidean quotient and one sticky bit until the final rounding. -/

namespace Navier.ExactSumCapture.Report

open Aeneas Aeneas.Std Result WP NavierExactSumCapture
open Navier.ExactRoundCapture (magnitude Tail amount Fits Correct signedBy binary64_correct)
open Navier.UnitSignCapture (radix)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

def population (ds : List U64) := (ds.map UScalar.val).prod

def divideAll (xs : Words) : List U64 → Result (Bool × Words)
  | [] => ok (false, xs)
  | d :: ds => do
    let (a, ys) ← kulisch.divide_count xs d
    let (b, zs) ← divideAll ys ds
    ok (a || b, zs)

theorem divide_all (xs : Words) (ds : List U64) (live : ∀ d ∈ ds, 0 < d.val) :
    divideAll xs ds ⦃ out => out.2.val.length = xs.val.length ∧
      ∃ r : ℕ, r < population ds ∧ population ds * magnitude out.2 + r = magnitude xs ∧
        (out.1 = true ↔ 0 < r) ⦄ := by
  induction ds generalizing xs with
  | nil =>
    rw [divideAll, spec_ok]
    exact ⟨rfl, 0, by simp [population], by simp [population], by simp⟩
  | cons d ds ih =>
    have pos := live d (by simp)
    obtain ⟨⟨a, ys⟩, step, len, r, hr, eq, mark⟩ := spec_imp_exists (divide_count_spec xs d pos)
    obtain ⟨⟨b, zs⟩, rest, len', s, hs, eq', mark'⟩ := spec_imp_exists
      (ih ys (fun x hx => live x (by simp [hx])))
    dsimp only at len len' eq eq' mark mark'
    simp! only [divideAll, step, rest, bind_tc_ok, spec_ok]
    rw [show population (d :: ds) = d.val * population ds by simp [population]]
    refine ⟨len'.trans len, d.val * s + r, ?_, ?_, ?_⟩
    · have bound := Nat.mul_le_mul_left d.val hs
      rw [Nat.mul_succ] at bound
      omega
    · rw [← eq, ← eq']
      ring
    · simp only [Bool.or_eq_true, mark, mark', Nat.add_pos_iff_pos_or_pos, Nat.mul_pos_iff_of_pos_left pos]
      tauto

def dividedTotal (xs : Words) (negative : Bool) (ds : List U64) : Result U64 := do
  let (sticky, ys) ← divideAll xs ds
  NavierExactRoundCapture.rounding.binary64 ys (-4352)#i64 negative sticky

/-- At least one whole quotient word survives even the largest count product. -/
theorem divided_guard (xs : Words) (negative : Bool) (ds : List U64)
    (width : xs.val.length ≤ 136) (live : ∀ d ∈ ds, 0 < d.val)
    (grid : magnitude xs = 0 ∨ 2^256 ≤ magnitude xs)
    (bound : population ds ≤ 2^192) :
    dividedTotal xs negative ds ⦃ w =>
      Correct (signedBy negative ((magnitude xs : ℝ) / 2^4352 / population ds)) negative w ⦄ := by
  obtain ⟨⟨sticky, ys⟩, run, len, r, hr, eq, mark⟩ := spec_imp_exists (divide_all xs ds live)
  dsimp only at len eq mark
  have pos : (0 : ℝ) < population ds := by exact_mod_cast (Nat.zero_le r).trans_lt hr
  have tail : Tail ys ((r : ℝ) / population ds) sticky := by
    refine ⟨⟨by positivity, (div_lt_one pos).mpr (by exact_mod_cast hr)⟩, ?_, ?_⟩
    · rw [mark, lt_div_iff₀ pos, zero_mul, Nat.cast_pos]
    intro nonzero
    rw [lt_div_iff₀ pos, zero_mul, Nat.cast_pos] at nonzero
    rcases grid with zero | big
    · omega
    by_contra! small
    have tiny := Nat.mul_le_mul_left (population ds) small
    rw [Nat.mul_succ] at tiny
    have cap := Nat.mul_le_mul_right radix bound
    unfold radix at *
    omega
  have fits : Fits ys ((-4352)#i64).val := by
    change -(2^31:ℤ) ≤ -4352 ∧ -4352 + 64 * (ys.val.length : ℤ) ≤ 2^31
    omega
  obtain ⟨w, convert, h⟩ := spec_imp_exists
    (binary64_correct ys (-4352)#i64 negative sticky _ tail fits)
  have den : (population ds : ℝ) * magnitude ys + r = magnitude xs := by exact_mod_cast eq
  have value : amount ys ((-4352)#i64).val ((r : ℝ) / population ds) =
      (magnitude xs : ℝ) / 2^4352 / population ds := by
    rw [amount, show ((-4352)#i64).val = -(4352:ℤ) by rfl,
      zpow_neg, show (2:ℝ)^(4352:ℤ) = 2^(4352:ℕ) from zpow_natCast 2 4352, ← den,
      ← div_eq_mul_inv, div_right_comm _ ((2:ℝ)^4352) (population ds),
      add_div _ (r:ℝ) (population ds), mul_div_cancel_left₀ _ pos.ne']
  rw [value] at h
  simp! only [dividedTotal, run, bind_tc_ok, convert, spec_ok]
  exact h

/-- Even a product of two face midpoints is a multiple of 2^-2150.
Three counts below 2^64 leave more than one whole guard digit. -/
theorem divided_total (xs : Words) (negative : Bool) (ds : List U64)
    (width : xs.val.length ≤ 136) (live : ∀ d ∈ ds, 0 < d.val)
    (grid : magnitude xs = 0 ∨ 2^2202 ≤ magnitude xs)
    (bound : population ds ≤ 2^192) :
    dividedTotal xs negative ds ⦃ w =>
      Correct (signedBy negative ((magnitude xs : ℝ) / 2^4352 / population ds)) negative w ⦄ := by
  exact divided_guard xs negative ds width live
    (grid.imp_right ((by decide : 2^256 ≤ (2:ℕ)^2202).trans ·)) bound

end
/-- info: 'Navier.ExactSumCapture.Report.divide_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms divide_all

/-- info: 'Navier.ExactSumCapture.Report.divided_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms divided_total

/-- info: 'Navier.ExactSumCapture.Report.divided_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms divided_guard

end Navier.ExactSumCapture.Report
