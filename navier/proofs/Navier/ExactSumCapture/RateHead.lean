import Navier.ExactSumCapture.RateReduce
import Navier.ExactSumCapture.WideScale

/-! Transfer the grouping bound to the signed magnitude used by scaled_wide. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (signedBy amount magnitude)
open kulisch (SignedMagnitude)

namespace Stage

/-- Rebasing on the first nonzero limb can only enlarge the unit in
which the omitted part is measured. -/
theorem relative {t : I8} {e unit : ℝ} (s : Tracks t e)
    (pos : 0 < unit) (tiny : |e| * 2^181 < unit) (neg : Bool) :
    Report.Distant t neg (signedBy neg e / unit) := by
  have abs : |signedBy neg e| = |e| := by cases neg <;> simp [signedBy]
  refine ⟨?_, ?_, ?_⟩
  · rwa [abs_div, abs, abs_of_pos pos, div_mul_eq_mul_div, div_lt_iff₀ pos, one_mul]
  · cases neg <;> simp [signedBy, div_eq_zero_iff, s.zero, pos.ne']
  · rw [div_lt_iff₀ pos, zero_mul]
    cases neg <;> simp [Report.opposes, signedBy, s.zero, s.negative] <;> grind

private theorem rebase (m : SignedMagnitude) (z e : ℝ) (p : I32) (b : I64)
    (eq : signedBy m.negative (amount m.words m.base.val 0) = z)
    (shift : b.val = m.base.val + (p.val - 52)) :
    signedBy m.negative (amount m.words b.val (signedBy m.negative e / 2^b.val)) =
      z * spacing p + e := by
  rw [← eq, amount, add_mul, div_mul_cancel₀ _ (zpow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)),
    amount, add_zero, shift, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  cases neg : m.negative <;> simp [signedBy, spacing, mul_assoc, add_comm]

theorem Live.head {sum : ℝ} {w : Window} {xs : Storage} {shift : I32} {t : I8}
    (live : Live sum w xs shift t) (m : SignedMagnitude) (rep : Represents xs w m) :
    ∃ b : I64, m.base + core.convert.num.FromI64I32.from shift = ok b ∧
      Report.Head { m with base := b } t sum := by
  obtain ⟨p, g, offset⟩ := live.grouped
  obtain ⟨h, e, n, holds, tracks, tiny, _, eq⟩ := g.split
  obtain ⟨z, storedEq, _, real⟩ := holds.exact
  change stored xs w = _ at storedEq
  have spec := rep.exact
  rw [storedEq, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    mul_div_cancel_right₀ _ (by positivity)] at spec
  have digits : 0 < magnitude m.words := by
    have nz : stored xs w ≠ 0 := mt (stored_zero holds.good.1).mp (by
      have := live.active
      scalar_tac)
    apply Nat.pos_of_ne_zero
    intro zero
    have zv : (z : ℝ) = 0 := by
      rw [← spec, amount, zero]
      cases m.negative <;> simp [signedBy]
    exact nz (by rw [storedEq, show z = 0 by exact_mod_cast zv, zero_mul])
  have lo := Worker.low_bound xs w holds.good.1 live.active 68 (by
    rw [storedEq, show base^68 = (2 : ℤ)^4352 by decide]
    exact dvd_mul_left _ _)
  have low : 0 ≤ m.base.val := by rw [rep.origin live.active]; omega
  have upper := rep.bit.2
  have band := g.band
  have cast := core.convert.num.FromI64I32.from_val_eq shift
  obtain ⟨b, add, result⟩ := spec_imp_exists (I64.add_spec (x := m.base)
    (y := core.convert.num.FromI64I32.from shift) (by scalar_tac) (by scalar_tac))
  have atBit : b.val = m.base.val + (p.val - 52) := by omega
  have grid : spacing p ≤ 2^b.val := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have needed : |e| * 2^181 < 2^b.val := by
    apply lt_of_le_of_lt _ (tiny.trans_le grid)
    exact mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg _)
  refine ⟨b, add, rep.width, digits,
    show -(2^22) ≤ b.val ∧ b.val ≤ 2^22 by omega, _,
    relative tracks ((spacing_pos _).trans_le grid) needed m.negative, ?_⟩
  rw [eq, real]
  exact rebase m _ e p b spec atBit

theorem Live.valid {sum : ℝ} {w : Window} {xs : Storage} {shift : I32} {t : I8}
    (live : Live sum w xs shift t) : Valid xs w := by
  obtain ⟨_, g, _⟩ := live.grouped
  obtain ⟨_, _, _, h, _⟩ := g.split
  exact h.good

end Stage

/-- info: 'Navier.ExactSumCapture.Stage.relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Stage.relative

/-- info: 'Navier.ExactSumCapture.Stage.Live.head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Stage.Live.head

end
end Navier.ExactSumCapture
