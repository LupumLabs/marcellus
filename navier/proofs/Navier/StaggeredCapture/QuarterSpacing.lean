import Navier.StaggeredCapture.Rounded

/-! Exact quarter spacing factors for layouts with normal inverse squares. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactSumCapture (realValue negative)
open Navier.SourceProofs.Word (exponent fraction magnitude fraction_bound)
open Navier.ExactRoundCapture (Op spacing spacing_pos value_eq signedBy)

namespace BinaryMomentum

def quarter := Rounded.input 4598175219545276416#u64

theorem quarter_target : quarter.target = 1 / 4 := by
  change realValue 4598175219545276416#u64 = _
  rw [ExactRoundCapture.value_eq,
    show ExactSumCapture.negative 4598175219545276416#u64 = false by decide,
    show Navier.SourceProofs.Word.magnitude 4598175219545276416#u64 = 2^1072 by decide]
  norm_num [ExactRoundCapture.signedBy, ExactRoundCapture.spacing]

private theorem quarter_word {g : U64} (lo : 3 ≤ exponent g) (hi : exponent g < 2047) :
    ∃ y : U64, exponent y < 2047 ∧ realValue y = 1 / 4 * realValue g := by
  have fits : g.val - 2^53 < 2^64 := (Nat.sub_le _ _).trans_lt g.hBounds
  let y : U64 := UScalar.ofNatCore (g.val - 2^53) fits
  have bits : y.val = g.val - 2^53 := UScalar.ofNatCore_val_eq _
  have fields : negative y = negative g ∧ exponent g = exponent y + 2 ∧
      fraction y = fraction g := by
    rw [negative, negative, decide_eq_decide]
    unfold exponent fraction at *
    exact ⟨by omega, by omega, by omega⟩
  have mag : magnitude g = 4 * magnitude y := by
    rw [magnitude, magnitude, if_neg (by omega), if_neg (by omega), fields.2.2,
      show exponent g - 1 = exponent y - 1 + 2 by omega, pow_add]
    ring
  refine ⟨y, by omega, ?_⟩
  rw [value_eq, value_eq, fields.1, mag, Nat.cast_mul, Nat.cast_ofNat]
  cases negative g <;> simp only [signedBy, Bool.false_eq_true, ↓reduceIte] <;> ring

private theorem quarter_exact {g : U64} (lo : 3 ≤ exponent g)
    (finite : exponent (quarter.mul (.input g)).bits < 2047) :
    realValue (quarter.mul (.input g)).bits = (quarter.mul (.input g)).target := by
  change exponent (Op.mul.word quarter.bits g) < 2047 at finite
  obtain ⟨y, fy, eq⟩ := quarter_word lo (Op.operands finite).2
  have exact : realValue y = Op.mul.exact quarter.bits g := by
    change _ = quarter.target * realValue g
    rw [quarter_target, eq]
  have h := ((Op.observed finite).nearest finite y fy).minimal
  rw [exact, sub_self, abs_zero] at h
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp h)).symm

/-- The bit pattern is always the actual product, even for a
coefficient outside the range required by a Rust layout. -/
def factor (g : U64) : Rounded :=
  let q := quarter.mul (.input g)
  { q with
    radius := if 3 ≤ exponent g then 0 else q.radius
    error := fun finite => by
      split
      · rename_i lo
        rw [quarter_exact lo finite, sub_self, abs_zero]
      · exact q.error finite }

theorem factor_target (g : U64) : (factor g).target = 1 / 4 * realValue g := by
  change quarter.target * _ = _
  rw [quarter_target]
  rfl

private theorem abs_value (g : U64) :
    |realValue g| = magnitude g * spacing 0 := by
  rw [value_eq]
  have pos := spacing_pos 0
  have nn : 0 ≤ (magnitude g : ℝ) * spacing 0 := by positivity
  cases negative g <;> simp [signedBy, abs_of_nonneg nn]

/-- Layout checks that the rounded inverse square is normal.
In particular the quarter coefficient cannot lose a low bit. -/
theorem normal_square {g : U64} (nonzero : 0 < exponent (Op.mul.word g g))
    (finite : exponent (Op.mul.word g g) < 2047) : 3 ≤ exponent g := by
  by_contra! tiny
  have small : magnitude g ≤ 2^54 := by
    have bound := fraction_bound g
    unfold magnitude
    have cases : exponent g = 0 ∨ exponent g = 1 ∨ exponent g = 2 := by omega
    rcases cases with h | h | h <;> norm_num [h] <;> omega
  have big : 1 ≤ magnitude (Op.mul.word g g) := by
    rw [magnitude, if_neg nonzero.ne']
    exact Nat.mul_pos (by omega) (by positivity)
  have pos := spacing_pos 0
  have upper := mul_le_mul_of_nonneg_right
    (show (magnitude g : ℝ) ≤ 2^54 by exact_mod_cast small) pos.le
  have lower := mul_le_mul_of_nonneg_right
    (show (1:ℝ) ≤ magnitude (Op.mul.word g g) by exact_mod_cast big) pos.le
  rw [← abs_value] at upper
  rw [one_mul, ← abs_value] at lower
  have near := (Op.error finite).trans (min_le_left _ _)
  have limit := (abs_sub_abs_le_abs_sub (realValue (Op.mul.word g g))
    (Op.mul.exact g g)).trans near
  rw [Op.exact, Op.eval, abs_mul] at limit
  have sq := mul_self_le_mul_self (abs_nonneg _) upper
  have lt : 2 * ((2:ℝ)^54 * spacing 0) * (2^54 * spacing 0) < spacing 0 := by
    norm_num [spacing]
  linarith only [limit, lower, sq, lt]

theorem factor_radius {g : U64} (nonzero : 0 < exponent (Op.mul.word g g))
    (finite : exponent (Op.mul.word g g) < 2047) : (factor g).radius = 0 :=
  if_pos (normal_square nonzero finite)

theorem factor_value {g : U64} (nonzero : 0 < exponent (Op.mul.word g g))
    (finite : exponent (Op.mul.word g g) < 2047) :
    exponent (factor g).bits < 2047 ∧ (factor g).value = 1 / 4 * realValue g := by
  obtain ⟨fg, _, _, square⟩ := (Op.mul.finite_iff g g).mp finite
  rw [Op.exact, Op.eval, abs_mul] at square
  have ok : exponent (factor g).bits < 2047 := by
    apply (factor g).finite_iff.mpr
    change exponent quarter.bits < 2047 ∧ exponent g < 2047 ∧
      |quarter.target * realValue g| < ExactRoundCapture.overflow
    refine ⟨by unfold quarter Rounded.input; decide, fg, ?_⟩
    rw [quarter_target, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have big : 1 < ExactRoundCapture.overflow := by norm_num [ExactRoundCapture.overflow_eq]
    nlinarith only [square, big, sq_nonneg (|realValue g| - 1 / 2)]
  have close := (factor g).error ok
  rw [factor_radius nonzero finite, factor_target] at close
  exact ⟨ok, sub_eq_zero.mp (abs_nonpos_iff.mp close)⟩

end BinaryMomentum

/-- info: 'Navier.StaggeredCapture.BinaryMomentum.quarter_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryMomentum.quarter_target

/-- info: 'Navier.StaggeredCapture.BinaryMomentum.normal_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryMomentum.normal_square

/-- info: 'Navier.StaggeredCapture.BinaryMomentum.factor_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryMomentum.factor_target

/-- info: 'Navier.StaggeredCapture.BinaryMomentum.factor_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryMomentum.factor_radius

/-- info: 'Navier.StaggeredCapture.BinaryMomentum.factor_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryMomentum.factor_value

end
end Navier.StaggeredCapture
