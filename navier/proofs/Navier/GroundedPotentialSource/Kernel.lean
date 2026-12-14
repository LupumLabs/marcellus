import Navier.GroundedPotentialSource.Funs
import Mathlib.Tactic.Ring

/-! Exactness of the extracted four-column grounded row check. -/

namespace Navier.GroundedPotentialSource

open Aeneas Aeneas.Std Result WP
open NavierGroundedPotentialSource.grounded_potential.row_words

def radix : Nat := 2 ^ 64

private def join (low midLow midHigh high : Nat) : Nat :=
  low + radix * (midLow + radix * (midHigh + radix * high))

/-- Decode one four-limb term of a checked row. The least significant column comes first. -/
def decode (term : RowColumn → U64) (low midLow midHigh high : RowColumn) : Nat :=
  join (term low).val (term midLow).val (term midHigh).val (term high).val

/-- The decoded centre times the diagonal equals the sum of the decoded source
and six neighbour terms. -/
def rowEquation (diagonal : U8) (low midLow midHigh high : RowColumn) : Prop :=
  diagonal.val * decode RowColumn.center low midLow midHigh high =
    decode RowColumn.inlet low midLow midHigh high +
    decode RowColumn.x_min low midLow midHigh high +
    decode RowColumn.x_max low midLow midHigh high +
    decode RowColumn.y_min low midLow midHigh high +
    decode RowColumn.y_max low midLow midHigh high +
    decode RowColumn.z_min low midLow midHigh high +
    decode RowColumn.z_max low midLow midHigh high

private def lhs (diagonal : U8) (column : RowColumn) : Nat :=
  diagonal.val * column.center.val

private def rhs (column : RowColumn) : Nat :=
  column.inlet.val + column.x_min.val + column.x_max.val +
    column.y_min.val + column.y_max.val + column.z_min.val + column.z_max.val

private theorem radix_source : RADIX = ok 18446744073709551616#u128 := by
  unfold RADIX
  rfl

private theorem limb_lt_radix (word : U64) : word.val < radix := word.hmax

private theorem diagonal_bound (diagonal : U8) : diagonal.val ≤ 255 := by
  have bound := diagonal.hmax
  change diagonal.val < 256 at bound
  omega

private theorem add_digit (accum : U128) (digit : U64)
    (accum_bound : accum.val ≤ 6 * (radix - 1)) :
    ∃ next, accum + core.convert.num.FromU128U64.from digit = ok next ∧
      next.val = accum.val + digit.val := by
  have digit_bound := limb_lt_radix digit
  have fits : accum.val + (core.convert.num.FromU128U64.from digit).val ≤
      UScalar.max .U128 := by
    rw [core.convert.num.FromU128U64.from_val_eq, UScalar.max_UScalarTy_U128_eq, U128.max_eq]
    unfold radix at *
    omega
  obtain ⟨next, call, value⟩ := spec_imp_exists (UScalar.add_spec fits)
  exact ⟨next, call, by simpa only [core.convert.num.FromU128U64.from_val_eq] using value⟩

private theorem compare_column_spec (diagonal : U8) (column : RowColumn)
    (leftCarry rightCarry : U128) (left_bound : leftCarry.val ≤ 255)
    (right_bound : rightCarry.val ≤ 7) :
    ∃ equal left right, compare_column diagonal column leftCarry rightCarry = ok (equal, left, right) ∧
      (equal = true ↔ (lhs diagonal column + leftCarry.val) % radix =
        (rhs column + rightCarry.val) % radix) ∧
      left.val = (lhs diagonal column + leftCarry.val) / radix ∧
      right.val = (rhs column + rightCarry.val) / radix ∧ left.val ≤ 255 ∧ right.val ≤ 7 := by
  let d := core.convert.num.FromU128U8.from diagonal
  let a := core.convert.num.FromU128U64.from column.center
  let start := core.convert.num.FromU128U64.from column.inlet
  have dv : d.val = diagonal.val := core.convert.num.FromU128U8.from_val_eq _
  have av : a.val = column.center.val := core.convert.num.FromU128U64.from_val_eq _
  have startv : start.val = column.inlet.val := core.convert.num.FromU128U64.from_val_eq _
  have a_bound := limb_lt_radix column.center
  have lhs_bound : lhs diagonal column ≤ 255 * (radix - 1) :=
    Nat.mul_le_mul (diagonal_bound diagonal) (by omega)
  have mulFits : d.val * a.val ≤ UScalar.max .U128 := by
    rw [dv, av, UScalar.max_UScalarTy_U128_eq, U128.max_eq]
    change lhs diagonal column ≤ _
    unfold radix at *
    omega
  obtain ⟨product, product_call, product_value⟩ := spec_imp_exists (UScalar.mul_spec mulFits)
  have product_value' : product.val = lhs diagonal column := by
    simpa only [dv, av, lhs] using product_value
  have leftFits : product.val + leftCarry.val ≤ UScalar.max .U128 := by
    rw [product_value', UScalar.max_UScalarTy_U128_eq, U128.max_eq]
    unfold radix at *
    omega
  obtain ⟨leftSum, left_call, left_value⟩ := spec_imp_exists (UScalar.add_spec leftFits)
  rw [product_value'] at left_value

  have d0 := limb_lt_radix column.inlet
  have d1 := limb_lt_radix column.x_min
  have d2 := limb_lt_radix column.x_max
  have d3 := limb_lt_radix column.y_min
  have d4 := limb_lt_radix column.y_max
  have d5 := limb_lt_radix column.z_min
  have d6 := limb_lt_radix column.z_max
  obtain ⟨s1, c1, v1⟩ := add_digit start column.x_min (by omega)
  obtain ⟨s2, c2, v2⟩ := add_digit s1 column.x_max (by omega)
  obtain ⟨s3, c3, v3⟩ := add_digit s2 column.y_min (by omega)
  obtain ⟨s4, c4, v4⟩ := add_digit s3 column.y_max (by omega)
  obtain ⟨s5, c5, v5⟩ := add_digit s4 column.z_min (by omega)
  obtain ⟨s6, c6, v6⟩ := add_digit s5 column.z_max (by omega)
  have s6v : s6.val = rhs column := by rw [v6, v5, v4, v3, v2, v1, startv, rhs]
  have rhs_bound : rhs column ≤ 7 * (radix - 1) := by unfold rhs; omega
  have rightFits : s6.val + rightCarry.val ≤ UScalar.max .U128 := by
    rw [s6v, UScalar.max_UScalarTy_U128_eq, U128.max_eq]
    unfold radix at *
    omega
  obtain ⟨rightSum, right_call, right_value⟩ := spec_imp_exists (UScalar.add_spec rightFits)
  rw [s6v] at right_value

  have nz : (18446744073709551616#u128).val ≠ 0 := by decide
  obtain ⟨lrem, lrem_call, lrem_value⟩ := spec_imp_exists (UScalar.rem_spec leftSum nz)
  obtain ⟨rrem, rrem_call, rrem_value⟩ := spec_imp_exists (UScalar.rem_spec rightSum nz)
  obtain ⟨lquo, lquo_call, lquo_value⟩ := UScalar.div_spec leftSum nz
  obtain ⟨rquo, rquo_call, rquo_value⟩ := UScalar.div_spec rightSum nz
  have lv : lquo.val = (lhs diagonal column + leftCarry.val) / radix := by
    rw [← left_value]
    exact lquo_value
  have rv : rquo.val = (rhs column + rightCarry.val) / radix := by
    rw [← right_value]
    exact rquo_value

  refine ⟨decide (lrem = rrem), lquo, rquo, ?_, ?_, lv, rv, ?_, ?_⟩
  · simp only [compare_column, lift, bind_tc_ok, radix_source]
    rw [← show d = core.convert.num.FromU128U8.from diagonal from rfl,
      ← show a = core.convert.num.FromU128U64.from column.center from rfl,
      product_call, bind_tc_ok, left_call, bind_tc_ok,
      ← show start = core.convert.num.FromU128U64.from column.inlet from rfl,
      c1, bind_tc_ok, c2, bind_tc_ok, c3, bind_tc_ok, c4, bind_tc_ok,
      c5, bind_tc_ok, c6, bind_tc_ok, right_call, bind_tc_ok,
      lrem_call, bind_tc_ok, rrem_call, bind_tc_ok, lquo_call, bind_tc_ok,
      rquo_call, bind_tc_ok]
  · rw [decide_eq_true_eq, UScalar.eq_equiv, ← left_value, ← right_value]
    exact iff_of_eq (congrArg₂ Eq lrem_value rrem_value)
  · rw [lv]
    unfold radix at *
    omega
  · rw [rv]
    unfold radix at *
    omega

private theorem compare_with_tail (a b leftCarry rightCarry p q : Nat) :
    ((a + leftCarry) % radix = (b + rightCarry) % radix ∧
      p + (a + leftCarry) / radix = q + (b + rightCarry) / radix) ↔
    a + radix * p + leftCarry = b + radix * q + rightCarry := by
  rw [Nat.add_right_comm a, Nat.add_right_comm b]
  constructor
  · rintro ⟨rem, quo⟩
    have split (x tail : Nat) :
        x + radix * tail = x % radix + radix * (tail + x / radix) := by
      rw [Nat.add_comm tail, Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div]
    rw [split (a + leftCarry), split (b + rightCarry), rem, quo]
  · intro eq
    constructor
    · simpa only [Nat.add_mul_mod_self_left] using congrArg (· % radix) eq
    · have pos : 0 < radix := by decide
      simpa only [Nat.add_mul_div_left _ _ pos, Nat.add_comm] using congrArg (· / radix) eq

private theorem row_equation_columns (diagonal : U8) (low midLow midHigh high : RowColumn) :
    rowEquation diagonal low midLow midHigh high ↔
      join (lhs diagonal low) (lhs diagonal midLow) (lhs diagonal midHigh) (lhs diagonal high) =
      join (rhs low) (rhs midLow) (rhs midHigh) (rhs high) := by
  unfold rowEquation decode lhs rhs join
  constructor <;> intro h <;> ring_nf at h ⊢ <;> exact h

/-- The extracted checker always returns and compares the full decoded row,
including any carry beyond the four stored limbs. -/
theorem row_is_balanced_spec (diagonal : U8) (low midLow midHigh high : RowColumn) :
    ∃ result, row_is_balanced diagonal low midLow midHigh high = ok result ∧
      (result = true ↔ rowEquation diagonal low midLow midHigh high) := by
  obtain ⟨b0, l0, r0, c0, m0, lv0, rv0, lb0, rb0⟩ :=
    compare_column_spec diagonal low 0#u128 0#u128 (by decide) (by decide)
  obtain ⟨b1, l1, r1, c1, m1, lv1, rv1, lb1, rb1⟩ :=
    compare_column_spec diagonal midLow l0 r0 lb0 rb0
  obtain ⟨b2, l2, r2, c2, m2, lv2, rv2, lb2, rb2⟩ :=
    compare_column_spec diagonal midHigh l1 r1 lb1 rb1
  obtain ⟨b3, l3, r3, c3, m3, lv3, rv3, _, _⟩ :=
    compare_column_spec diagonal high l2 r2 lb2 rb2
  refine ⟨b0 && b1 && b2 && b3 && decide (l3 = r3), ?_, ?_⟩
  · simp [row_is_balanced, c0, c1, c2, c3]
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  · have e3 := compare_with_tail (lhs diagonal high) (rhs high) l2.val r2.val 0 0
    simp only [← lv3, ← rv3, Nat.zero_add, Nat.mul_zero, Nat.add_zero] at e3
    have e2 := compare_with_tail (lhs diagonal midHigh) (rhs midHigh) l1.val r1.val
      (lhs diagonal high) (rhs high)
    rw [← lv2, ← rv2] at e2
    have e1 := compare_with_tail (lhs diagonal midLow) (rhs midLow) l0.val r0.val
      (lhs diagonal midHigh + radix * lhs diagonal high)
      (rhs midHigh + radix * rhs high)
    rw [← lv1, ← rv1] at e1
    have e0 := compare_with_tail (lhs diagonal low) (rhs low) (0#u128).val (0#u128).val
      (lhs diagonal midLow + radix * (lhs diagonal midHigh + radix * lhs diagonal high))
      (rhs midLow + radix * (rhs midHigh + radix * rhs high))
    rw [← lv0, ← rv0] at e0
    rw [row_equation_columns]
    simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq, m0, m1, m2, m3, UScalar.eq_equiv]
    rw [e3, e2, e1, e0]
    rfl

theorem row_is_balanced_iff (diagonal : U8) (low midLow midHigh high : RowColumn) :
    row_is_balanced diagonal low midLow midHigh high = ok true ↔
      rowEquation diagonal low midLow midHigh high := by
  obtain ⟨_, called, accepted⟩ := row_is_balanced_spec diagonal low midLow midHigh high
  rw [called, Result.ok.injEq]
  exact accepted

end Navier.GroundedPotentialSource
