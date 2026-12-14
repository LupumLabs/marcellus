import Navier.ResidueSignCapture.Funs
import Navier.Arithmetic.ResidueSign.QuotientBits
import Navier.Arithmetic.ResidueSign.OrientedDoubling

/-! Refinement of the production residue kernels at the Aeneas word boundary. -/

namespace Navier.ResidueSignCapture

open Aeneas Aeneas.Std Result WP NavierResidueSignCapture Navier.Arithmetic.ResidueSign

set_option autoImplicit false

theorem quotient_step_refines (modulus remainder : U64) (canonical : remainder.val < modulus.val) :
    ∃ bit next, kernel.quotient_step modulus remainder = ok (some (bit, next)) ∧
      (bit.val, next.val) = quotientStep modulus.val remainder.val := by
  have admitted : ¬ modulus ≤ remainder :=
    fun invalid => (not_le_of_gt canonical) ((UScalar.le_equiv _ _).mp invalid)
  obtain ⟨complement, compCall, compSpec⟩ :=
    spec_imp_exists (U64.sub_spec (x := modulus) (y := remainder) canonical.le)
  have compVal := compSpec.1
  by_cases subtract : complement ≤ remainder
  · have bound := (UScalar.le_equiv _ _).mp subtract
    obtain ⟨next, subCall, subSpec⟩ :=
      spec_imp_exists (U64.sub_spec (x := remainder) (y := complement) bound)
    refine ⟨1#u64, next, ?_, ?_⟩
    · simp only [kernel.quotient_step, if_neg admitted, compCall, bind_tc_ok, if_pos subtract, subCall]
    · rw [compVal] at bound
      simp [quotientStep, bound, subSpec.1, compVal]
  · have bound := (UScalar.le_equiv _ _).not.mp subtract
    have sumLt : remainder.val + remainder.val < modulus.val := by omega
    have sumFits : remainder.val + remainder.val ≤ U64.max := by scalar_tac
    obtain ⟨next, addCall, addVal⟩ :=
      spec_imp_exists (U64.add_spec (x := remainder) (y := remainder) sumFits)
    refine ⟨0#u64, next, ?_, ?_⟩
    · simp only [kernel.quotient_step, if_neg admitted, compCall, bind_tc_ok, if_neg subtract, addCall]
    · rw [compVal] at bound
      simp [quotientStep, bound, addVal]

theorem quotient_step_correct (modulus remainder : U64) (canonical : remainder.val < modulus.val) :
    ∃ bit next, kernel.quotient_step modulus remainder = ok (some (bit, next)) ∧
      bit.val < 2 ∧ next.val < modulus.val ∧
      remainder.val + remainder.val = bit.val * modulus.val + next.val := by
  obtain ⟨bit, next, called, hval⟩ := quotient_step_refines modulus remainder canonical
  exact ⟨bit, next, called, by simpa only [← hval] using quotientStep_spec canonical⟩

theorem quotient_step_rejects (modulus remainder : U64) (invalid : modulus.val ≤ remainder.val) :
    kernel.quotient_step modulus remainder = ok none := by
  have rejected := (UScalar.le_equiv modulus remainder).mpr invalid
  simp [kernel.quotient_step, rejected]

theorem add_modulo_refines (modulus left right : U64)
    (canonicalLeft : left.val < modulus.val) (canonicalRight : right.val < modulus.val) :
    ∃ out, kernel.add_modulo modulus left right = ok (some out) ∧
      out.val = addModulo modulus.val left.val right.val := by
  have admittedLeft : ¬ modulus ≤ left :=
    fun invalid => (not_le_of_gt canonicalLeft) ((UScalar.le_equiv _ _).mp invalid)
  have admittedRight : ¬ modulus ≤ right :=
    fun invalid => (not_le_of_gt canonicalRight) ((UScalar.le_equiv _ _).mp invalid)
  obtain ⟨complement, compCall, compSpec⟩ :=
    spec_imp_exists (U64.sub_spec (x := modulus) (y := right) canonicalRight.le)
  have compVal := compSpec.1
  by_cases subtract : complement ≤ left
  · have bound := (UScalar.le_equiv _ _).mp subtract
    obtain ⟨out, subCall, subSpec⟩ :=
      spec_imp_exists (U64.sub_spec (x := left) (y := complement) bound)
    refine ⟨out, ?_, ?_⟩
    · simp only [kernel.add_modulo, if_neg admittedLeft, if_neg admittedRight, compCall, bind_tc_ok,
        if_pos subtract, subCall]
    · rw [compVal] at bound
      simp [addModulo, bound, subSpec.1, compVal]
  · have bound := (UScalar.le_equiv _ _).not.mp subtract
    have sumLt : left.val + right.val < modulus.val := by omega
    have sumFits : left.val + right.val ≤ U64.max := by scalar_tac
    obtain ⟨out, addCall, addVal⟩ :=
      spec_imp_exists (U64.add_spec (x := left) (y := right) sumFits)
    refine ⟨out, ?_, ?_⟩
    · simp only [kernel.add_modulo, if_neg admittedLeft, if_neg admittedRight, compCall, bind_tc_ok,
        if_neg subtract, addCall]
    · rw [compVal] at bound
      simp [addModulo, bound, addVal]

theorem add_modulo_correct (modulus left right : U64)
    (canonicalLeft : left.val < modulus.val) (canonicalRight : right.val < modulus.val) :
    ∃ out, kernel.add_modulo modulus left right = ok (some out) ∧
      out.val = (left.val + right.val) % modulus.val := by
  obtain ⟨out, called, hval⟩ := add_modulo_refines modulus left right canonicalLeft canonicalRight
  exact ⟨out, called, hval.trans (addModulo_spec canonicalLeft canonicalRight)⟩

theorem add_modulo_rejects (modulus left right : U64)
    (invalid : modulus.val ≤ left.val ∨ modulus.val ≤ right.val) :
    kernel.add_modulo modulus left right = ok none := by
  rcases invalid with hleft | hright
  · have rejected := (UScalar.le_equiv modulus left).mpr hleft
    simp [kernel.add_modulo, rejected]
  · have rejected := (UScalar.le_equiv modulus right).mpr hright
    by_cases hleft : modulus ≤ left <;> simp [kernel.add_modulo, hleft, rejected]

/-- The widened product fits in `u128` and its remainder fits back in `u64`. -/
theorem multiply_modulo_correct (modulus left right : U64)
    (canonicalLeft : left.val < modulus.val) (canonicalRight : right.val < modulus.val) :
    ∃ out, kernel.multiply_modulo modulus left right = ok (some out) ∧
      out.val = (left.val * right.val) % modulus.val := by
  have admittedLeft := (UScalar.le_equiv modulus left).not.mpr (not_le_of_gt canonicalLeft)
  have admittedRight := (UScalar.le_equiv modulus right).not.mpr (not_le_of_gt canonicalRight)
  have positive : 0 < modulus.val := Nat.zero_lt_of_lt canonicalLeft
  have productFits : left.val * right.val ≤ U128.max :=
    (Nat.mul_le_mul (U64.le_max left) (U64.le_max right)).trans (by norm_num [U128.max_eq])
  obtain ⟨product, multiplyCall, productVal⟩ := spec_imp_exists
    (U128.mul_spec (x := UScalar.cast .U128 left) (y := UScalar.cast .U128 right)
      (by simpa only [U64.cast_U128_val_eq] using productFits))
  have nonzero : (UScalar.cast .U128 modulus).val ≠ 0 := by
    simpa only [U64.cast_U128_val_eq] using positive.ne'
  obtain ⟨rem, remCall, remVal⟩ := spec_imp_exists (U128.rem_spec product nonzero)
  simp only [U64.cast_U128_val_eq] at productVal remVal
  have remFits : rem.val < 2 ^ UScalarTy.U64.numBits :=
    remVal ▸ (Nat.mod_lt _ positive).trans (U64.lt_succ_max modulus)
  refine ⟨UScalar.cast .U64 rem, ?_, ?_⟩
  · simp only [kernel.multiply_modulo, if_neg admittedLeft, if_neg admittedRight, lift,
      bind_tc_ok, multiplyCall, remCall]
  · rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt remFits, remVal, productVal]

theorem multiply_modulo_rejects (modulus left right : U64)
    (invalid : modulus.val ≤ left.val ∨ modulus.val ≤ right.val) :
    kernel.multiply_modulo modulus left right = ok none := by
  rcases invalid with hleft | hright
  · have rejected := (UScalar.le_equiv modulus left).mpr hleft
    simp [kernel.multiply_modulo, rejected]
  · have rejected := (UScalar.le_equiv modulus right).mpr hright
    by_cases hleft : modulus ≤ left <;> simp [kernel.multiply_modulo, hleft, rejected]

/-- The four outcomes of the mathematical classifier as Rust enum variants. -/
def encodeBranch : Branch → kernel.RoundBranch
  | .positive => .Positive
  | .negative => .Negative
  | .midpoint => .Midpoint
  | .seam => .Seam

private theorem classify_by_distance (grid anchor width : ℕ)
    (even : grid % 2 = 0) (canonical : anchor < grid) (positive : 0 < width) :
    classify grid anchor width =
      if anchor < grid / 2 then
        if width ≤ grid / 2 - anchor then .positive else .midpoint
      else if width ≤ grid - anchor then .negative else .seam := by
  unfold classify
  split_ifs <;> first | rfl | omega

/-- The source checks every input guard before subtracting either endpoint. -/
private theorem classify_checked (grid anchor width : U64) :
    kernel.classify grid anchor width =
      if 2 ≤ grid.val ∧ grid.val % 2 = 0 ∧ anchor.val < grid.val ∧
        0 < width.val ∧ 8 * width.val ≤ grid.val
      then ok (some (encodeBranch (classify grid.val anchor.val width.val)))
      else ok none := by
  obtain ⟨parity, parityCall, parityVal⟩ :=
    spec_imp_exists (U64.rem_spec grid (y := 2#u64) (by decide))
  obtain ⟨cap, capCall, capVal⟩ := UScalar.div_spec grid (y := 8#u64) (by decide)
  obtain ⟨half, halfCall, halfVal⟩ := UScalar.div_spec grid (y := 2#u64) (by decide)
  change parity.val = grid.val % 2 at parityVal
  change cap.val = grid.val / 8 at capVal
  change half.val = grid.val / 2 at halfVal
  simp only [kernel.classify, parityCall, capCall, halfCall, bind_tc_ok, UScalar.lt_equiv,
    UScalar.le_equiv, UScalar.eq_equiv, parityVal, capVal, halfVal,
    show (0#u64).val = 0 by rfl, show (1#u64).val = 1 by rfl, show (2#u64).val = 2 by rfl]
  by_cases valid : 2 ≤ grid.val ∧ grid.val % 2 = 0 ∧ anchor.val < grid.val ∧
      0 < width.val ∧ 8 * width.val ≤ grid.val
  · rw [if_pos valid]
    obtain ⟨large, even, canonical, positive, narrow⟩ := valid
    have capBound : ¬ grid.val / 8 < width.val := by omega
    simp only [if_neg (not_lt_of_ge large), if_neg (by omega : grid.val % 2 ≠ 1),
      if_neg (not_le_of_gt canonical), if_neg positive.ne', if_neg capBound]
    rw [classify_by_distance _ _ _ even canonical positive]
    by_cases lower : anchor.val < grid.val / 2
    · have bounded : anchor.val ≤ half.val := by omega
      obtain ⟨gap, gapCall, gapVal⟩ := spec_imp_exists
        (U64.sub_spec (x := half) (y := anchor) bounded)
      simp only [if_pos lower, gapCall, bind_tc_ok, gapVal.1, halfVal]
      by_cases fits : width.val ≤ grid.val / 2 - anchor.val <;> simp [fits, encodeBranch]
    · obtain ⟨gap, gapCall, gapVal⟩ := spec_imp_exists
        (U64.sub_spec (x := grid) (y := anchor) canonical.le)
      simp only [if_neg lower, gapCall, bind_tc_ok, gapVal.1]
      by_cases fits : width.val ≤ grid.val - anchor.val <;> simp [fits, encodeBranch]
  · rw [if_neg valid]
    repeat' first | rfl | omega | split

theorem classify_refines (grid anchor width : U64)
    (large : 2 ≤ grid.val) (even : grid.val % 2 = 0) (canonical : anchor.val < grid.val)
    (positive : 0 < width.val) (narrow : 8 * width.val ≤ grid.val) :
    kernel.classify grid anchor width =
      ok (some (encodeBranch (classify grid.val anchor.val width.val))) := by
  rw [classify_checked, if_pos ⟨large, even, canonical, positive, narrow⟩]

theorem classify_rejects (grid anchor width : U64)
    (invalid : grid.val < 2 ∨ grid.val % 2 ≠ 0 ∨ grid.val ≤ anchor.val ∨
      width.val = 0 ∨ grid.val < 8 * width.val) :
    kernel.classify grid anchor width = ok none := by
  rw [classify_checked, if_neg (by omega)]

/-- A covered, centered residue has the sign or oriented doubling certified by the returned branch. -/
theorem classify_correct (grid anchor width : U64) {M value : ℤ}
    (large : 2 ≤ grid.val) (even : grid.val % 2 = 0) (canonical : anchor.val < grid.val)
    (positive : 0 < width.val) (narrow : 8 * width.val ≤ grid.val)
    (modulusPositive : 0 < M) (centered : Centered M value)
    (cover : Covers M grid.val anchor.val width.val value) :
    ∃ branch, kernel.classify grid anchor width = ok (some branch) ∧
      match branch with
      | .Positive => 0 < value
      | .Negative => value < 0
      | .Midpoint => 3 * M < 8 * |value| ∧ DoubleSpec M value (midpointValue M value) (-1)
      | .Seam => 8 * |value| < M ∧ DoubleSpec M value (2 * value) 1 := by
  refine ⟨_, classify_refines grid anchor width large even canonical positive narrow, ?_⟩
  have spec := classify_spec modulusPositive (by omega) (Int.natCast_nonneg anchor.val)
    (by exact_mod_cast canonical) (by exact_mod_cast narrow) centered cover
  cases branch : classify grid.val anchor.val width.val <;> simpa only [branch, encodeBranch] using spec

end Navier.ResidueSignCapture
