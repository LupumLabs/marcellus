import Max.BackwardEuler.TwoBathCovarianceReadouts
import Max.Frontiers.CertificateReplayArithmetic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-! Total exact admission checks for the captured two-bath words. -/

namespace Max.TwoBathCovarianceWords

open Aeneas Aeneas.Std Result WP
open MaxTwoBathCovarianceSource.two_bath_covariance.kernel
open TwoBathCovarianceReadouts (RowWords rowValue)
open CertificateReplayArithmetic (i32_abs u32_abs fits_i128 widen_i32 widen_u32)

set_option autoImplicit false

abbrev ColumnWords := Std.Array I32 4#usize

private def wordAt {n : Usize} (words : Std.Array I32 n) (i : Fin n.val) : I32 :=
  words.val[i.val]'(by simpa only [words.property] using i.isLt)

/-- Signed reference-column entries, in row order. -/
def columnValue (words : ColumnWords) (i : Fin 4) : ℤ := (wordAt words i).val

private theorem read_at {n : Usize} (words : Std.Array I32 n) (i : Fin n.val)
    (index : Usize) (position : index.val = i.val) :
    words.index_usize index = ok (wordAt words i) := by
  have inside : index.val < words.val.length := by
    rw [position, words.property]
    exact i.isLt
  obtain ⟨out, run, value⟩ := spec_imp_exists (Array.index_usize_spec words index inside)
  exact run.trans (congrArg ok (by simpa only [wordAt, position] using value))

private theorem read_column (column : ColumnWords) (i : Fin 4)
    (index : Usize) (position : index.val = i.val) :
    column.index_usize index = ok (wordAt column i) :=
  read_at column i index position

private theorem read_row (row : RowWords) (i : Fin 2)
    (index : Usize) (position : index.val = i.val) :
    row.index_usize index = ok (wordAt row i) :=
  read_at row i index position

private theorem i32_wide (x : I32) : (IScalar.cast .I128 x).val.natAbs ≤ 2 ^ 32 :=
  (widen_i32 x).symm ▸ (i32_abs x).trans (by decide)

private theorem u32_wide (x : U32) : (UScalar.hcast .I128 x).val.natAbs ≤ 2 ^ 32 := by
  rw [widen_u32, Int.natAbs_natCast]
  exact u32_abs x

private theorem product (x y : I128) (hx : x.val.natAbs ≤ 2 ^ 32) (hy : y.val.natAbs ≤ 2 ^ 32) :
    ∃ z : I128, x * y = ok z ∧ z.val = x.val * y.val ∧ z.val.natAbs ≤ 2 ^ 64 := by
  have bound : (x.val * y.val).natAbs ≤ 2 ^ 64 := by
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul hx hy).trans_eq (by decide)
  have fits := fits_i128 _ (bound.trans (by decide))
  obtain ⟨z, run, value⟩ := spec_imp_exists (I128.mul_spec fits.1 fits.2)
  exact ⟨z, run, value, value ▸ bound⟩

private theorem plus (x y : I128) {a b : ℕ} (hx : x.val.natAbs ≤ a)
    (hy : y.val.natAbs ≤ b) (small : a + b ≤ 2 ^ 102) :
    ∃ z : I128, x + y = ok z ∧ z.val = x.val + y.val ∧ z.val.natAbs ≤ a + b := by
  have bound := (Int.natAbs_add_le x.val y.val).trans (Nat.add_le_add hx hy)
  have fits := fits_i128 _ (bound.trans small)
  obtain ⟨z, run, value⟩ := spec_imp_exists (I128.add_spec fits.1 fits.2)
  exact ⟨z, run, value, value ▸ bound⟩

/-- The captured column check decides the corresponding integer Gram entry. -/
theorem pair_matches_spec (left right : ColumnWords) (denominator : U32) (diagonal : Bool) :
    pair_matches left right denominator diagonal =
      ok (decide ((∑ i : Fin 4, columnValue left i * columnValue right i) =
        if diagonal then (denominator.val : ℤ) * (denominator.val : ℤ) else 0)) := by
  have terms (i : Fin 4) :=
    product (IScalar.cast .I128 (wordAt left i)) (IScalar.cast .I128 (wordAt right i))
      (i32_wide _) (i32_wide _)
  obtain ⟨p0, run0, val0, abs0⟩ := terms 0
  obtain ⟨p1, run1, val1, abs1⟩ := terms 1
  obtain ⟨p2, run2, val2, abs2⟩ := terms 2
  obtain ⟨p3, run3, val3, abs3⟩ := terms 3
  obtain ⟨sum01, run01, val01, abs01⟩ := plus p0 p1 abs0 abs1 (by decide)
  obtain ⟨sum012, run012, val012, abs012⟩ := plus sum01 p2 abs01 abs2 (by decide)
  obtain ⟨dot, runDot, valDot, _⟩ := plus sum012 p3 abs012 abs3 (by decide)
  obtain ⟨square, runSquare, valSquare, _⟩ :=
    product (UScalar.hcast .I128 denominator) (UScalar.hcast .I128 denominator)
      (u32_wide _) (u32_wide _)
  have dotValue : dot.val = ∑ i : Fin 4, columnValue left i * columnValue right i := by
    simp only [valDot, val012, val01, val0, val1, val2, val3, widen_i32, Fin.sum_univ_succ]
    have two : (Fin.succ (1 : Fin 3) : Fin 4) = 2 := rfl
    have three : (Fin.succ (Fin.succ (1 : Fin 2)) : Fin 4) = 3 := rfl
    simp only [columnValue, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero, two, three]
    ring
  have zeroValue : (0#i128 : I128).val = 0 := rfl
  cases diagonal <;>
    simp only [pair_matches, read_column left 0 0#usize rfl, read_column left 1 1#usize rfl,
      read_column left 2 2#usize rfl, read_column left 3 3#usize rfl,
      read_column right 0 0#usize rfl, read_column right 1 1#usize rfl,
      read_column right 2 2#usize rfl, read_column right 3 3#usize rfl,
      lift, bind_tc_ok, run0, run1, run2, run3, run01, run012, runDot, Bool.false_eq_true,
      ↓reduceIte, runSquare, IScalar.eq_equiv, dotValue, zeroValue, valSquare, widen_u32]

/-- The captured determinant decides invertibility of the unscaled emission rows. -/
theorem emission_invertible_spec (left right : RowWords) :
    emission_invertible left right =
      ok (decide (rowValue left 0 * rowValue right 1 -
        rowValue left 1 * rowValue right 0 ≠ 0)) := by
  change emission_invertible left right =
      ok (decide ((wordAt left (0 : Fin 2)).val * (wordAt right (1 : Fin 2)).val -
        (wordAt left (1 : Fin 2)).val * (wordAt right (0 : Fin 2)).val ≠ 0))
  obtain ⟨p, pRun, pVal, pAbs⟩ := product (IScalar.cast .I128 (wordAt left (0 : Fin 2)))
    (IScalar.cast .I128 (wordAt right (1 : Fin 2))) (i32_wide _) (i32_wide _)
  obtain ⟨q, qRun, qVal, qAbs⟩ := product (IScalar.cast .I128 (wordAt left (1 : Fin 2)))
    (IScalar.cast .I128 (wordAt right (0 : Fin 2))) (i32_wide _) (i32_wide _)
  have bound := (Int.natAbs_sub_le p.val q.val).trans (Nat.add_le_add pAbs qAbs)
  have fits := fits_i128 _ (bound.trans (by decide))
  obtain ⟨d, dRun, dVal⟩ := spec_imp_exists (I128.sub_spec fits.1 fits.2)
  have zeroValue : (0#i128 : I128).val = 0 := rfl
  simp only [emission_invertible, read_row left 0 0#usize rfl, read_row left 1 1#usize rfl,
    read_row right 0 0#usize rfl, read_row right 1 1#usize rfl, lift, bind_tc_ok,
    pRun, qRun, dRun]
  apply congrArg ok
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, decide_eq_true_eq, ne_eq, IScalar.eq_equiv, dVal, pVal, qVal, widen_i32,
    zeroValue]

/-- The captured projector check decides trace one and determinant zero over the words. -/
theorem check_projector_spec (first : U32) (cross : I32) (second denominator : U32) :
    check_projector first cross second denominator =
      ok (decide (first.val + second.val = denominator.val ∧
        (first.val : ℤ) * (second.val : ℤ) = cross.val * cross.val)) := by
  have wide (x : U32) := UScalar.cast_val_mod_pow_greater_numBits_eq .U64 x (by decide)
  have fits : (UScalar.cast .U64 first).val + (UScalar.cast .U64 second).val ≤ U64.max := by
    rw [wide, wide]
    exact (Nat.add_le_add (u32_abs _) (u32_abs _)).trans (by rw [U64.max_eq]; decide)
  obtain ⟨trace, traceRun, traceVal⟩ := spec_imp_exists (U64.add_spec fits)
  obtain ⟨pq, pqRun, pqVal, _⟩ := product (UScalar.hcast .I128 first)
    (UScalar.hcast .I128 second) (u32_wide _) (u32_wide _)
  obtain ⟨ss, ssRun, ssVal, _⟩ :=
    product (IScalar.cast .I128 cross) (IScalar.cast .I128 cross) (i32_wide _) (i32_wide _)
  simp only [check_projector, lift, bind_tc_ok, traceRun, UScalar.eq_equiv, traceVal, wide,
    pqRun, ssRun, IScalar.eq_equiv, pqVal, ssVal, widen_u32, widen_i32]
  split <;> simp_all

private theorem unsigned_product (x y : U128)
    (hx : x.val ≤ 2 ^ 32) (hy : y.val ≤ 2 ^ 32) :
    ∃ z : U128, x * y = ok z ∧ z.val = x.val * y.val := by
  have fits := (Nat.mul_le_mul hx hy).trans (show (2 ^ 32) * (2 ^ 32) ≤ U128.max by rw [U128.max_eq]; decide)
  exact spec_imp_exists (U128.mul_spec fits)

/-- Every proposed square root either passes the exact floor guards or is refused. -/
theorem check_square_spec (first denominator root : U32) :
    check_square first denominator root = ok
      (if root.val * root.val ≤ first.val * denominator.val ∧
          first.val * denominator.val < (root.val + 1) * (root.val + 1)
        then some (decide (root.val * root.val = first.val * denominator.val))
        else none) := by
  have wide (x : U32) := UScalar.cast_val_mod_pow_greater_numBits_eq .U128 x (by decide)
  have lim (x : U32) : (UScalar.cast .U128 x).val ≤ 2 ^ 32 := by
    rw [wide]
    exact u32_abs x
  let r := UScalar.cast .U128 root
  obtain ⟨target, targetRun, targetVal⟩ :=
    unsigned_product _ _ (lim first) (lim denominator)
  obtain ⟨square, squareRun, squareVal⟩ := unsigned_product r r (lim root) (lim root)
  have one : (1#u128 : U128).val = 1 := rfl
  have nextBound : r.val + 1 ≤ 2 ^ 32 := by
    have small : root.val < 2 ^ 32 := root.bv.isLt
    change (UScalar.cast .U128 root).val + 1 ≤ _
    rw [wide]
    omega
  have fits : r.val + (1#u128 : U128).val ≤ U128.max := by
    rw [one]
    exact nextBound.trans (by rw [U128.max_eq]; decide)
  obtain ⟨next, nextRun, nextVal⟩ := spec_imp_exists (U128.add_spec fits)
  have nextSmall : next.val ≤ 2 ^ 32 := by simpa only [nextVal, one] using nextBound
  obtain ⟨nextSquare, nextSquareRun, nextSquareVal⟩ :=
    unsigned_product next next nextSmall nextSmall
  simp only [check_square, lift, bind_tc_ok, targetRun, squareRun, nextRun, nextSquareRun,
    UScalar.le_equiv, UScalar.lt_equiv, UScalar.eq_equiv, targetVal, squareVal, nextSquareVal,
    nextVal, one, r, wide]
  by_cases lower : root.val * root.val ≤ first.val * denominator.val <;>
    by_cases upper : first.val * denominator.val < (root.val + 1) * (root.val + 1) <;>
    simp [lower, upper]

/-- The exact floor is representable for every pair of input words. -/
theorem square_proposal_exists (first denominator : U32) :
    ∃ (root : U32) (answer : Bool),
      root.val = (first.val * denominator.val).sqrt ∧
      check_square first denominator root = ok (some answer) := by
  let n := first.val * denominator.val
  let root : U32 := ⟨BitVec.ofNat 32 n.sqrt⟩
  have limit : n < (2 ^ 32) * (2 ^ 32) :=
    Nat.mul_lt_mul_of_lt_of_lt first.bv.isLt denominator.bv.isLt
  have fits : n.sqrt < 2 ^ 32 := Nat.sqrt_lt.mpr limit
  have value : root.val = n.sqrt := by
    change n.sqrt % 2 ^ 32 = n.sqrt
    exact Nat.mod_eq_of_lt fits
  have floor : n.sqrt * n.sqrt ≤ n ∧ n < (n.sqrt + 1) * (n.sqrt + 1) :=
    ⟨Nat.sqrt_le n, Nat.lt_succ_sqrt n⟩
  refine ⟨root, decide (n.sqrt * n.sqrt = n), value, ?_⟩
  rw [check_square_spec, value, if_pos floor]

/-- The integer product test decides rational squareness of the first diagonal. -/
theorem diagonal_isSquare_iff (first denominator : U32) (nonzero : denominator.val ≠ 0) :
    IsSquare ((first.val : ℚ) / (denominator.val : ℚ)) ↔
      IsSquare (first.val * denominator.val) := by
  have d : (denominator.val : ℚ) ≠ 0 := by exact_mod_cast nonzero
  rw [← Rat.isSquare_natCast_iff, Nat.cast_mul]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x * (denominator.val : ℚ), ?_⟩
    apply (div_eq_iff d).mp at hx
    rw [hx]
    ring
  · rintro ⟨x, hx⟩
    refine ⟨x / (denominator.val : ℚ), ?_⟩
    apply (div_eq_iff d).mpr
    calc
      (first.val : ℚ) = (x * x) / (denominator.val : ℚ) := by
        rw [← hx, mul_div_cancel_right₀ _ d]
      _ = (x / (denominator.val : ℚ)) * (x / (denominator.val : ℚ)) *
          (denominator.val : ℚ) := by field_simp

/-- A successful square response is an exact yes or no in ℚ. -/
theorem check_square_rational (first denominator root : U32) (answer : Bool)
    (nonzero : denominator.val ≠ 0)
    (run : check_square first denominator root = ok (some answer)) :
    answer = true ↔ IsSquare ((first.val : ℚ) / (denominator.val : ℚ)) := by
  rw [diagonal_isSquare_iff _ _ nonzero]
  rw [check_square_spec] at run
  split at run
  · rename_i floor
    have h (k : ℕ) (hk : first.val * denominator.val = k * k) : k = root.val := by
      have left : root.val ≤ (first.val * denominator.val).sqrt := Nat.le_sqrt.mpr floor.1
      have right : (first.val * denominator.val).sqrt < root.val + 1 := Nat.sqrt_lt.mpr floor.2
      have ks : (first.val * denominator.val).sqrt = k := by rw [hk, Nat.sqrt_eq]
      omega
    have equality : answer = decide (root.val * root.val = first.val * denominator.val) := by
      simpa using run.symm
    rw [equality]
    constructor
    · intro yes
      exact ⟨root.val, (of_decide_eq_true yes).symm⟩
    · rintro ⟨k, hk⟩
      simpa [h k hk] using hk.symm
  · simp at run

end Max.TwoBathCovarianceWords
