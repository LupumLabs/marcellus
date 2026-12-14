import Navier.Stokes3RowIntervalCapture.Funs
import Navier.Stokes3RowRootCapture.Root
import Navier.Stokes3RowIntervalCapture.Division
import Mathlib.Tactic

/-! Exact directed interval operations and the integer ceiling square root
of the emitted row kernel. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3RowIntervalCapture.cartesian.stokes3.certificate.observation.row

namespace Navier.Stokes3RowIntervalCapture

set_option autoImplicit false

abbrev Endpoints := Array I128 2#usize

/-- A word in the two-entry endpoint array. -/
def endpoint (x : Endpoints) (i : Fin 2) : I128 :=
  x.val[i.val]'(by rw [x.length_eq]; exact i.isLt)

private theorem endpoint_read (x : Endpoints) (i : Usize) (j : Fin 2)
    (same : i.val = j.val) : Array.index_usize x i = ok (endpoint x j) := by
  have inside : i.val < x.length := by
    change i.val < x.val.length
    rw [x.length_eq, same]
    exact j.isLt
  obtain ⟨out, called, value⟩ := spec_imp_exists (Array.index_usize_spec x i inside)
  refine called.trans (congrArg ok ?_)
  unfold endpoint
  rw [value]
  congr

private theorem neg_returns (x : I128) (room : I128.min < x.val) :
    ∃ out, (-. x) = ok out ∧ out.val = -x.val :=
  spec_imp_exists (IScalar.neg_step x (by rw [IScalar.min_IScalarTy_I128_eq]; exact room.ne'))

private theorem floor_shift_returns (x : I128) :
    ∃ out, (x >>> kernel.FRACTION) = ok out ∧ out.val = x.val / (2 : Int) ^ 48 := by
  rw [kernel.FRACTION]
  obtain ⟨out, called, value, _⟩ := spec_imp_exists (I128.ShiftRight_spec x 48#u32 (by decide))
  rw [Int.shiftRight_eq_div_pow] at value
  exact ⟨out, called, value⟩

/-- Signed ceiling division by the Q48 scale, with room for the first
negation. -/
theorem ceil_shift_returns (x : I128) (room : I128.min < x.val) :
    ∃ out, kernel.ceil_shift x = ok out ∧ out.val = -((-x.val) / (2 : Int) ^ 48) := by
  obtain ⟨negated, negCall, negVal⟩ := neg_returns x room
  obtain ⟨floor, floorCall, floorVal⟩ := floor_shift_returns negated
  have lower : I128.min < floor.val := by
    rw [floorVal, I128.min_eq]
    have word := negated.hmin
    norm_num [I128.min_eq, IScalarTy.numBits] at word ⊢
    omega
  obtain ⟨out, outCall, outVal⟩ := neg_returns floor lower
  refine ⟨out, ?_, by rw [outVal, floorVal, negVal]⟩
  simp only [kernel.ceil_shift, negCall, floorCall, outCall, bind_tc_ok]

/-- The lower endpoint is the signed floor and the upper endpoint is the
signed ceiling, each after dividing by the Q48 scale. -/
theorem rounded_returns (x : Endpoints) (upper_room : I128.min < (endpoint x 1).val) :
    ∃ out, kernel.rounded x = ok out ∧
      (endpoint out 0).val = (endpoint x 0).val / (2 : Int) ^ 48 ∧
      (endpoint out 1).val = -((-(endpoint x 1).val) / (2 : Int) ^ 48) := by
  obtain ⟨lo, loCall, loVal⟩ := floor_shift_returns (endpoint x 0)
  obtain ⟨hi, hiCall, hiVal⟩ := ceil_shift_returns (endpoint x 1) upper_room
  refine ⟨Array.make 2#usize [lo, hi], ?_, loVal, hiVal⟩
  simp only [kernel.rounded, endpoint_read x 0#usize 0 rfl, endpoint_read x 1#usize 1 rfl,
    loCall, hiCall, bind_tc_ok]

private theorem div_enclosure {lower upper outLower outUpper d : Int} (positive : 0 < d)
    (loVal : outLower = lower / d) (hiVal : outUpper = -((-upper) / d))
    {z : ℝ} (lo : lower ≤ z) (hi : z ≤ upper) :
    outLower ≤ z / (d : ℝ) ∧ z / (d : ℝ) ≤ outUpper := by
  have divisor : (0 : ℝ) < d := by exact_mod_cast positive
  have loInt : outLower * d ≤ lower := by
    rw [loVal]
    exact Int.ediv_mul_le _ positive.ne'
  have hiInt : upper ≤ outUpper * d := by
    rw [hiVal, neg_mul]
    have bound := Int.ediv_mul_le (-upper) (b := d) positive.ne'
    simpa only [neg_neg] using neg_le_neg bound
  exact ⟨(le_div_iff₀ divisor).2 ((by exact_mod_cast loInt : (outLower : ℝ) * d ≤ lower).trans lo),
    (div_le_iff₀ divisor).2 (hi.trans (by exact_mod_cast hiInt))⟩

/-- Every real value between the input endpoints stays between the returned
endpoints after scaling by `2^-48`. -/
theorem rounded_encloses (x : Endpoints) (upper_room : I128.min < (endpoint x 1).val)
    {z : ℝ} (lo : (endpoint x 0).val ≤ z) (hi : z ≤ (endpoint x 1).val) :
    ∃ out, kernel.rounded x = ok out ∧
      (endpoint out 0).val ≤ z / (2 : ℝ) ^ 48 ∧ z / (2 : ℝ) ^ 48 ≤ (endpoint out 1).val := by
  obtain ⟨out, called, loVal, hiVal⟩ := rounded_returns x upper_room
  refine ⟨out, called, ?_⟩
  simpa only [Int.cast_pow, Int.cast_ofNat] using
    div_enclosure (d := (2 : Int) ^ 48) (by decide) loVal hiVal lo hi



/-- Directed division by a positive word succeeds on all signed endpoints,
including the minimum word. -/
theorem divided_returns (x : Endpoints) (d : I128) (positive : 0 < d.val) :
    ∃ out, kernel.divided x d = ok out ∧
      (endpoint out 0).val = (endpoint x 0).val / d.val ∧
      (endpoint out 1).val = -((-(endpoint x 1).val) / d.val) := by
  obtain ⟨lo, loCall, loBound, loNext⟩ :=
    floor_div_total (endpoint x 0) d positive
  obtain ⟨hi, hiCall, hiPrev, hiBound⟩ :=
    ceil_div_total (endpoint x 1) d positive
  have loVal : lo.val = (endpoint x 0).val / d.val :=
    ((Int.ediv_eq_iff_of_pos positive).mpr ⟨loBound, by simpa only [add_mul, one_mul] using loNext⟩).symm
  have negQuotient : -(endpoint x 1).val / d.val = -hi.val := by
    apply (Int.ediv_eq_iff_of_pos positive).mpr
    rw [neg_mul]
    refine ⟨neg_le_neg hiBound, ?_⟩
    have bound := neg_lt_neg hiPrev
    rw [sub_mul, one_mul, neg_sub, sub_eq_add_neg, add_comm] at bound
    exact bound
  have hiVal : hi.val = -((-(endpoint x 1).val) / d.val) := by rw [negQuotient, neg_neg]
  refine ⟨Array.make 2#usize [lo, hi], ?_, loVal, hiVal⟩
  simp only [kernel.divided, endpoint_read x 0#usize 0 rfl, endpoint_read x 1#usize 1 rfl,
    loCall, hiCall, bind_tc_ok]

/-- The emitted directed quotient encloses every real quotient of an input
value by the positive denominator. -/
theorem divided_encloses (x : Endpoints) (d : I128) (positive : 0 < d.val)
    {z : ℝ} (lo : (endpoint x 0).val ≤ z) (hi : z ≤ (endpoint x 1).val) :
    ∃ out, kernel.divided x d = ok out ∧
      (endpoint out 0).val ≤ z / (d.val : ℝ) ∧ z / (d.val : ℝ) ≤ (endpoint out 1).val := by
  obtain ⟨out, called, loVal, hiVal⟩ := divided_returns x d positive
  exact ⟨out, called, div_enclosure positive loVal hiVal lo hi⟩

private theorem mul_returns (x y : I128) (fit : IScalar.inBounds .I128 (x.val * y.val)) :
    ∃ out, (x * y) = ok out ∧ out.val = x.val * y.val := by
  change ∃ out, IScalar.tryMk .I128 (x.val * y.val) = ok out ∧ out.val = x.val * y.val
  have bounds := IScalar.tryMk_eq .I128 (x.val * y.val)
  cases product : IScalar.tryMk .I128 (x.val * y.val) with
  | ok out =>
    rw [product] at bounds
    exact ⟨out, rfl, bounds.1⟩
  | fail _ =>
    rw [product] at bounds
    exact (bounds fit).elim
  | div =>
    rw [product] at bounds
    exact bounds.elim

private theorem mul_overflows (x y : I128) (outside : ¬ IScalar.inBounds .I128 (x.val * y.val)) :
    (x * y) = fail .integerOverflow := by
  change IScalar.tryMk .I128 (x.val * y.val) = _
  unfold IScalar.tryMk
  cases product : IScalar.tryMkOpt .I128 (x.val * y.val) with
  | none => rfl
  | some out =>
    have bounds := IScalar.tryMkOpt_eq .I128 (x.val * y.val)
    rw [product] at bounds
    exact (outside bounds.2).elim

/-- Multiplication by a signed word uses the two exact endpoint products.
A negative multiplier reverses their roles. -/
theorem scaled_returns (x : Endpoints) (y : I128)
    (loFit : IScalar.inBounds .I128 ((endpoint x 0).val * y.val))
    (hiFit : IScalar.inBounds .I128 ((endpoint x 1).val * y.val)) :
    ∃ out, kernel.scaled x y = ok out ∧
      (endpoint out 0).val = (if y.val < 0 then (endpoint x 1).val else (endpoint x 0).val) * y.val ∧
      (endpoint out 1).val = (if y.val < 0 then (endpoint x 0).val else (endpoint x 1).val) * y.val := by
  obtain ⟨lo, loCall, loVal⟩ := mul_returns (endpoint x 0) y loFit
  obtain ⟨hi, hiCall, hiVal⟩ := mul_returns (endpoint x 1) y hiFit
  have sign : y < 0#i128 ↔ y.val < 0 := by rfl
  by_cases negative : y.val < 0
  · refine ⟨Array.make 2#usize [hi, lo], ?_, ?_, ?_⟩
    · simp only [kernel.scaled, endpoint_read x 0#usize 0 rfl, endpoint_read x 1#usize 1 rfl,
        loCall, hiCall, bind_tc_ok, if_pos (sign.mpr negative)]
    · rw [if_pos negative]
      exact hiVal
    · rw [if_pos negative]
      exact loVal
  · refine ⟨Array.make 2#usize [lo, hi], ?_, ?_, ?_⟩
    · simp only [kernel.scaled, endpoint_read x 0#usize 0 rfl, endpoint_read x 1#usize 1 rfl,
        loCall, hiCall, bind_tc_ok, if_neg (mt sign.mp negative)]
    · rw [if_neg negative]
      exact loVal
    · rw [if_neg negative]
      exact hiVal

/-- The emitted scaler returns the source arithmetic overflow when either
endpoint product lies outside the signed word range. -/
theorem scaled_overflows (x : Endpoints) (y : I128)
    (outside : ¬ (IScalar.inBounds .I128 ((endpoint x 0).val * y.val) ∧
      IScalar.inBounds .I128 ((endpoint x 1).val * y.val))) :
    kernel.scaled x y = fail .integerOverflow := by
  by_cases loFit : IScalar.inBounds .I128 ((endpoint x 0).val * y.val)
  · obtain ⟨lo, loCall, _⟩ := mul_returns (endpoint x 0) y loFit
    have hiCall := mul_overflows (endpoint x 1) y (fun hiFit => outside ⟨loFit, hiFit⟩)
    simp only [kernel.scaled, endpoint_read x 0#usize 0 rfl, endpoint_read x 1#usize 1 rfl,
      loCall, hiCall, bind_tc_ok, bind_tc_fail]
  · have loCall := mul_overflows (endpoint x 0) y loFit
    simp only [kernel.scaled, endpoint_read x 0#usize 0 rfl, loCall, bind_tc_ok, bind_tc_fail]

/-- Multiplying an enclosed real value by the signed multiplier preserves
enclosure, with both endpoint products in the signed word range. -/
theorem scaled_encloses (x : Endpoints) (y : I128)
    (loFit : IScalar.inBounds .I128 ((endpoint x 0).val * y.val))
    (hiFit : IScalar.inBounds .I128 ((endpoint x 1).val * y.val))
    {z : ℝ} (lo : (endpoint x 0).val ≤ z) (hi : z ≤ (endpoint x 1).val) :
    ∃ out, kernel.scaled x y = ok out ∧
      (endpoint out 0).val ≤ z * (y.val : ℝ) ∧ z * (y.val : ℝ) ≤ (endpoint out 1).val := by
  obtain ⟨out, called, loVal, hiVal⟩ := scaled_returns x y loFit hiFit
  refine ⟨out, called, ?_⟩
  by_cases negative : y.val < 0
  · rw [if_pos negative] at loVal hiVal
    have sign : (y.val : ℝ) ≤ 0 := by exact_mod_cast negative.le
    have loReal : ((endpoint out 0).val : ℝ) = (endpoint x 1).val * (y.val : ℝ) := by exact_mod_cast loVal
    have hiReal : ((endpoint out 1).val : ℝ) = (endpoint x 0).val * (y.val : ℝ) := by exact_mod_cast hiVal
    rw [loReal, hiReal]
    exact ⟨mul_le_mul_of_nonpos_right hi sign, mul_le_mul_of_nonpos_right lo sign⟩
  · rw [if_neg negative] at loVal hiVal
    have sign : (0 : ℝ) ≤ (y.val : ℝ) := by exact_mod_cast not_lt.mp negative
    have loReal : ((endpoint out 0).val : ℝ) = (endpoint x 0).val * (y.val : ℝ) := by exact_mod_cast loVal
    have hiReal : ((endpoint out 1).val : ℝ) = (endpoint x 1).val * (y.val : ℝ) := by exact_mod_cast hiVal
    rw [loReal, hiReal]
    exact ⟨mul_le_mul_of_nonneg_right lo sign, mul_le_mul_of_nonneg_right hi sign⟩

private theorem root_floor_eq : kernel.root_floor =
    NavierStokes3RowRootCapture.cartesian.stokes3.certificate.observation.row.kernel.root_floor := rfl

/-- The emitted ceiling root succeeds on its full documented domain and
brackets the radicand. The inequalities force a zero return on zero input. -/
theorem root_ceil_returns (x : I128) (nonneg : 0 ≤ x.val) (fit : x.val < (2 : Int) ^ 126) :
    ∃ out, kernel.root_ceil x = ok out ∧ 0 ≤ out.val ∧
      x.val ≤ out.val ^ 2 ∧ (0 < out.val → (out.val - 1) ^ 2 < x.val) ∧
      out.val ≤ (2 : Int) ^ 63 := by
  obtain ⟨root, rootCall, rootNonneg, squareLe, next⟩ :=
    Navier.Stokes3RowRootCapture.root_floor_returns x nonneg fit
  have rootBound : root.val < (2 : Int) ^ 63 := by
    apply (lt_of_not_ge fun tooBig => ?_)
    have squareBound := pow_le_pow_left₀ (by decide : (0 : Int) ≤ 2 ^ 63) tooBig 2
    norm_num at fit squareBound
    omega
  obtain ⟨square, squareCall, squareVal⟩ := spec_imp_exists (I128.mul_spec (x := root) (y := root)
    (by rw [I128.min_eq, ← pow_two]; have := sq_nonneg root.val; omega)
    (by rw [I128.max_eq, ← pow_two]; norm_num at fit; omega))
  rw [← pow_two] at squareVal
  have test : square < x ↔ root.val ^ 2 < x.val := by
    change square.val < x.val ↔ _
    rw [squareVal]
  by_cases strict : root.val ^ 2 < x.val
  · obtain ⟨out, outCall, outVal⟩ := spec_imp_exists (I128.add_spec (x := root) (y := 1#i128)
      (by rw [I128.min_eq]; change _ ≤ root.val + 1; omega)
      (by rw [I128.max_eq]; change root.val + 1 ≤ _; norm_num at rootBound; omega))
    change out.val = root.val + 1 at outVal
    refine ⟨out, ?_, by omega, by rw [outVal]; exact next.le, ?_, by norm_num at rootBound ⊢; omega⟩
    · simp only [kernel.root_ceil, root_floor_eq, rootCall, squareCall, bind_tc_ok, if_pos (test.mpr strict), outCall]
    · intro _
      simpa only [outVal, add_sub_cancel_right] using strict
  · have exactSquare : root.val ^ 2 = x.val := le_antisymm squareLe (not_lt.mp strict)
    refine ⟨root, ?_, rootNonneg, exactSquare.ge, ?_, rootBound.le⟩
    · simp only [kernel.root_ceil, root_floor_eq, rootCall, squareCall, bind_tc_ok, if_neg (test.not.mpr strict)]
    · intro positive
      rw [← exactSquare]
      exact (sq_lt_sq₀ (by omega : 0 ≤ root.val - 1) rootNonneg).2 (by omega)

end Navier.Stokes3RowIntervalCapture

/-- info: 'Navier.Stokes3RowIntervalCapture.ceil_shift_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3RowIntervalCapture.ceil_shift_returns

/-- info: 'Navier.Stokes3RowIntervalCapture.rounded_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3RowIntervalCapture.rounded_returns

/-- info: 'Navier.Stokes3RowIntervalCapture.rounded_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3RowIntervalCapture.rounded_encloses

/-- info: 'Navier.Stokes3RowIntervalCapture.divided_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3RowIntervalCapture.divided_returns

/-- info: 'Navier.Stokes3RowIntervalCapture.divided_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3RowIntervalCapture.divided_encloses

/-- info: 'Navier.Stokes3RowIntervalCapture.scaled_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3RowIntervalCapture.scaled_returns

/-- info: 'Navier.Stokes3RowIntervalCapture.scaled_overflows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3RowIntervalCapture.scaled_overflows

/-- info: 'Navier.Stokes3RowIntervalCapture.scaled_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3RowIntervalCapture.scaled_encloses

/-- info: 'Navier.Stokes3RowIntervalCapture.root_ceil_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3RowIntervalCapture.root_ceil_returns
