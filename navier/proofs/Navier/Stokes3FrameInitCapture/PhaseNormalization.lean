import Navier.Stokes3FrameInitCapture.Funs
import Navier.Semantics.FreeSurfacePhaseTaylor

/-! Total native normalization and a separate real containment contract. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation

namespace Navier.Stokes3FrameInitCapture.PhaseNormalization

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Interval := free_surface.phase.Q48Interval
abbrev Words := Array I128 2#usize

def scale : Int := 2^48
def root : Int := 398065729532860

def endpoint (words : Words) (i : Fin 2) : I128 :=
  words.val[i.val]'(by rw [words.length_eq]; exact i.isLt)

def Contains (words : Words) (value : ℝ) : Prop :=
  (endpoint words 0).val / (scale : ℝ) ≤ value ∧ value ≤ (endpoint words 1).val / (scale : ℝ)

def Bounded (words : Words) : Prop := ∀ i : Fin 2, |(endpoint words i).val| ≤ scale

def denominator (n : Int) (upper : Bool) : Int :=
  if decide (0 ≤ n) = upper then root else root + 1

def directed (n : Int) (upper : Bool) : Int :=
  if upper then - (-(n * scale) / denominator n true) else n * scale / denominator n false

def lowerValue (input : Interval) : Int := max (directed input.lower.val false - 1) (-scale)
def upperValue (input : Interval) : Int := min (directed input.upper.val true + 1) scale

namespace Internal

private theorem zero_value : (0#i128).val = 0 := rfl

theorem one_call : row.kernel.ONE = ok 281474976710656#i128 := by
  obtain ⟨out, called, meaning⟩ := spec_imp_exists
    (IScalar.ShiftLeft_spec 1#i128 48#u32 (by decide))
  have value : out.val = 281474976710656 := by
    have result := meaning.1
    norm_num [Int.shiftLeft_eq, IScalarTy.I128_numBits_eq] at result
    exact result
  have same : out = 281474976710656#i128 := IScalar.eq_of_val_eq value
  unfold row.kernel.ONE row.kernel.FRACTION
  simpa only [same] using called

theorem max_returns (a b : I128) : ∃ out,
    NavierStokes3ViscosityProducerCapture.core.cmp.Ord.max.default Aeneas.Std.core.cmp.OrdI128 a b = ok out ∧ out.val = max a.val b.val := by
  unfold NavierStokes3ViscosityProducerCapture.core.cmp.Ord.max.default
  simp only [Aeneas.Std.core.cmp.impls.PartialOrdI128.lt, liftFun2, bind_tc_ok]
  by_cases smaller : b.val < a.val
  · refine ⟨a, ?_, by omega⟩
    simp only [smaller, decide_true, reduceIte]
  · refine ⟨b, ?_, by omega⟩
    simp only [smaller, decide_false, Bool.false_eq_true, reduceIte]

theorem min_returns (a b : I128) : ∃ out,
    Aeneas.Std.core.cmp.Ord.min.trait_default Aeneas.Std.core.cmp.OrdI128 a b = ok out ∧ out.val = min a.val b.val := by
  unfold Aeneas.Std.core.cmp.Ord.min.trait_default Aeneas.Std.core.cmp.Ord.min.default
    Aeneas.Std.core.cmp.Ord.min_body
  simp only [Aeneas.Std.core.cmp.impls.PartialOrdI128.lt, liftFun2, bind_tc_ok]
  by_cases smaller : a.val < b.val
  · refine ⟨a, ?_, by omega⟩
    simp only [smaller, decide_true, reduceIte]
  · refine ⟨b, ?_, by omega⟩
    simp only [smaller, decide_false, Bool.false_eq_true, reduceIte]

theorem floor_returns (x d : I128) (positive : 0 < d.val) :
    ∃ out, row.kernel.floor_div x d = ok out ∧ out.val = x.val / d.val := by
  obtain ⟨q, quotientCall, quotientValue⟩ := spec_imp_exists
    (I128.div_spec (x := x) (y := d) positive.ne' (by omega))
  obtain ⟨r, remainderCall, remainderValue⟩ := spec_imp_exists (I128.rem_spec x positive.ne')
  have identity : q.val * d.val + r.val = x.val := by
    rw [quotientValue, remainderValue]
    exact Int.tdiv_mul_add_tmod _ _
  by_cases negative : r.val < 0
  · have xNegative : x.val < 0 := by
      by_contra notNegative
      have nonnegative := Int.tmod_nonneg d.val (show 0 ≤ x.val by omega)
      rw [← remainderValue] at nonnegative
      omega
    have qNonpositive : q.val ≤ 0 := by
      rw [quotientValue]
      simpa only [Int.zero_tdiv] using Int.tdiv_le_tdiv positive xNegative.le
    have product : q.val * d.val ≤ q.val := by
      nlinarith
    have xMinimum : I128.min ≤ x.val := by scalar_tac
    have qMaximum : q.val ≤ I128.max := by scalar_tac
    obtain ⟨out, correction, value⟩ := spec_imp_exists (I128.sub_spec (x := q) (y := 1#i128)
      (by change I128.min ≤ q.val - 1; omega)
      (by change q.val - 1 ≤ I128.max; omega))
    have output : out.val = q.val - 1 := by simpa using value
    have remainderLower : -d.val < r.val := by
      rw [remainderValue]
      exact Int.lt_tmod_of_pos _ positive
    have branch : r < 0#i128 := by simpa only [IScalar.lt_equiv, zero_value] using negative
    refine ⟨out, by simp only [row.kernel.floor_div, quotientCall, remainderCall, bind_tc_ok,
      if_pos branch, correction], ?_⟩
    symm
    apply (Int.ediv_eq_iff_of_pos positive).2
    rw [output]
    constructor <;> nlinarith
  · have remainderUpper : r.val < d.val := by
      rw [remainderValue]
      exact Int.tmod_lt_of_pos _ positive
    have branch : ¬ r < 0#i128 := by simpa only [IScalar.lt_equiv, zero_value] using negative
    refine ⟨q, by simp only [row.kernel.floor_div, quotientCall, remainderCall, bind_tc_ok, if_neg branch], ?_⟩
    symm
    apply (Int.ediv_eq_iff_of_pos positive).2
    constructor <;> nlinarith

theorem ceil_returns (x d : I128) (positive : 0 < d.val) :
    ∃ out, row.kernel.ceil_div x d = ok out ∧ out.val = - (-x.val / d.val) := by
  obtain ⟨q, quotientCall, quotientValue⟩ := spec_imp_exists
    (I128.div_spec (x := x) (y := d) positive.ne' (by omega))
  obtain ⟨r, remainderCall, remainderValue⟩ := spec_imp_exists (I128.rem_spec x positive.ne')
  have identity : q.val * d.val + r.val = x.val := by
    rw [quotientValue, remainderValue]
    exact Int.tdiv_mul_add_tmod _ _
  by_cases remainderPositive : 0 < r.val
  · have xPositive : 0 < x.val := by
      by_contra notPositive
      have nonnegative := Int.tmod_nonneg d.val (show 0 ≤ -x.val by omega)
      rw [Int.neg_tmod, ← remainderValue] at nonnegative
      omega
    have qNonnegative : 0 ≤ q.val := by
      rw [quotientValue]
      exact Int.tdiv_nonneg xPositive.le positive.le
    have product : q.val ≤ q.val * d.val := by nlinarith
    have qMinimum : I128.min ≤ q.val := by scalar_tac
    have xMaximum : x.val ≤ I128.max := by scalar_tac
    obtain ⟨out, correction, value⟩ := spec_imp_exists (I128.add_spec (x := q) (y := 1#i128)
      (by change I128.min ≤ q.val + 1; omega)
      (by change q.val + 1 ≤ I128.max; omega))
    have output : out.val = q.val + 1 := by simpa using value
    have remainderUpper : r.val < d.val := by
      rw [remainderValue]
      exact Int.tmod_lt_of_pos _ positive
    have branch : 0#i128 < r := by simpa only [IScalar.lt_equiv, zero_value] using remainderPositive
    refine ⟨out, by simp only [row.kernel.ceil_div, quotientCall, remainderCall, bind_tc_ok,
      if_pos branch, correction], ?_⟩
    have divided : -x.val / d.val = -out.val := by
      apply (Int.ediv_eq_iff_of_pos positive).2
      rw [output]
      constructor <;> nlinarith
    omega
  · have remainderLower : -d.val < r.val := by
      rw [remainderValue]
      exact Int.lt_tmod_of_pos _ positive
    have branch : ¬ 0#i128 < r := by simpa only [IScalar.lt_equiv, zero_value] using remainderPositive
    refine ⟨q, by simp only [row.kernel.ceil_div, quotientCall, remainderCall, bind_tc_ok, if_neg branch], ?_⟩
    have divided : -x.val / d.val = -q.val := by
      apply (Int.ediv_eq_iff_of_pos positive).2
      constructor <;> nlinarith
    omega

theorem add_call (a b out : I128) (value : out.val = a.val + b.val) : a + b = ok out := by
  obtain ⟨actual, called, meaning⟩ := spec_imp_exists (I128.add_spec (x := a) (y := b)
    (by rw [← value]; scalar_tac) (by rw [← value]; scalar_tac))
  have same : actual = out := IScalar.eq_of_val_eq (meaning.trans value.symm)
  simpa only [same] using called

theorem division_abs (n d : Int) : |n / d| ≤ |n| := by
  have bound := Int.ofNat_le.2 (Int.natAbs_ediv_le_natAbs n d)
  simpa only [Int.natCast_natAbs] using bound

theorem divide_returns (n : I64) (upper : Bool) : ∃ out,
    row.normalized.closure.Insts.CoreOpsFunctionFnPairI128BoolI128.call ()
      (core.convert.num.FromI128I64.from n, upper) = ok out ∧
    out.val = directed n.val upper ∧ |out.val| ≤ 2^111 := by
  let wide := core.convert.num.FromI128I64.from n
  let d : I128 := if decide (0 ≤ n.val) = upper then 398065729532860#i128 else 398065729532861#i128
  have wideValue : wide.val = n.val := core.convert.num.FromI128I64.from_val_eq n
  have plus : row.ROOT_LO + 1#i128 = ok 398065729532861#i128 := by
    apply add_call
    norm_num [row.ROOT_LO]
  have dValue : d.val = denominator n.val upper := by
    unfold d denominator
    split <;> norm_num [root]
  have positive : 0 < d.val := by
    rw [dValue]
    unfold denominator
    split <;> norm_num [root]
  have denCall : (if (wide >= 0#i128) = upper then ok row.ROOT_LO else row.ROOT_LO + 1#i128) = ok d := by
    have comparison : (wide >= 0#i128) ↔ 0 ≤ n.val := by
      simp only [IScalar.le_equiv, wideValue, zero_value]
    cases upper <;> by_cases nonnegative : 0 ≤ n.val <;>
      simp [comparison, nonnegative, d]
    all_goals first | exact plus | (unfold row.ROOT_LO; rfl)
  have nMinimum : -(2 : Int)^63 ≤ n.val := by scalar_tac
  have nMaximum : n.val < (2 : Int)^63 := by scalar_tac
  obtain ⟨product, productCall, productValue⟩ := spec_imp_exists
    (I128.mul_spec (x := wide) (y := 281474976710656#i128)
      (by rw [wideValue]; scalar_tac) (by rw [wideValue]; scalar_tac))
  have productMeaning : product.val = n.val * scale := by simpa [wideValue, scale] using productValue
  have productBound : |product.val| ≤ (2 : Int)^111 := by
    rw [productMeaning, abs_le]
    norm_num [scale] at nMinimum nMaximum ⊢
    constructor <;> omega
  cases upper with
  | false =>
    obtain ⟨out, called, value⟩ := floor_returns product d positive
    refine ⟨out, ?_, ?_, ?_⟩
    · change (do
        let den ← if (wide >= 0#i128) = false then ok row.ROOT_LO else row.ROOT_LO + 1#i128
        let one ← row.kernel.ONE
        let x ← wide * one
        row.kernel.floor_div x den) = ok out
      rw [denCall, bind_tc_ok, one_call, bind_tc_ok, productCall, bind_tc_ok, called]
    · simpa only [directed, Bool.false_eq_true, reduceIte, productMeaning, dValue] using value
    · rw [value]
      exact (division_abs _ _).trans productBound
  | true =>
    obtain ⟨out, called, value⟩ := ceil_returns product d positive
    refine ⟨out, ?_, ?_, ?_⟩
    · change (do
        let den ← if (wide >= 0#i128) = true then ok row.ROOT_LO else row.ROOT_LO + 1#i128
        let one ← row.kernel.ONE
        let x ← wide * one
        row.kernel.ceil_div x den) = ok out
      rw [denCall, bind_tc_ok, one_call, bind_tc_ok, productCall, bind_tc_ok, called]
    · simpa only [directed, reduceIte, productMeaning, dValue] using value
    · rw [value, abs_neg]
      exact (division_abs _ _).trans (by simpa only [abs_neg] using productBound)

end Internal

theorem normalized_returns (input : Interval) : ∃ out,
    row.normalized input = ok out ∧ (endpoint out 0).val = lowerValue input ∧
      (endpoint out 1).val = upperValue input := by
  obtain ⟨lo, loCall, loValue, loBound⟩ := Internal.divide_returns input.lower false
  obtain ⟨hi, hiCall, hiValue, hiBound⟩ := Internal.divide_returns input.upper true
  obtain ⟨lower, lowerCall, lowerValueExact⟩ := spec_imp_exists
    (I128.sub_spec (x := lo) (y := 1#i128)
      (by have := (abs_le.mp loBound).1; scalar_tac)
      (by have := (abs_le.mp loBound).2; scalar_tac))
  obtain ⟨upper, upperCall, upperValueExact⟩ := spec_imp_exists
    (I128.add_spec (x := hi) (y := 1#i128)
      (by have := (abs_le.mp hiBound).1; scalar_tac)
      (by have := (abs_le.mp hiBound).2; scalar_tac))
  obtain ⟨negative, negativeCall, negativeValue⟩ := spec_imp_exists
    (IScalar.neg_step 281474976710656#i128 (by scalar_tac))
  change -.281474976710656#i128 = ok negative at negativeCall
  obtain ⟨left, leftCall, leftValue⟩ := Internal.max_returns lower negative
  obtain ⟨right, rightCall, rightValue⟩ := Internal.min_returns upper 281474976710656#i128
  refine ⟨Array.make 2#usize [left, right], ?_, ?_, ?_⟩
  · simp only [row.normalized, free_surface.phase.Q48Interval.lower_q48,
      free_surface.phase.Q48Interval.upper_q48, lift, bind_tc_ok,
      loCall, hiCall, lowerCall, upperCall, Internal.one_call, negativeCall, leftCall, rightCall]
  · change left.val = _
    rw [leftValue, lowerValueExact, loValue, negativeValue]
    rfl
  · change right.val = _
    rw [rightValue, upperValueExact, hiValue]
    rfl

theorem normalized_successful (input : Interval) (out : Words) (called : row.normalized input = ok out) :
    (endpoint out 0).val = lowerValue input ∧ (endpoint out 1).val = upperValue input := by
  obtain ⟨actual, actualCall, lower, upper⟩ := normalized_returns input
  have same : actual = out := Result.ok.inj (actualCall.symm.trans called)
  simpa only [same] using And.intro lower upper


private theorem scale_positive : (0 : ℝ) < scale := by norm_num [scale]

private theorem root_bracket : (root : ℝ) < (scale : ℝ) * Real.sqrt 2 ∧
    (scale : ℝ) * Real.sqrt 2 < (root : ℝ) + 1 := by
  obtain ⟨lower, upper⟩ := Navier.Semantics.FreeSurfacePhaseTaylor.sqrt_two_q48_bounds
  norm_num [Navier.Semantics.FreeSurfacePhaseTaylor.scale, scale, root] at lower upper ⊢
  constructor <;> linarith

private theorem floor_le_real (n d : Int) (positive : 0 < d) :
    ((n / d : Int) : ℝ) ≤ (n : ℝ) / d := by
  apply (le_div_iff₀ (show (0 : ℝ) < d by exact_mod_cast positive)).2
  exact_mod_cast Int.ediv_mul_le n positive.ne'

private theorem real_le_ceil (n d : Int) (positive : 0 < d) :
    (n : ℝ) / d ≤ ((-(-n / d) : Int) : ℝ) := by
  have negative := floor_le_real (-n) d positive
  push_cast at negative ⊢
  rw [neg_div] at negative
  linarith

private theorem denominator_positive (n : Int) (upper : Bool) : 0 < denominator n upper := by
  unfold denominator
  split <;> norm_num [root]

private theorem directed_lower (n : Int) :
    (directed n false : ℝ) / scale ≤ (n : ℝ) / ((scale : ℝ) * Real.sqrt 2) := by
  have rounded : (directed n false : ℝ) / scale ≤ (n : ℝ) / denominator n false := by
    apply (div_le_iff₀ scale_positive).2
    have bound := floor_le_real (n * scale) (denominator n false) (denominator_positive n false)
    change ((n * scale / denominator n false : Int) : ℝ) ≤ _
    convert bound using 1
    push_cast
    ring
  have rootPositive : (0 : ℝ) < root := by norm_num [root]
  have exactPositive : (0 : ℝ) < (scale : ℝ) * Real.sqrt 2 := rootPositive.trans root_bracket.1
  by_cases nonnegative : 0 ≤ n
  · have nNonnegative : (0 : ℝ) ≤ n := by exact_mod_cast nonnegative
    have den : denominator n false = root + 1 := by simp [denominator, nonnegative]
    rw [den, Int.cast_add, Int.cast_one] at rounded
    exact rounded.trans (div_le_div_of_nonneg_left nNonnegative exactPositive root_bracket.2.le)
  · have nNegative : (n : ℝ) ≤ 0 := by exact_mod_cast (show n ≤ 0 by omega)
    have den : denominator n false = root := by simp [denominator, nonnegative]
    rw [den] at rounded
    have compared := div_le_div_of_nonneg_left (neg_nonneg.mpr nNegative) rootPositive root_bracket.1.le
    have ratio : (n : ℝ) / root ≤ (n : ℝ) / ((scale : ℝ) * Real.sqrt 2) := by
      simpa only [neg_div, neg_neg] using neg_le_neg compared
    exact rounded.trans ratio

private theorem directed_upper (n : Int) :
    (n : ℝ) / ((scale : ℝ) * Real.sqrt 2) ≤ (directed n true : ℝ) / scale := by
  have rounded : (n : ℝ) / denominator n true ≤ (directed n true : ℝ) / scale := by
    apply (le_div_iff₀ scale_positive).2
    have bound := real_le_ceil (n * scale) (denominator n true) (denominator_positive n true)
    change _ ≤ ((-( -(n * scale) / denominator n true) : Int) : ℝ)
    convert bound using 1
    push_cast
    ring
  have rootPositive : (0 : ℝ) < root := by norm_num [root]
  have exactPositive : (0 : ℝ) < (scale : ℝ) * Real.sqrt 2 := rootPositive.trans root_bracket.1
  by_cases nonnegative : 0 ≤ n
  · have nNonnegative : (0 : ℝ) ≤ n := by exact_mod_cast nonnegative
    have den : denominator n true = root := by simp [denominator, nonnegative]
    rw [den] at rounded
    exact (div_le_div_of_nonneg_left nNonnegative rootPositive root_bracket.1.le).trans rounded
  · have nNegative : (n : ℝ) ≤ 0 := by exact_mod_cast (show n ≤ 0 by omega)
    have den : denominator n true = root + 1 := by simp [denominator, nonnegative]
    rw [den, Int.cast_add, Int.cast_one] at rounded
    have compared := div_le_div_of_nonneg_left (neg_nonneg.mpr nNegative) exactPositive root_bracket.2.le
    have ratio : (n : ℝ) / ((scale : ℝ) * Real.sqrt 2) ≤ (n : ℝ) / ((root : ℝ) + 1) := by
      simpa only [neg_div, neg_neg] using neg_le_neg compared
    exact ratio.trans rounded

theorem normalized_encloses (input : Interval) (base target : ℝ)
    (lower : (input.lower.val : ℝ) / scale ≤ Real.sqrt 2 * base)
    (upper : Real.sqrt 2 * base ≤ (input.upper.val : ℝ) / scale)
    (targetUnit : |target| ≤ 1) (near : |target - base| ≤ 1 / (scale : ℝ)) :
    ∃ out, row.normalized input = ok out ∧ Contains out target ∧ Bounded out := by
  obtain ⟨out, called, low, high⟩ := normalized_returns input
  have rootPositive : (0 : ℝ) < (scale : ℝ) * Real.sqrt 2 :=
    mul_pos scale_positive (Real.sqrt_pos.2 (by norm_num))
  have baseLower : (input.lower.val : ℝ) / ((scale : ℝ) * Real.sqrt 2) ≤ base := by
    apply (div_le_iff₀ rootPositive).2
    convert (div_le_iff₀ scale_positive).1 lower using 1
    ring
  have baseUpper : base ≤ (input.upper.val : ℝ) / ((scale : ℝ) * Real.sqrt 2) := by
    apply (le_div_iff₀ rootPositive).2
    convert (le_div_iff₀ scale_positive).1 upper using 1
    ring
  have lowRounded := (directed_lower input.lower.val).trans baseLower
  have highRounded := baseUpper.trans (directed_upper input.upper.val)
  obtain ⟨targetLower, targetUpper⟩ := abs_le.mp targetUnit
  obtain ⟨differenceLower, differenceUpper⟩ := abs_le.mp near
  have lowPadded : ((directed input.lower.val false : ℝ) - 1) / scale ≤ target := by
    rw [sub_div]
    linarith
  have highPadded : target ≤ ((directed input.upper.val true : ℝ) + 1) / scale := by
    rw [add_div]
    linarith
  have contained : Contains out target := by
    constructor
    · apply (div_le_iff₀ scale_positive).2
      rw [low]
      simp only [lowerValue, Int.cast_max, Int.cast_sub, Int.cast_one, Int.cast_neg]
      apply max_le ((div_le_iff₀ scale_positive).1 lowPadded)
      simpa only [neg_one_mul] using mul_le_mul_of_nonneg_right targetLower scale_positive.le
    · apply (le_div_iff₀ scale_positive).2
      rw [high]
      simp only [upperValue, Int.cast_min, Int.cast_add, Int.cast_one]
      apply le_min ((le_div_iff₀ scale_positive).1 highPadded)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right targetUpper scale_positive.le
  have lowLower : -scale ≤ (endpoint out 0).val := by rw [low]; exact le_max_right _ _
  have highUpper : (endpoint out 1).val ≤ scale := by rw [high]; exact min_le_right _ _
  have lowUpper : (endpoint out 0).val ≤ scale := by
    have bound := (div_le_iff₀ scale_positive).1 (contained.1.trans targetUpper)
    simpa only [one_mul] using (show (endpoint out 0).val ≤ scale by exact_mod_cast bound)
  have highLower : -scale ≤ (endpoint out 1).val := by
    have bound := (le_div_iff₀ scale_positive).1 (targetLower.trans contained.2)
    norm_num only [neg_one_mul] at bound
    exact_mod_cast bound
  refine ⟨out, called, contained, ?_⟩
  intro i
  fin_cases i
  · exact abs_le.mpr ⟨lowLower, lowUpper⟩
  · exact abs_le.mpr ⟨highLower, highUpper⟩

theorem normalized_encloses_successful (input : Interval) (out : Words) (base target : ℝ)
    (called : row.normalized input = ok out)
    (lower : (input.lower.val : ℝ) / scale ≤ Real.sqrt 2 * base)
    (upper : Real.sqrt 2 * base ≤ (input.upper.val : ℝ) / scale)
    (targetUnit : |target| ≤ 1) (near : |target - base| ≤ 1 / (scale : ℝ)) :
    Contains out target ∧ Bounded out := by
  obtain ⟨actual, actualCall, contained, bounded⟩ := normalized_encloses input base target lower upper targetUnit near
  have same : actual = out := Result.ok.inj (actualCall.symm.trans called)
  simpa only [same] using And.intro contained bounded

end Navier.Stokes3FrameInitCapture.PhaseNormalization

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseNormalization.Internal.one_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseNormalization.Internal.one_call

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseNormalization.Internal.max_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseNormalization.Internal.max_returns

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseNormalization.Internal.min_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseNormalization.Internal.min_returns

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseNormalization.Internal.floor_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseNormalization.Internal.floor_returns

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseNormalization.Internal.ceil_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseNormalization.Internal.ceil_returns

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseNormalization.Internal.add_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseNormalization.Internal.add_call

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseNormalization.Internal.division_abs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseNormalization.Internal.division_abs

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseNormalization.Internal.divide_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseNormalization.Internal.divide_returns

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseNormalization.normalized_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseNormalization.normalized_returns

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseNormalization.normalized_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseNormalization.normalized_successful

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseNormalization.normalized_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseNormalization.normalized_encloses

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseNormalization.normalized_encloses_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseNormalization.normalized_encloses_successful
