import Navier.Stokes3FrameInitCapture.PhaseNormalization
import Navier.Stokes3ViscosityProducerCapture.Narrow

/-! Bounded execution of the source product, rounding, narrowing and conjugation. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation

namespace Navier.Stokes3FrameInitCapture.FrameValuesArithmetic

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Words := PhaseNormalization.Words
abbrev NarrowWords := Array I64 2#usize
abbrev endpoint := PhaseNormalization.endpoint
abbrev scale := PhaseNormalization.scale

def valueCap : Int := 2^56
def productCap : Int := 2^104

def Absolute (words : Words) (bound : Int) : Prop := ∀ i : Fin 2, |(endpoint words i).val| ≤ bound

def narrowEndpoint (words : NarrowWords) (i : Fin 2) : I64 :=
  words.val[i.val]'(by rw [words.length_eq]; exact i.isLt)

def NarrowContains (words : NarrowWords) (value : ℝ) : Prop :=
  (narrowEndpoint words 0).val / (scale : ℝ) ≤ value ∧
    value ≤ (narrowEndpoint words 1).val / (scale : ℝ)

def NarrowAbsolute (words : NarrowWords) : Prop :=
  ∀ i : Fin 2, |(narrowEndpoint words i).val| ≤ valueCap

def lowerProduct (x y : Words) : Int :=
  min (min ((endpoint x 0).val * (endpoint y 0).val) ((endpoint x 0).val * (endpoint y 1).val))
    (min ((endpoint x 1).val * (endpoint y 0).val) ((endpoint x 1).val * (endpoint y 1).val))

def upperProduct (x y : Words) : Int :=
  max (max ((endpoint x 0).val * (endpoint y 0).val) ((endpoint x 0).val * (endpoint y 1).val))
    (max ((endpoint x 1).val * (endpoint y 0).val) ((endpoint x 1).val * (endpoint y 1).val))

namespace Internal

theorem read (words : Words) (i : Usize) (inside : i.val < 2) :
    Array.index_usize words i = ok (endpoint words ⟨i.val, inside⟩) := by
  have bound : i.val < words.length := by
    change i.val < words.val.length
    rw [words.length_eq]
    exact inside
  obtain ⟨out, called, meaning⟩ := spec_imp_exists (Array.index_usize_spec words i bound)
  exact called.trans (congrArg ok meaning)

theorem read_zero (words : Words) : Array.index_usize words 0#usize = ok (endpoint words 0) := read words _ (by decide)
theorem read_one (words : Words) : Array.index_usize words 1#usize = ok (endpoint words 1) := read words _ (by decide)

theorem value_call : row.kernel.VALUE = ok 72057594037927936#i128 := by
  obtain ⟨out, called, meaning⟩ := spec_imp_exists
    (IScalar.ShiftLeft_IScalar_spec 1#i128 56#i32 (by decide) (by decide))
  have value : out.val = 72057594037927936 := by
    have result := meaning.1
    norm_num [Int.shiftLeft_eq, IScalarTy.I128_numBits_eq] at result
    exact result
  have same : out = 72057594037927936#i128 := IScalar.eq_of_val_eq value
  unfold row.kernel.VALUE
  simpa only [same] using called

theorem least_returns (a b : I128) : ∃ out,
    row.kernel.least a b = ok out ∧ out.val = min a.val b.val := by
  by_cases h : a.val < b.val
  · exact ⟨a, by simp only [row.kernel.least, if_pos (show a < b by simpa only [IScalar.lt_equiv] using h)], min_eq_left h.le |>.symm⟩
  · exact ⟨b, by simp only [row.kernel.least, if_neg (show ¬ a < b by simpa only [IScalar.lt_equiv] using h)], min_eq_right (le_of_not_gt h) |>.symm⟩

theorem greatest_returns (a b : I128) : ∃ out,
    row.kernel.greatest a b = ok out ∧ out.val = max a.val b.val := by
  by_cases h : a.val > b.val
  · exact ⟨a, by simp only [row.kernel.greatest, if_pos (show a > b by simpa only [IScalar.lt_equiv] using h)], max_eq_left h.le |>.symm⟩
  · exact ⟨b, by simp only [row.kernel.greatest, if_neg (show ¬ a > b by simpa only [IScalar.lt_equiv] using h)], max_eq_right (le_of_not_gt h) |>.symm⟩

theorem multiply_returns (a b : I128) (aBound : |a.val| ≤ valueCap) (bBound : |b.val| ≤ scale) :
    ∃ out, a * b = ok out ∧ out.val = a.val * b.val ∧ |out.val| ≤ productCap := by
  have bound : |a.val * b.val| ≤ productCap := by
    rw [abs_mul]
    exact (mul_le_mul aBound bBound (abs_nonneg _) (by norm_num [valueCap])).trans_eq (by norm_num [valueCap, scale, PhaseNormalization.scale, productCap])
  have sides := abs_le.mp bound
  obtain ⟨out, called, value⟩ := spec_imp_exists (I128.mul_spec (x := a) (y := b)
    (by norm_num [productCap] at sides; scalar_tac)
    (by norm_num [productCap] at sides; scalar_tac))
  exact ⟨out, called, value, by simpa only [value] using bound⟩

theorem shift_returns (x : I128) : ∃ out,
    (x >>> row.kernel.FRACTION) = ok out ∧ out.val = x.val / scale := by
  obtain ⟨out, called, meaning⟩ := spec_imp_exists (IScalar.ShiftRight_spec x 48#u32 (by decide))
  refine ⟨out, by simpa only [row.kernel.FRACTION] using called, ?_⟩
  simpa [scale, PhaseNormalization.scale, Int.shiftRight_eq_div_pow] using meaning.1

theorem neg_returns (x : I128) (bounded : |x.val| ≤ productCap) : ∃ out,
    -.x = ok out ∧ out.val = -x.val := by
  have sides := abs_le.mp bounded
  have notMin : x ≠ IScalar.min .I128 := by
    intro same
    norm_num [productCap] at sides
    scalar_tac
  exact spec_imp_exists (IScalar.neg_step x notMin)

theorem ceil_shift_returns (x : I128) (bounded : |x.val| ≤ productCap) : ∃ out,
    row.kernel.ceil_shift x = ok out ∧ out.val = -(-x.val / scale) := by
  obtain ⟨negative, negativeCall, negativeValue⟩ := neg_returns x bounded
  obtain ⟨floor, floorCall, floorValue⟩ := shift_returns negative
  have floorBound : |floor.val| ≤ productCap := by
    rw [floorValue]
    exact (PhaseNormalization.Internal.division_abs negative.val scale).trans (by simpa [negativeValue] using bounded)
  obtain ⟨out, outCall, value⟩ := neg_returns floor floorBound
  exact ⟨out, by simp only [row.kernel.ceil_shift, negativeCall, floorCall, outCall, bind_tc_ok],
    by simpa only [floorValue, negativeValue] using value⟩

theorem quotient_bounds (number bound : Int)
    (bounded : |number| ≤ bound * scale) :
    |number / scale| ≤ bound ∧ |-(-number / scale)| ≤ bound := by
  have positive : 0 < scale := by norm_num [scale, PhaseNormalization.scale]
  have sides := abs_le.mp bounded
  constructor
  · rw [abs_le]
    constructor
    · exact (Int.le_ediv_iff_mul_le positive).2 (by nlinarith)
    · exact Int.ediv_le_of_le_mul positive (by nlinarith)
  · rw [abs_neg, abs_le]
    constructor
    · exact (Int.le_ediv_iff_mul_le positive).2 (by nlinarith)
    · exact Int.ediv_le_of_le_mul positive (by nlinarith)

theorem between_mul (a b x y lower upper : ℝ) (ax : a ≤ x) (xb : x ≤ b)
    (al : lower ≤ a*y) (bl : lower ≤ b*y) (au : a*y ≤ upper) (bu : b*y ≤ upper) :
    lower ≤ x*y ∧ x*y ≤ upper := by
  by_cases nonnegative : 0 ≤ y
  · exact ⟨al.trans (mul_le_mul_of_nonneg_right ax nonnegative),
      (mul_le_mul_of_nonneg_right xb nonnegative).trans bu⟩
  · exact ⟨bl.trans (mul_le_mul_of_nonpos_right xb (le_of_not_ge nonnegative)),
      (mul_le_mul_of_nonpos_right ax (le_of_not_ge nonnegative)).trans au⟩

theorem corners_contain (a b c d x y lower upper : ℝ) (ax : a ≤ x) (xb : x ≤ b)
    (cy : c ≤ y) (yd : y ≤ d)
    (ac : lower ≤ a*c) (ad : lower ≤ a*d) (bc : lower ≤ b*c) (bd : lower ≤ b*d)
    (ac' : a*c ≤ upper) (ad' : a*d ≤ upper) (bc' : b*c ≤ upper) (bd' : b*d ≤ upper) :
    lower ≤ x*y ∧ x*y ≤ upper := by
  have left := between_mul c d y a lower upper cy yd (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  have right := between_mul c d y b lower upper cy yd (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  exact between_mul a b x y lower upper ax xb (by nlinarith [left.1]) (by nlinarith [right.1]) (by nlinarith [left.2]) (by nlinarith [right.2])

end Internal


theorem product_returns (x y : Words) (xBound : Absolute x valueCap) (yBound : Absolute y scale) :
    ∃ out, row.kernel.product x y = ok out ∧
      (endpoint out 0).val = lowerProduct x y ∧ (endpoint out 1).val = upperProduct x y ∧
      Absolute out productCap := by
  obtain ⟨a, aCall, aValue, aBound⟩ := Internal.multiply_returns (endpoint x 0) (endpoint y 0) (xBound 0) (yBound 0)
  obtain ⟨b, bCall, bValue, bBound⟩ := Internal.multiply_returns (endpoint x 0) (endpoint y 1) (xBound 0) (yBound 1)
  obtain ⟨c, cCall, cValue, cBound⟩ := Internal.multiply_returns (endpoint x 1) (endpoint y 0) (xBound 1) (yBound 0)
  obtain ⟨d, dCall, dValue, dBound⟩ := Internal.multiply_returns (endpoint x 1) (endpoint y 1) (xBound 1) (yBound 1)
  obtain ⟨ab, abCall, abValue⟩ := Internal.least_returns a b
  obtain ⟨cd, cdCall, cdValue⟩ := Internal.least_returns c d
  obtain ⟨lo, loCall, loValue⟩ := Internal.least_returns ab cd
  obtain ⟨ab', abCall', abValue'⟩ := Internal.greatest_returns a b
  obtain ⟨cd', cdCall', cdValue'⟩ := Internal.greatest_returns c d
  obtain ⟨hi, hiCall, hiValue⟩ := Internal.greatest_returns ab' cd'
  refine ⟨Array.make 2#usize [lo, hi], ?_, ?_, ?_, ?_⟩
  · simp only [row.kernel.product, Internal.read_zero, Internal.read_one, bind_tc_ok,
      aCall, bCall, cCall, dCall, abCall, cdCall, loCall, abCall', cdCall', hiCall]
  · simpa [PhaseNormalization.endpoint, Array.make, lowerProduct, abValue, cdValue, aValue, bValue, cValue, dValue] using loValue
  · simpa [PhaseNormalization.endpoint, Array.make, upperProduct, abValue', cdValue', aValue, bValue, cValue, dValue] using hiValue
  · intro i
    have aSides := abs_le.mp aBound
    have bSides := abs_le.mp bBound
    have cSides := abs_le.mp cBound
    have dSides := abs_le.mp dBound
    fin_cases i
    · change |lo.val| ≤ productCap
      rw [loValue, abValue, cdValue, abs_le]
      omega
    · change |hi.val| ≤ productCap
      rw [hiValue, abValue', cdValue', abs_le]
      omega

theorem product_contains (x y out : Words) (a b : ℝ)
    (xContains : PhaseNormalization.Contains x a) (yContains : PhaseNormalization.Contains y b)
    (lo : (endpoint out 0).val = lowerProduct x y) (hi : (endpoint out 1).val = upperProduct x y) :
    ((endpoint out 0).val : ℝ) ≤ (scale : ℝ)^2 * (a*b) ∧
      (scale : ℝ)^2 * (a*b) ≤ ((endpoint out 1).val : ℝ) := by
  have positive : (0 : ℝ) < scale := by norm_num [scale, PhaseNormalization.scale]
  have xa := (div_le_iff₀ positive).mp xContains.1
  have ax := (le_div_iff₀ positive).mp xContains.2
  have yb := (div_le_iff₀ positive).mp yContains.1
  have by' := (le_div_iff₀ positive).mp yContains.2
  have corners := Internal.corners_contain
    ((endpoint x 0).val : ℝ) (endpoint x 1).val (endpoint y 0).val (endpoint y 1).val
    (a * scale) (b * scale) (endpoint out 0).val (endpoint out 1).val xa ax yb by'
  have lo' : ((endpoint out 0).val : ℝ) =
      min (min ((endpoint x 0).val * (endpoint y 0).val : ℝ) ((endpoint x 0).val * (endpoint y 1).val))
        (min ((endpoint x 1).val * (endpoint y 0).val : ℝ) ((endpoint x 1).val * (endpoint y 1).val)) := by
    exact_mod_cast lo
  have hi' : ((endpoint out 1).val : ℝ) =
      max (max ((endpoint x 0).val * (endpoint y 0).val : ℝ) ((endpoint x 0).val * (endpoint y 1).val))
        (max ((endpoint x 1).val * (endpoint y 0).val : ℝ) ((endpoint x 1).val * (endpoint y 1).val)) := by
    exact_mod_cast hi
  have result := corners
    (by rw [lo']; exact (min_le_left _ _).trans (min_le_left _ _))
    (by rw [lo']; exact (min_le_left _ _).trans (min_le_right _ _))
    (by rw [lo']; exact (min_le_right _ _).trans (min_le_left _ _))
    (by rw [lo']; exact (min_le_right _ _).trans (min_le_right _ _))
    (by rw [hi']; exact (le_max_left _ _).trans (le_max_left _ _))
    (by rw [hi']; exact (le_max_right _ _).trans (le_max_left _ _))
    (by rw [hi']; exact (le_max_left _ _).trans (le_max_right _ _))
    (by rw [hi']; exact (le_max_right _ _).trans (le_max_right _ _))
  have same : (a * (scale : ℝ)) * (b * scale) = (scale : ℝ)^2 * (a*b) := by ring
  rw [same] at result
  exact result

theorem rounded_returns (input : Words) (bounded : Absolute input productCap) :
    ∃ out, row.kernel.rounded input = ok out ∧
      (endpoint out 0).val = (endpoint input 0).val / scale ∧
      (endpoint out 1).val = -(-(endpoint input 1).val / scale) ∧ Absolute out valueCap := by
  obtain ⟨lo, loCall, loValue⟩ := Internal.shift_returns (endpoint input 0)
  obtain ⟨hi, hiCall, hiValue⟩ := Internal.ceil_shift_returns (endpoint input 1) (bounded 1)
  have productIdentity : productCap = valueCap * scale := by norm_num [productCap, valueCap, scale, PhaseNormalization.scale]
  have lowBound := (Internal.quotient_bounds (endpoint input 0).val valueCap (by simpa only [← productIdentity] using bounded 0)).1
  have highBound := (Internal.quotient_bounds (endpoint input 1).val valueCap (by simpa only [← productIdentity] using bounded 1)).2
  refine ⟨Array.make 2#usize [lo, hi], ?_, loValue, hiValue, ?_⟩
  · simp only [row.kernel.rounded, Internal.read_zero, Internal.read_one, bind_tc_ok, loCall, hiCall]
  · intro i
    fin_cases i
    · simpa [PhaseNormalization.endpoint, Array.make, loValue] using lowBound
    · simpa [PhaseNormalization.endpoint, Array.make, hiValue] using highBound

theorem rounded_contains (input out : Words) (value : ℝ)
    (low : (endpoint out 0).val = (endpoint input 0).val / scale)
    (high : (endpoint out 1).val = -(-(endpoint input 1).val / scale))
    (member : ((endpoint input 0).val : ℝ) ≤ (scale : ℝ)^2 * value ∧
      (scale : ℝ)^2 * value ≤ ((endpoint input 1).val : ℝ)) : PhaseNormalization.Contains out value := by
  have positive : (0 : ℝ) < scale := by norm_num [scale, PhaseNormalization.scale]
  have floorI := Int.ediv_mul_le (endpoint input 0).val (by norm_num [scale, PhaseNormalization.scale] : (scale : Int) ≠ 0)
  have ceilI := Int.ediv_mul_le (-(endpoint input 1).val) (by norm_num [scale, PhaseNormalization.scale] : (scale : Int) ≠ 0)
  have floorR : ((endpoint out 0).val : ℝ) * scale ≤ ((endpoint input 0).val : ℝ) := by
    rw [low]
    exact_mod_cast floorI
  have ceilR : ((endpoint input 1).val : ℝ) ≤ ((endpoint out 1).val : ℝ) * scale := by
    rw [high]
    push_cast
    exact_mod_cast (show (endpoint input 1).val ≤ -(-(endpoint input 1).val / scale) * scale by nlinarith [ceilI])
  constructor
  · apply (div_le_iff₀ positive).2
    nlinarith [member.1]
  · apply (le_div_iff₀ positive).2
    nlinarith [member.2]

namespace Internal

theorem narrow_returns (input : Words) (bounded : Absolute input valueCap) :
    ∃ out, row.narrow input = ok (.Ok out) ∧
      (narrowEndpoint out 0).val = (endpoint input 0).val ∧
      (narrowEndpoint out 1).val = (endpoint input 1).val ∧ NarrowAbsolute out := by
  have lowSides := abs_le.mp (bounded 0)
  have highSides := abs_le.mp (bounded 1)
  let lo : I64 := IScalar.ofIntCore (endpoint input 0).val (by norm_num [valueCap] at lowSides; scalar_tac)
  let hi : I64 := IScalar.ofIntCore (endpoint input 1).val (by norm_num [valueCap] at highSides; scalar_tac)
  have lowOption : IScalar.tryMkOpt .I64 (endpoint input 0).val = some lo := by
    have valid : IScalar.check_bounds .I64 (endpoint input 0).val :=
      (IScalar.check_bounds_eq_inBounds _ _).2 (by norm_num [IScalar.inBounds]; norm_num [valueCap] at lowSides; omega)
    simp only [IScalar.tryMkOpt, dif_pos valid]
    rfl
  have highOption : IScalar.tryMkOpt .I64 (endpoint input 1).val = some hi := by
    have valid : IScalar.check_bounds .I64 (endpoint input 1).val :=
      (IScalar.check_bounds_eq_inBounds _ _).2 (by norm_num [IScalar.inBounds]; norm_num [valueCap] at highSides; omega)
    simp only [IScalar.tryMkOpt, dif_pos valid]
    rfl
  refine ⟨Array.make 2#usize [lo, hi], ?_, ?_, ?_, ?_⟩
  · simp only [row.narrow, read_zero, read_one, I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from,
      lowOption, highOption, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  · simp [narrowEndpoint, Array.make, lo]
  · simp [narrowEndpoint, Array.make, hi]
  · intro i
    fin_cases i
    · simpa [narrowEndpoint, Array.make, lo] using bounded 0
    · simpa [narrowEndpoint, Array.make, hi] using bounded 1

theorem narrow_neg_returns (x : I64) (bounded : |x.val| ≤ valueCap) :
    ∃ out, -.x = ok out ∧ out.val = -x.val := by
  have sides := abs_le.mp bounded
  have notMin : x ≠ IScalar.min .I64 := by norm_num [valueCap] at sides; scalar_tac
  exact spec_imp_exists (IScalar.neg_step x notMin)

end Internal

theorem product_rounded_narrow (x y : Words) (a b : ℝ)
    (xBound : Absolute x valueCap) (yBound : Absolute y scale)
    (xContains : PhaseNormalization.Contains x a) (yContains : PhaseNormalization.Contains y b) :
    ∃ product rounded out,
      row.kernel.product x y = ok product ∧ row.kernel.rounded product = ok rounded ∧
      row.narrow rounded = ok (.Ok out) ∧ NarrowContains out (a*b) ∧ NarrowAbsolute out := by
  obtain ⟨product, pCall, pLow, pHigh, pBound⟩ := product_returns x y xBound yBound
  obtain ⟨rounded, rCall, rLow, rHigh, rBound⟩ := rounded_returns product pBound
  obtain ⟨out, nCall, nLow, nHigh, nBound⟩ := Internal.narrow_returns rounded rBound
  have member := rounded_contains product rounded (a*b) rLow rHigh (product_contains x y product a b xContains yContains pLow pHigh)
  exact ⟨product, rounded, out, pCall, rCall, nCall,
    by simpa only [NarrowContains, PhaseNormalization.Contains, nLow, nHigh] using member, nBound⟩

end Navier.Stokes3FrameInitCapture.FrameValuesArithmetic

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.read

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.read_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.read_zero

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.read_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.read_one

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.value_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.value_call

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.least_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.least_returns

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.greatest_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.greatest_returns

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.multiply_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.multiply_returns

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.shift_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.shift_returns

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.neg_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.neg_returns

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.ceil_shift_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.ceil_shift_returns

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.quotient_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.quotient_bounds

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.between_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.between_mul

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.corners_contain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.corners_contain

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.product_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.product_returns

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.product_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.product_contains

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.rounded_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.rounded_returns

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.rounded_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.rounded_contains

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.narrow_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.narrow_returns

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.narrow_neg_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.Internal.narrow_neg_returns

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.product_rounded_narrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesArithmetic.product_rounded_narrow
