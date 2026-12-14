import Navier.Stokes3FrameInitCapture.FrameValuesArithmetic

/-! The exact signed-word range condition for the emitted Q48 interval product. -/

open Aeneas Aeneas.Std Result
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation

namespace Navier.Stokes3FrameInitCapture.ProductRange

set_option autoImplicit false

abbrev Words := FrameValuesArithmetic.Words
abbrev endpoint := FrameValuesArithmetic.endpoint
abbrev scale := FrameValuesArithmetic.scale

def lowerProduct (a b c d : Int) : Int :=
  min (min (a * c) (a * d)) (min (b * c) (b * d))

def upperProduct (a b c d : Int) : Int :=
  max (max (a * c) (a * d)) (max (b * c) (b * d))

def Fits (n : Int) : Prop := I128.min ≤ n ∧ n ≤ I128.max

/-- The four corner products must fit. Rounding negates the upper endpoint. -/
def Admitted (a b c d : Int) : Prop :=
  I128.min ≤ lowerProduct a b c d ∧ upperProduct a b c d ≤ I128.max ∧
    I128.min < upperProduct a b c d

/-- The exact Aeneas bounds `rMin` and `rMax` reduce in the kernel. -/
instance (a b c d : Int) : Decidable (Admitted a b c d) :=
  decidable_of_iff
    (I128.rMin ≤ lowerProduct a b c d ∧ upperProduct a b c d ≤ I128.rMax ∧
      I128.rMin < upperProduct a b c d)
    (by simp only [Admitted, I128.rMin, I128.rMax, I128.min_eq, I128.max_eq])

def check (a b c d : Int) : Bool := decide (Admitted a b c d)

theorem check_eq_true (a b c d : Int) : check a b c d = true ↔ Admitted a b c d := by
  simp [check]

theorem check_eq_false (a b c d : Int) : check a b c d = false ↔ ¬ Admitted a b c d := by
  simp [check]

theorem hull_fits_iff (a b c d : Int) :
    (I128.min ≤ lowerProduct a b c d ∧ upperProduct a b c d ≤ I128.max) ↔
      Fits (a * c) ∧ Fits (a * d) ∧ Fits (b * c) ∧ Fits (b * d) := by
  simp only [lowerProduct, upperProduct, Fits, le_min_iff, max_le_iff]
  tauto

/-- The adjacent binds in `frame_values_loop.body`, before the separate narrowing call. -/
def run (x y : Words) : Result Words := do
  let product ← row.kernel.product x y
  row.kernel.rounded product

private abbrev lower (x y : Words) : Int :=
  lowerProduct (endpoint x 0).val (endpoint x 1).val (endpoint y 0).val (endpoint y 1).val

private abbrev upper (x y : Words) : Int :=
  upperProduct (endpoint x 0).val (endpoint x 1).val (endpoint y 0).val (endpoint y 1).val

private theorem fits_iff_inBounds (n : Int) : Fits n ↔ IScalar.inBounds .I128 n := by
  change Fits n ↔ -(2 : Int)^127 ≤ n ∧ n < 2^127
  rw [Fits, I128.min_eq, I128.max_eq]
  omega

private theorem word_fits (x : I128) : Fits x.val :=
  (fits_iff_inBounds x.val).mpr x.hBounds

private theorem checked_word (n : Int) :
    (∃ out, IScalar.tryMk .I128 n = ok out ∧ out.val = n) ∨
      (IScalar.tryMk .I128 n = fail .integerOverflow ∧ ¬ Fits n) := by
  have meaning := IScalar.tryMkOpt_eq .I128 n
  cases result : IScalar.tryMkOpt .I128 n with
  | none =>
    rw [result] at meaning
    exact .inr ⟨by rw [IScalar.tryMk, result]; rfl, fun h => meaning ((fits_iff_inBounds n).mp h)⟩
  | some out =>
    rw [result] at meaning
    exact .inl ⟨out, by rw [IScalar.tryMk, result]; rfl, meaning.1⟩

private theorem checked_multiply (a b : I128) :
    (∃ out, a * b = ok out ∧ out.val = a.val * b.val) ∨
      (a * b = fail .integerOverflow ∧ ¬ Fits (a.val * b.val)) :=
  checked_word (a.val * b.val)

private theorem product_classifies (x y : Words) :
    (∃ out, row.kernel.product x y = ok out ∧
      (endpoint out 0).val = lower x y ∧ (endpoint out 1).val = upper x y) ∨
    (row.kernel.product x y = fail .integerOverflow ∧
      ¬ (I128.min ≤ lower x y ∧ upper x y ≤ I128.max)) := by
  open FrameValuesArithmetic.Internal in
  have cornerFit := hull_fits_iff (endpoint x 0).val (endpoint x 1).val
    (endpoint y 0).val (endpoint y 1).val
  rcases checked_multiply (endpoint x 0) (endpoint y 0) with ⟨ac, acCall, acValue⟩ | ⟨error, outside⟩
  · rcases checked_multiply (endpoint x 0) (endpoint y 1) with ⟨ad, adCall, adValue⟩ | ⟨error, outside⟩
    · rcases checked_multiply (endpoint x 1) (endpoint y 0) with ⟨bc, bcCall, bcValue⟩ | ⟨error, outside⟩
      · rcases checked_multiply (endpoint x 1) (endpoint y 1) with ⟨bd, bdCall, bdValue⟩ | ⟨error, outside⟩
        · obtain ⟨lo0, lo0Call, lo0Value⟩ := least_returns ac ad
          obtain ⟨lo1, lo1Call, lo1Value⟩ := least_returns bc bd
          obtain ⟨lo, loCall, loValue⟩ := least_returns lo0 lo1
          obtain ⟨hi0, hi0Call, hi0Value⟩ := greatest_returns ac ad
          obtain ⟨hi1, hi1Call, hi1Value⟩ := greatest_returns bc bd
          obtain ⟨hi, hiCall, hiValue⟩ := greatest_returns hi0 hi1
          refine .inl ⟨Array.make 2#usize [lo, hi], ?_, ?_, ?_⟩
          · simp only [row.kernel.product, read_zero, read_one, bind_tc_ok,
              acCall, adCall, bcCall, bdCall, lo0Call, lo1Call, loCall, hi0Call, hi1Call, hiCall]
          · simpa [PhaseNormalization.endpoint, Array.make, lowerProduct,
              lo0Value, lo1Value, acValue, adValue, bcValue, bdValue] using loValue
          · simpa [PhaseNormalization.endpoint, Array.make, upperProduct,
              hi0Value, hi1Value, acValue, adValue, bcValue, bdValue] using hiValue
        · refine .inr ⟨?_, fun fit => outside (cornerFit.mp fit).2.2.2⟩
          simp only [row.kernel.product, read_zero, read_one, bind_tc_ok, bind_tc_fail,
            acCall, adCall, bcCall, error]
      · refine .inr ⟨?_, fun fit => outside (cornerFit.mp fit).2.2.1⟩
        simp only [row.kernel.product, read_zero, read_one, bind_tc_ok, bind_tc_fail,
          acCall, adCall, error]
    · refine .inr ⟨?_, fun fit => outside (cornerFit.mp fit).2.1⟩
      simp only [row.kernel.product, read_zero, read_one, bind_tc_ok, bind_tc_fail, acCall, error]
  · refine .inr ⟨?_, fun fit => outside (cornerFit.mp fit).1⟩
    simp only [row.kernel.product, read_zero, bind_tc_ok, bind_tc_fail, error]

private theorem negation_fits_iff (x : I128) : Fits (-x.val) ↔ I128.min < x.val := by
  have bounds := word_fits x
  unfold Fits at bounds ⊢
  rw [I128.min_eq, I128.max_eq] at bounds ⊢
  omega

private theorem negate_returns (x : I128) (room : I128.min < x.val) :
    ∃ out, -.x = ok out ∧ out.val = -x.val := by
  rcases checked_word (-x.val) with called | ⟨_, outside⟩
  · exact called
  · exact (outside ((negation_fits_iff x).mpr room)).elim

private theorem negate_overflows (x : I128) (blocked : ¬ I128.min < x.val) :
    -.x = fail .integerOverflow := by
  rcases checked_word (-x.val) with ⟨out, _, value⟩ | ⟨called, _⟩
  · exact (blocked ((negation_fits_iff x).mp (value ▸ word_fits out))).elim
  · exact called

private theorem rounded_returns (input : Words) (room : I128.min < (endpoint input 1).val) :
    ∃ out, row.kernel.rounded input = ok out ∧
      (endpoint out 0).val = (endpoint input 0).val / scale ∧
      (endpoint out 1).val = -(-(endpoint input 1).val / scale) := by
  open FrameValuesArithmetic.Internal in
  obtain ⟨lo, loCall, loValue⟩ := shift_returns (endpoint input 0)
  obtain ⟨neg, negCall, negValue⟩ := negate_returns (endpoint input 1) room
  obtain ⟨floor, floorCall, floorValue⟩ := shift_returns neg
  have negBound : |neg.val| ≤ I128.max := by
    have high := (word_fits (endpoint input 1)).2
    rw [abs_le, negValue, I128.max_eq]
    rw [I128.min_eq] at room
    rw [I128.max_eq] at high
    omega
  have floorBound : |floor.val| ≤ I128.max := by
    rw [floorValue]
    exact (PhaseNormalization.Internal.division_abs neg.val scale).trans negBound
  have floorRoom : I128.min < floor.val := by
    have lowerBound := (abs_le.mp floorBound).1
    rw [I128.max_eq] at lowerBound
    rw [I128.min_eq]
    omega
  obtain ⟨hi, hiCall, hiValue⟩ := negate_returns floor floorRoom
  refine ⟨Array.make 2#usize [lo, hi], ?_, loValue, ?_⟩
  · simp only [row.kernel.rounded, row.kernel.ceil_shift, read_zero, read_one, bind_tc_ok,
      loCall, negCall, floorCall, hiCall]
  · exact hiValue.trans (by rw [floorValue, negValue])

private theorem rounded_overflows (input : Words) (blocked : ¬ I128.min < (endpoint input 1).val) :
    row.kernel.rounded input = fail .integerOverflow := by
  open FrameValuesArithmetic.Internal in
  obtain ⟨lo, loCall, _⟩ := shift_returns (endpoint input 0)
  simp only [row.kernel.rounded, row.kernel.ceil_shift, read_zero, read_one, bind_tc_ok, bind_tc_fail,
    loCall, negate_overflows _ blocked]

private theorem classifies (x y : Words) :
    (Admitted (endpoint x 0).val (endpoint x 1).val (endpoint y 0).val (endpoint y 1).val ∧
      ∃ product out, row.kernel.product x y = ok product ∧ row.kernel.rounded product = ok out ∧
        (endpoint product 0).val = lower x y ∧ (endpoint product 1).val = upper x y ∧
        (endpoint out 0).val = lower x y / scale ∧ (endpoint out 1).val = -(-upper x y / scale)) ∨
    (run x y = fail .integerOverflow ∧
      ¬ Admitted (endpoint x 0).val (endpoint x 1).val (endpoint y 0).val (endpoint y 1).val) := by
  rcases product_classifies x y with ⟨product, pCall, pLow, pHigh⟩ | ⟨pError, outside⟩
  · by_cases room : I128.min < upper x y
    · obtain ⟨out, rCall, rLow, rHigh⟩ := rounded_returns product (pHigh ▸ room)
      have lo := (word_fits (endpoint product 0)).1
      have hi := (word_fits (endpoint product 1)).2
      exact .inl ⟨⟨by simpa only [pLow] using lo, by simpa only [pHigh] using hi, room⟩,
        product, out, pCall, rCall, pLow, pHigh,
        by rw [rLow, pLow], by rw [rHigh, pHigh]⟩
    · have rError := rounded_overflows product (pHigh ▸ room)
      exact .inr ⟨by simp only [run, pCall, bind_tc_ok, rError], fun h => room h.2.2⟩
  · exact .inr ⟨by simp only [run, pError, bind_tc_fail], fun h => outside ⟨h.1, h.2.1⟩⟩

theorem succeeds_iff (x y : Words) :
    (∃ out, run x y = ok out) ↔
      Admitted (endpoint x 0).val (endpoint x 1).val (endpoint y 0).val (endpoint y 1).val := by
  rcases classifies x y with ⟨admitted, product, out, pCall, rCall, _⟩ | ⟨error, refused⟩
  · exact iff_of_true ⟨out, by simp only [run, pCall, bind_tc_ok, rCall]⟩ admitted
  · refine iff_of_false ?_ refused
    rintro ⟨out, call⟩
    rw [error] at call
    cases call

theorem overflow_iff (x y : Words) :
    run x y = fail .integerOverflow ↔
      ¬ Admitted (endpoint x 0).val (endpoint x 1).val (endpoint y 0).val (endpoint y 1).val := by
  rcases classifies x y with ⟨admitted, product, out, pCall, rCall, _⟩ | ⟨error, refused⟩
  · exact iff_of_false (by simp only [run, pCall, bind_tc_ok, rCall, reduceCtorEq, not_false_eq_true])
      (not_not_intro admitted)
  · exact iff_of_true error refused

theorem successful_words {x y out : Words} (call : run x y = ok out) :
    (endpoint out 0).val =
        lowerProduct (endpoint x 0).val (endpoint x 1).val (endpoint y 0).val (endpoint y 1).val / scale ∧
      (endpoint out 1).val =
        -(-upperProduct (endpoint x 0).val (endpoint x 1).val (endpoint y 0).val (endpoint y 1).val / scale) := by
  rcases classifies x y with ⟨_, product, actual, pCall, rCall, _, _, lo, hi⟩ | ⟨error, _⟩
  · simp only [run, pCall, bind_tc_ok, rCall] at call
    rw [← Result.ok.inj call]
    exact ⟨lo, hi⟩
  · rw [error] at call
    cases call

theorem successful_encloses {x y out : Words} {a b : ℝ}
    (call : run x y = ok out)
    (xContains : PhaseNormalization.Contains x a) (yContains : PhaseNormalization.Contains y b) :
    PhaseNormalization.Contains out (a * b) := by
  rcases classifies x y with ⟨_, product, actual, pCall, rCall, pLow, pHigh, lo, hi⟩ | ⟨error, _⟩
  · simp only [run, pCall, bind_tc_ok, rCall] at call
    rw [← Result.ok.inj call]
    apply FrameValuesArithmetic.rounded_contains product actual (a * b)
    · rw [pLow]
      exact lo
    · rw [pHigh]
      exact hi
    · exact FrameValuesArithmetic.product_contains x y product a b xContains yContains pLow pHigh
  · rw [error] at call
    cases call

end Navier.Stokes3FrameInitCapture.ProductRange

/-- info: 'Navier.Stokes3FrameInitCapture.ProductRange.check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ProductRange.check

/-- info: 'Navier.Stokes3FrameInitCapture.ProductRange.check_eq_true' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ProductRange.check_eq_true

/-- info: 'Navier.Stokes3FrameInitCapture.ProductRange.check_eq_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ProductRange.check_eq_false

/-- info: 'Navier.Stokes3FrameInitCapture.ProductRange.hull_fits_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ProductRange.hull_fits_iff

/-- info: 'Navier.Stokes3FrameInitCapture.ProductRange.succeeds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ProductRange.succeeds_iff

/-- info: 'Navier.Stokes3FrameInitCapture.ProductRange.overflow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ProductRange.overflow_iff

/-- info: 'Navier.Stokes3FrameInitCapture.ProductRange.successful_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ProductRange.successful_words

/-- info: 'Navier.Stokes3FrameInitCapture.ProductRange.successful_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ProductRange.successful_encloses
