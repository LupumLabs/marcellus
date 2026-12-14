import Max.BackwardEuler.BackwardEulerAnchorPowerChecks
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Lattice.Fold

/-! Success and width of the captured binary powering loop on the unit interval. -/

namespace Max.BackwardEulerAnchorPowerCompleteness

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open MaxBackwardEulerWindowSource.euler_word.window.anchor_arithmetic
open Max.BackwardEulerWindowArithmetic
open Max.BackwardEulerAnchorArithmetic
open Max.SwitchedQuadraticReadCapture (bind_ok_iff)
open scoped BigOperators

set_option autoImplicit false

private def ceilDiv (n d : ℕ) : ℕ :=
  if n % d = 0 then n / d else n / d + 1

private theorem ceilDiv_le {n d k : ℕ} (positive : 0 < d) (bound : n ≤ d * k) :
    ceilDiv n d ≤ k := by
  unfold ceilDiv
  split
  · exact Nat.div_le_of_le_mul bound
  · rename_i nz
    have strict : n < d * k := lt_of_le_of_ne bound (fun eq => nz (by simp [eq]))
    exact (Nat.div_lt_iff_lt_mul positive).mpr (Nat.mul_comm d k ▸ strict)

private theorem ceil_complete (n d : U128) (positive : 0 < d.val) :
    ∃ upper, ceil_scaled n d = ok (some upper) ∧ upper.val = ceilDiv n.val d.val := by
  obtain ⟨q, qRun, qVal⟩ := spec_imp_exists (U128.div_spec n positive.ne')
  obtain ⟨r, rRun, rVal⟩ := spec_imp_exists (U128.rem_spec n positive.ne')
  by_cases exactDiv : n.val % d.val = 0
  · have zero : r = 0#u128 := UScalar.eq_of_val_eq (rVal.trans exactDiv)
    exact ⟨q, by simp [ceil_scaled, qRun, rRun, zero], by simp [ceilDiv, exactDiv, qVal]⟩
  · have nz : r ≠ 0#u128 := fun h => exactDiv (rVal.symm.trans (by simp [h]))
    have fits : q.val + (1#u128 : U128).val ≤ U128.max := by
      have h := ceilDiv_le positive (Nat.le_mul_of_pos_left n.val positive)
      simpa [ceilDiv, exactDiv, qVal, U128.max_eq] using h.trans (U128.le_max n)
    obtain ⟨out, addRun, addVal⟩ := spec_imp_exists (U128.add_spec fits)
    have checked : U128.checked_add q 1#u128 = some out := by
      change Option.ofResult (q + 1#u128) = some out
      rw [addRun]
      rfl
    exact ⟨out, by simp [ceil_scaled, qRun, rRun, nz, checked],
      by simpa [ceilDiv, exactDiv, qVal] using addVal⟩

private theorem checked_mul_complete {x y : U128} (fits : x.val * y.val ≤ U128.max) :
    ∃ z, U128.checked_mul x y = some z ∧ z.val = x.val * y.val := by
  obtain ⟨z, run, value⟩ := spec_imp_exists (U128.mul_spec fits)
  refine ⟨z, ?_, value⟩
  change Option.ofResult (x * y) = some z
  rw [run]
  rfl

private def UnitTicks (grid : U128) (a : DyadicBounds) : Prop :=
  a.lower.val ≤ grid.val ∧ a.upper.val ≤ grid.val

/-- Both endpoint products are bounded by the square of the grid size. -/
private theorem mul_complete {grid : U128} {a b : DyadicBounds}
    (positive : 0 < grid.val) (squareFits : grid.val * grid.val ≤ U128.max)
    (ha : UnitTicks grid a) (hb : UnitTicks grid b) :
    ∃ c, DyadicBounds.mul a b grid = ok (some c) ∧ UnitTicks grid c ∧
      c.lower.val = a.lower.val * b.lower.val / grid.val ∧
      c.upper.val = ceilDiv (a.upper.val * b.upper.val) grid.val := by
  have lowBound := Nat.mul_le_mul ha.1 hb.1
  have highBound := Nat.mul_le_mul ha.2 hb.2
  obtain ⟨low, lowRun, lowVal⟩ := checked_mul_complete (lowBound.trans squareFits)
  obtain ⟨high, highRun, highVal⟩ := checked_mul_complete (highBound.trans squareFits)
  obtain ⟨upper, ceilRun, upperVal⟩ := ceil_complete high grid positive
  obtain ⟨lower, floorRun, lowerVal⟩ := spec_imp_exists (U128.div_spec low positive.ne')
  refine ⟨⟨lower, upper⟩, by simp [DyadicBounds.mul, lowRun, highRun, lift, ceilRun, floorRun],
    ⟨?_, ?_⟩, lowerVal.trans (by rw [lowVal]), upperVal.trans (by rw [highVal])⟩
  · exact lowerVal ▸ Nat.div_le_of_le_mul (lowVal ▸ lowBound)
  · exact upperVal ▸ ceilDiv_le positive (highVal ▸ highBound)

private def identityBounds (grid : U128) : DyadicBounds := ⟨grid, grid⟩

/-- A positive exponent has width at most twice the exponent minus one tick. -/
private def RepresentsDegree (grid : U128) (a : DyadicBounds) (n : ℕ) : Prop :=
  UnitTicks grid a ∧
    (n = 0 → a = identityBounds grid) ∧
    (0 < n → a.upper.val + 1 ≤ a.lower.val + 2 * n)

private theorem product_width {grid : U128} {a b : DyadicBounds} {ka kb : ℕ}
    (positive : 0 < grid.val) (ha : UnitTicks grid a) (hb : UnitTicks grid b)
    (wa : a.upper.val ≤ a.lower.val + ka) (wb : b.upper.val ≤ b.lower.val + kb) :
    ceilDiv (a.upper.val * b.upper.val) grid.val ≤
      a.lower.val * b.lower.val / grid.val + ka + kb + 1 := by
  have raw : a.upper.val * b.upper.val ≤ a.lower.val * b.lower.val + grid.val * (ka + kb) := calc
    _ ≤ (a.lower.val + ka) * b.upper.val := Nat.mul_le_mul_right _ wa
    _ = a.lower.val * b.upper.val + ka * b.upper.val := Nat.add_mul _ _ _
    _ ≤ a.lower.val * (b.lower.val + kb) + ka * grid.val :=
      Nat.add_le_add (Nat.mul_le_mul_left _ wb) (Nat.mul_le_mul_left _ hb.2)
    _ ≤ a.lower.val * b.lower.val + grid.val * kb + ka * grid.val := by
      rw [Nat.mul_add]
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha.1) _) _
    _ = _ := by ring
  apply ceilDiv_le positive
  calc
    _ ≤ _ := raw
    _ ≤ grid.val * (a.lower.val * b.lower.val / grid.val + 1) + grid.val * (ka + kb) :=
      Nat.add_le_add_right (Nat.le_of_lt (Nat.lt_mul_div_succ _ positive)) _
    _ = _ := by ring

private theorem mul_degree {grid : U128} {a b : DyadicBounds} {i j : ℕ}
    (positive : 0 < grid.val) (squareFits : grid.val * grid.val ≤ U128.max)
    (ha : RepresentsDegree grid a i) (hb : RepresentsDegree grid b j) :
    ∃ c, DyadicBounds.mul a b grid = ok (some c) ∧ RepresentsDegree grid c (i + j) := by
  obtain ⟨c, run, bounded, low, high⟩ := mul_complete positive squareFits ha.1 hb.1
  refine ⟨c, run, ?_⟩
  by_cases iz : i = 0
  · have same : c = b := by
      rw [ha.2.1 iz] at low high
      simp [identityBounds, ceilDiv, positive] at low high
      cases c; cases b
      congr <;> apply UScalar.eq_of_val_eq <;> assumption
    simpa [iz, same] using hb
  by_cases jz : j = 0
  · have same : c = a := by
      rw [hb.2.1 jz] at low high
      simp [identityBounds, ceilDiv, positive] at low high
      cases c; cases a
      congr <;> apply UScalar.eq_of_val_eq <;> assumption
    simpa [jz, same] using ha
  have aw := ha.2.2 (Nat.pos_of_ne_zero iz)
  have bw := hb.2.2 (Nat.pos_of_ne_zero jz)
  have w := product_width positive ha.1 hb.1
    (show a.upper.val ≤ a.lower.val + (2*i - 1) by omega)
    (show b.upper.val ≤ b.lower.val + (2*j - 1) by omega)
  exact ⟨bounded, by omega, fun _ => by rw [low, high]; omega⟩

private theorem pow_loop_complete {grid : U128} (positive : 0 < grid.val)
    (squareFits : grid.val * grid.val ≤ U128.max) (power factor : DyadicBounds)
    (remaining : U64) (i j : ℕ) (hp : RepresentsDegree grid power i)
    (hf : RepresentsDegree grid factor j) :
    ∃ out, DyadicBounds.pow_loop grid power factor remaining = ok (some out) ∧
      RepresentsDegree grid out (i + j * remaining.val) := by
  change ∃ out, loop _ (power, factor, remaining) = ok (some out) ∧ _
  rw [loop.eq_1]
  by_cases zero : remaining = 0#u64
  · exact ⟨power, by simp [DyadicBounds.pow_loop.body, zero], by simpa [zero] using hp⟩
  obtain ⟨half, halfRun, halfShift, _⟩ := spec_imp_exists
    (U64.ShiftRight_IScalar_spec remaining (1#i32) (by decide) (by decide))
  change half.val = remaining.val >>> 1 at halfShift
  have halfDiv : half.val = remaining.val / 2 := by
    simpa [Nat.shiftRight_eq_div_pow] using halfShift
  have smaller : half.val < remaining.val := by
    rw [halfDiv]
    exact Nat.div_lt_self (Nat.pos_of_ne_zero fun h => zero (UScalar.eq_of_val_eq h)) (by decide)
  let odd := (remaining &&& 1#u64) ≠ 0#u64
  have lowBit : odd ↔ remaining.val % 2 = 1 := by
    simp only [odd, ne_eq, UScalar.eq_equiv, UScalar.val_and]
    change remaining.val &&& 1 ≠ 0 ↔ _
    rw [Nat.and_one_is_mod]
    omega
  have exponent : remaining.val = 2 * half.val + (if odd then 1 else 0) := by
    by_cases bit : odd
    · have := lowBit.mp bit
      simp only [if_pos bit]
      omega
    · have := mt lowBit.mpr bit
      simp only [if_neg bit]
      omega
  obtain ⟨product, productRun, productBound⟩ := mul_degree positive squareFits hp hf
  obtain ⟨square, squareRun, squareBound⟩ := mul_degree positive squareFits hf hf
  let p := if odd then product else power
  let k := if odd then i + j else i
  let f := if half = 0#u64 then factor else square
  let l := if half = 0#u64 then j else j + j
  have pBound : RepresentsDegree grid p k := by
    by_cases h : odd <;> simp [p, k, h, productBound, hp]
  have fBound : RepresentsDegree grid f l := by
    by_cases h : half = 0#u64 <;> simp [f, l, h, squareBound, hf]
  have step : DyadicBounds.pow_loop.body grid power factor remaining = ok (cont (p, f, half)) := by
    simp only [DyadicBounds.pow_loop.body, bne_iff_ne, if_pos zero, lift, bind_tc_ok, p, odd, f]
    by_cases bit : (remaining &&& 1#u64) ≠ 0#u64
    · simp only [if_pos bit, productRun, bind_tc_ok, halfRun]
      by_cases last : half = 0#u64
      · simp only [if_neg (not_not_intro last), if_pos last]
      · simp only [if_pos last, squareRun, bind_tc_ok, if_neg last]
    · simp only [if_neg bit, halfRun, bind_tc_ok]
      by_cases last : half = 0#u64
      · simp only [if_neg (not_not_intro last), if_pos last]
      · simp only [if_pos last, squareRun, bind_tc_ok, if_neg last]
  obtain ⟨out, run, inv⟩ := pow_loop_complete positive squareFits p f half k l pBound fBound
  refine ⟨out, by simpa only [step, DyadicBounds.pow_loop] using run, ?_⟩
  have balance : k + l * half.val = i + j * remaining.val := by
    rw [exponent]
    by_cases bit : odd <;> by_cases last : half = 0#u64 <;>
      simp [k, l, bit, last] <;> ring
  exact balance ▸ inv
termination_by remaining.val

private theorem grid_complete (precision : U32) (prec : precision.val ≤ 63) :
    ∃ grid, (1#u128 <<< precision) = ok grid ∧ grid.val = 2 ^ precision.val ∧
      grid.val * grid.val ≤ U128.max := by
  have shiftBound : precision.val < 128 := by omega
  obtain ⟨grid, shift, gridShift, _⟩ := spec_imp_exists
    (U128.ShiftLeft_spec (1#u128) precision shiftBound)
  have fits : 2 ^ precision.val < U128.size := by
    rw [U128.size, U128.numBits, UScalarTy.U128_numBits_eq]
    exact Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) shiftBound
  have gridValue : grid.val = 2 ^ precision.val := by
    simpa [Nat.shiftLeft_eq, Nat.mod_eq_of_lt fits] using gridShift
  have bound : grid.val ≤ 2 ^ 63 := gridValue ▸ Nat.pow_le_pow_right (by decide) prec
  exact ⟨grid, shift, gridValue, (Nat.mul_le_mul bound bound).trans (by rw [U128.max_eq]; decide)⟩

private theorem fraction_complete (n d : U128) (positive : 0 < d.val) :
    ∃ out, Fraction.new ⟨n, d⟩ = ok (some out) := by
  have nz : d ≠ 0#u128 := by rintro rfl; simp at positive
  obtain ⟨g, gRun, gVal⟩ := gcd_spec n d
  have gp : 0 < g.val := gVal ▸ Nat.gcd_pos_of_pos_right _ positive
  obtain ⟨num, numRun, _⟩ := spec_imp_exists (U128.div_spec n gp.ne')
  obtain ⟨den, denRun, _⟩ := spec_imp_exists (U128.div_spec d gp.ne')
  exact ⟨⟨num, den⟩, by simp [Fraction.new, nz, gRun, numRun, denRun]⟩

/-- The captured loop returns grid endpoints. At degree zero it returns one,
and at each positive degree its width is at most twice the degree minus one tick. -/
private theorem power_ticks_complete {node : Fraction} {degree : U64} {precision : U32}
    (valid : fractionValid node) (unit : node.numerator.val ≤ node.denominator.val)
    (prec : precision.val ≤ 63) (fits : node.numerator.val * 2 ^ precision.val ≤ U128.max) :
    ∃ lower upper grid ticks, power_bounds node degree precision = ok (some (lower, upper)) ∧
      grid.val = 2 ^ precision.val ∧ RepresentsDegree grid ticks degree.val ∧
      Fraction.new ⟨ticks.lower, grid⟩ = ok (some lower) ∧
      Fraction.new ⟨ticks.upper, grid⟩ = ok (some upper) := by
  have allowed : ¬ MAX_ANCHOR_PRECISION < precision := by
    simpa [UScalar.lt_equiv, MAX_ANCHOR_PRECISION] using not_lt.mpr prec
  have inside : ¬ node.denominator < node.numerator := by
    simpa [UScalar.lt_equiv] using not_lt.mpr unit
  obtain ⟨grid, gridRun, gridVal, squareFits⟩ := grid_complete precision prec
  have gridPos : 0 < grid.val := gridVal ▸ Nat.two_pow_pos _
  obtain ⟨scaled, scaleRun, scaleVal⟩ := checked_mul_complete (x := node.numerator) (y := grid)
    (gridVal ▸ fits)
  have scaledBound : scaled.val ≤ node.denominator.val * grid.val :=
    scaleVal ▸ Nat.mul_le_mul_right _ unit
  obtain ⟨hi, ceilRun, hiVal⟩ := ceil_complete scaled node.denominator valid
  obtain ⟨lo, floorRun, loVal⟩ := spec_imp_exists (U128.div_spec scaled valid.ne')
  have base : RepresentsDegree grid ⟨lo, hi⟩ 1 := by
    refine ⟨⟨loVal ▸ Nat.div_le_of_le_mul scaledBound, hiVal ▸ ceilDiv_le valid scaledBound⟩,
      by simp, ?_⟩
    intro _
    change hi.val + 1 ≤ lo.val + 2 * 1
    rw [hiVal, loVal, ceilDiv]
    split <;> omega
  have one : RepresentsDegree grid (identityBounds grid) 0 := ⟨⟨le_rfl, le_rfl⟩,
    fun _ => rfl, by simp⟩
  obtain ⟨ticks, powRun, tight⟩ := pow_loop_complete gridPos squareFits _ _ degree 0 1 one base
  have powEq : DyadicBounds.pow ⟨lo, hi⟩ degree grid = ok (some ticks) := powRun
  obtain ⟨lower, lowerRun⟩ := fraction_complete ticks.lower grid gridPos
  obtain ⟨upper, upperRun⟩ := fraction_complete ticks.upper grid gridPos
  exact ⟨lower, upper, grid, ticks, by
      simp only [power_bounds, if_neg allowed, Fraction.as_ratio, if_neg inside, gridRun,
        bind_tc_ok, lift, scaleRun, ceilRun, floorRun, powEq, lowerRun, upperRun],
    gridVal, by simpa using tight, lowerRun, upperRun⟩

/-- For every native degree, the scaled numerator fitting is sufficient for success. -/
theorem power_bounds_complete {node : Fraction} {degree : U64} {precision : U32}
    (valid : fractionValid node) (unit : node.numerator.val ≤ node.denominator.val)
    (prec : precision.val ≤ 63) (fits : node.numerator.val * 2 ^ precision.val ≤ U128.max) :
    ∃ lower upper, power_bounds node degree precision = ok (some (lower, upper)) := by
  obtain ⟨lower, upper, _, _, run, _⟩ := power_ticks_complete (degree := degree) valid unit prec fits
  exact ⟨lower, upper, run⟩

/-- Overflow in the initial scaling is the unique refusal for an admitted node and precision. -/
theorem power_bounds_overflow {node : Fraction} {degree : U64} {precision : U32}
    (unit : node.numerator.val ≤ node.denominator.val) (prec : precision.val ≤ 63)
    (overflow : U128.max < node.numerator.val * 2 ^ precision.val) :
    power_bounds node degree precision = ok none := by
  have allowed : ¬ MAX_ANCHOR_PRECISION < precision := by
    simpa [UScalar.lt_equiv, MAX_ANCHOR_PRECISION] using not_lt.mpr prec
  have inside : ¬ node.denominator < node.numerator := by
    simpa [UScalar.lt_equiv] using not_lt.mpr unit
  obtain ⟨grid, gridRun, gridVal, _⟩ := grid_complete precision prec
  have reject : U128.checked_mul node.numerator grid = none := by
    cases result : U128.checked_mul node.numerator grid with
    | none => rfl
    | some scaled =>
      have checked := U128.checked_mul_bv_spec node.numerator grid
      rw [result] at checked
      exact (not_le.mpr overflow (gridVal ▸ checked.1)).elim
  simp only [power_bounds, if_neg allowed, Fraction.as_ratio, if_neg inside, gridRun, bind_tc_ok,
    lift, reject]

/-- Exact characterization of success on unit-interval inputs at native precision. -/
theorem power_bounds_success_iff {node : Fraction} {degree : U64} {precision : U32}
    (valid : fractionValid node) (unit : node.numerator.val ≤ node.denominator.val)
    (prec : precision.val ≤ 63) :
    (∃ lower upper, power_bounds node degree precision = ok (some (lower, upper))) ↔
      node.numerator.val * 2 ^ precision.val ≤ U128.max := by
  refine ⟨?_, power_bounds_complete valid unit prec⟩
  rintro ⟨lower, upper, run⟩
  by_contra nf
  rw [power_bounds_overflow unit prec (lt_of_not_ge nf)] at run
  cases run

/-- Worst-case width in rational units. The degree-zero budget is zero. -/
def powerWidth (precision degree : ℕ) : ℚ :=
  ((2 * degree - 1 : ℕ) : ℚ) / (2 : ℚ) ^ precision

/-- The captured endpoints enclose the exact power, lie in the unit interval,
and differ by at most the degree-dependent grid budget. -/
theorem power_bounds_complete_with_width {node : Fraction} {degree : U64} {precision : U32}
    (valid : fractionValid node) (unit : node.numerator.val ≤ node.denominator.val)
    (prec : precision.val ≤ 63) (fits : node.numerator.val * 2 ^ precision.val ≤ U128.max) :
    ∃ lower upper, power_bounds node degree precision = ok (some (lower, upper)) ∧
      fractionValid lower ∧ fractionValid upper ∧
      fractionValue lower ≤ fractionValue node ^ degree.val ∧
      fractionValue node ^ degree.val ≤ fractionValue upper ∧ fractionValue upper ≤ 1 ∧
      fractionValue upper - fractionValue lower ≤ powerWidth precision.val degree.val := by
  obtain ⟨lower, upper, grid, ticks, run, gridVal, tight, lowerRun, upperRun⟩ :=
    power_ticks_complete (degree := degree) valid unit prec fits
  obtain ⟨vl, vh, containsLo, containsHi⟩ :=
    Max.BackwardEulerAnchorArithmetic.power_bounds_spec valid run
  have lo := (new_spec lowerRun).2
  have hi := (new_spec upperRun).2
  change fractionValue lower = (ticks.lower.val : ℚ) / grid.val at lo
  change fractionValue upper = (ticks.upper.val : ℚ) / grid.val at hi
  have gp : (0 : ℚ) < grid.val := Nat.cast_pos.mpr (gridVal ▸ Nat.two_pow_pos _)
  have gridRat : (grid.val : ℚ) = (2 : ℚ) ^ precision.val := by exact_mod_cast gridVal
  have width : ticks.upper.val ≤ ticks.lower.val + (2 * degree.val - 1) := by
    by_cases dz : degree.val = 0
    · simp [tight.2.1 dz, identityBounds, dz]
    · have := tight.2.2 (Nat.pos_of_ne_zero dz)
      omega
  have ticksWidth : (ticks.upper.val : ℚ) - ticks.lower.val ≤ ((2 * degree.val - 1 : ℕ) : ℚ) := by
    apply sub_le_iff_le_add.mpr
    rw [add_comm]
    exact_mod_cast width
  refine ⟨lower, upper, run, vl, vh, containsLo, containsHi, ?_, ?_⟩
  · rw [hi, div_le_one gp]
    exact_mod_cast tight.1.2
  · rw [hi, lo, ← sub_div, powerWidth, ← gridRat]
    exact div_le_div_of_nonneg_right ticksWidth gp.le

/-- A successful run has the same width budget as the witnesses of completeness. -/
theorem power_bounds_width {node lower upper : Fraction} {degree : U64} {precision : U32}
    (valid : fractionValid node) (unit : node.numerator.val ≤ node.denominator.val)
    (prec : precision.val ≤ 63) (run : power_bounds node degree precision = ok (some (lower, upper))) :
    fractionValue upper - fractionValue lower ≤ powerWidth precision.val degree.val := by
  have fits := (power_bounds_success_iff valid unit prec).mp ⟨lower, upper, run⟩
  obtain ⟨_, _, eq, _, _, _, _, _, width⟩ :=
    power_bounds_complete_with_width (degree := degree) valid unit prec fits
  rw [run] at eq
  cases eq
  exact width

/-- The exact quantity maximized by the native coordinate-error check. -/
def endpointError (fit lower upper : ℚ) : ℚ := max |fit - lower| |upper - fit|

/-- The captured subtraction, comparison and squaring return the squared worst endpoint error. -/
theorem coordinate_error_squared_value {fit : SignedFraction} {lo hi out : Fraction}
    (vf : signedValid fit) (vl : fractionValid lo) (vh : fractionValid hi)
    (run : anchors.coordinate_error_squared fit lo hi = ok (some out)) :
    fractionValue out = (endpointError (signedValue fit) (fractionValue lo) (fractionValue hi)) ^ 2 := by
  simpa only [endpointError] using
    (Max.BackwardEulerAnchorChecks.coordinate_error_squared_exact vf vl vh run).2

private theorem endpointError_eq_width {fit lo hi : ℚ} (ordered : lo ≤ hi)
    (endpoint : fit = lo ∨ fit = hi) : endpointError fit lo hi = hi - lo := by
  rcases endpoint with rfl | rfl <;>
    simp [endpointError, abs_of_nonneg (sub_nonneg.mpr ordered), sub_nonneg.mpr ordered]

/-- The rational endpoint obtained by a column's exact nonnegative mixing weights. -/
def weightedEndpoint {J : Type*} [Fintype J] (mass : J → ℚ) (endpoint : J → Fraction) : ℚ :=
  ∑ j, mass j * fractionValue (endpoint j)

/-- Either endpoint of a mixed enclosure is a fit whose certified error is at most
the single-degree budget, regardless of the number of nodes. -/
theorem mixed_endpoint_fit_error {J : Type*} [Fintype J] {node lo hi : J → Fraction}
    {precision : U32} {degree : U64} (valid : ∀ j, fractionValid (node j))
    (unit : ∀ j, (node j).numerator.val ≤ (node j).denominator.val) (prec : precision.val ≤ 63)
    (runs : ∀ j, power_bounds (node j) degree precision = ok (some (lo j, hi j)))
    (mass : J → ℚ) (nonneg : ∀ j, 0 ≤ mass j) (normalized : ∑ j, mass j = 1)
    {fit : ℚ} (endpoint : fit = weightedEndpoint mass lo ∨ fit = weightedEndpoint mass hi) :
    endpointError fit (weightedEndpoint mass lo) (weightedEndpoint mass hi) ≤
      powerWidth precision.val degree.val := by
  have ordered : weightedEndpoint mass lo ≤ weightedEndpoint mass hi := by
    apply Finset.sum_le_sum
    intro j _
    obtain ⟨_, _, lower, upper⟩ := power_bounds_spec (valid j) (runs j)
    exact mul_le_mul_of_nonneg_left (lower.trans upper) (nonneg j)
  rw [endpointError_eq_width ordered endpoint, weightedEndpoint, weightedEndpoint, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ j, mass j * (fractionValue (hi j) - fractionValue (lo j)) :=
      Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
    _ ≤ ∑ j, mass j * powerWidth precision.val degree.val := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (power_bounds_width (valid j) (unit j) prec (runs j)) (nonneg j)
    _ = _ := by rw [← Finset.sum_mul, normalized, one_mul]

/-- Sum of squared worst endpoint errors in the most displaced column. -/
def maxSquaredColumnError {J I K : Type*} [Fintype J] [Fintype I] [Fintype K] [Nonempty K]
    (mass : K → J → ℚ) (fit : K → I → ℚ) (lo hi : I → J → Fraction) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty fun k => ∑ i,
    (endpointError (fit k i) (weightedEndpoint (mass k) (lo i)) (weightedEndpoint (mass k) (hi i))) ^ 2

/-- The maximum squared column error is bounded by a sum over the submitted degrees. -/
theorem max_column_error_le {J I K : Type*} [Fintype J] [Fintype I] [Fintype K] [Nonempty K]
    {node : J → Fraction} {lo hi : I → J → Fraction} {precision : U32} {degree : I → U64}
    (valid : ∀ j, fractionValid (node j))
    (unit : ∀ j, (node j).numerator.val ≤ (node j).denominator.val) (prec : precision.val ≤ 63)
    (runs : ∀ i j, power_bounds (node j) (degree i) precision = ok (some (lo i j, hi i j)))
    (mass : K → J → ℚ) (nonneg : ∀ k j, 0 ≤ mass k j) (normalized : ∀ k, ∑ j, mass k j = 1)
    (fit : K → I → ℚ) (endpoints : ∀ k i, fit k i = weightedEndpoint (mass k) (lo i) ∨
      fit k i = weightedEndpoint (mass k) (hi i)) :
    maxSquaredColumnError mass fit lo hi ≤ ∑ i, (powerWidth precision.val (degree i).val) ^ 2 := by
  unfold maxSquaredColumnError
  apply Finset.sup'_le _ _
  intro k _
  refine Finset.sum_le_sum fun i _ => ?_
  have bound := mixed_endpoint_fit_error valid unit prec (runs i) (mass k) (nonneg k)
    (normalized k) (endpoints k i)
  have enn : 0 ≤ endpointError (fit k i) (weightedEndpoint (mass k) (lo i))
      (weightedEndpoint (mass k) (hi i)) := (abs_nonneg _).trans (le_max_left _ _)
  exact (sq_le_sq₀ enn (enn.trans bound)).mpr bound

/-- Clearing the grid denominator gives an explicit comparison with half the
supplied radius, independent of the number of anchor columns. -/
theorem half_radius_iff {I : Type*} [Fintype I] (precision : ℕ) (degree : I → ℕ) (radius : ℚ) :
    (∑ i, (powerWidth precision (degree i)) ^ 2) ≤ radius ^ 2 / 4 ↔
      4 * ∑ i, (((2 * degree i - 1 : ℕ) : ℚ) ^ 2) ≤ (radius * (2 : ℚ) ^ precision) ^ 2 := by
  simp only [powerWidth, div_pow, ← Finset.sum_div, mul_pow]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  rw [mul_comm _ 4]

/-- If the initial words fit and the squared tick budget fits inside the supplied
half-radius, choosing the returned lower endpoint in every mixed coordinate
meets the displacement inequality for every column. -/
theorem lower_endpoint_fits_half_radius {J I K : Type*} [Fintype J] [Fintype I] [Fintype K] [Nonempty K]
    {node : J → Fraction} (degree : I → U64) (precision : U32)
    (valid : ∀ j, fractionValid (node j)) (unit : ∀ j, (node j).numerator.val ≤ (node j).denominator.val)
    (prec : precision.val ≤ 63) (fits : ∀ j, (node j).numerator.val * 2 ^ precision.val ≤ U128.max)
    (mass : K → J → ℚ) (nonneg : ∀ k j, 0 ≤ mass k j) (normalized : ∀ k, ∑ j, mass k j = 1)
    (radius : ℚ) (headroom : 4 * ∑ i, (((2 * (degree i).val - 1 : ℕ) : ℚ) ^ 2) ≤
      (radius * (2 : ℚ) ^ precision.val) ^ 2) :
    ∃ lo hi : I → J → Fraction,
      (∀ i j, power_bounds (node j) (degree i) precision = ok (some (lo i j, hi i j))) ∧
      maxSquaredColumnError mass (fun k i => weightedEndpoint (mass k) (lo i)) lo hi ≤ radius ^ 2 / 4 := by
  choose lo hi runs using fun i j => power_bounds_complete (degree := degree i) (valid j) (unit j) prec (fits j)
  have bound := max_column_error_le valid unit prec runs mass nonneg normalized
    (fun k i => weightedEndpoint (mass k) (lo i)) (fun _ _ => Or.inl rfl)
  exact ⟨lo, hi, runs, bound.trans ((half_radius_iff _ (fun i => (degree i).val) _).2 headroom)⟩

/-- The native buffer of directed powers completes for every decoded node
whose scaled numerator fits the common grid. -/
theorem node_bounds_complete {cert : anchors.AnchorCertificate} (degree : U64)
    (cap : cert.nodes.val.length ≤ 64) (prec : cert.precision.val ≤ 63)
    (fits : ∀ i : Fin cert.nodes.val.length, ∃ x,
      Fraction.new cert.nodes.val[i.val] = ok (some x) ∧ fractionValid x ∧
      x.numerator.val ≤ x.denominator.val ∧ x.numerator.val * 2 ^ cert.precision.val ≤ U128.max) :
    ∃ bounds, anchors.node_bounds cert degree = ok (.Ok bounds) := by
  let body (state : Std.Array (Fraction × Fraction) 64#usize × Usize) :=
    anchors.node_bounds_loop.body cert.nodes cert.precision degree state.1 state.2
  let zero : Fraction := ⟨0#u128, 1#u128⟩
  let initial := Std.Array.repeat 64#usize (zero, zero)
  let count := cert.nodes.val.length
  have execution : loop body (initial, 0#usize) ⦃ out => ∃ values, out = .Ok values ⦄ := by
    apply loop.spec_decr_nat (fun s : Std.Array (Fraction × Fraction) 64#usize × Usize => count - s.2.val)
      (fun s : Std.Array (Fraction × Fraction) 64#usize × Usize => s.2.val ≤ count)
    · rintro ⟨values, j⟩ invariant
      by_cases inside : j.val < count
      · have sliceInside : j.val < cert.nodes.length := inside
        obtain ⟨r, read, rfl⟩ := spec_imp_exists (Slice.index_usize_spec cert.nodes j sliceInside)
        obtain ⟨x, decode, valid, unit, scale⟩ := fits ⟨j.val, inside⟩
        obtain ⟨lo, hi, ran⟩ := power_bounds_complete (degree := degree) valid unit prec scale
        have max : 64 ≤ Usize.max := by scalar_tac
        obtain ⟨next, advance, atNext⟩ := spec_imp_exists (Usize.add_spec (x := j) (y := 1#usize)
          (by change j.val + 1 ≤ Usize.max; exact (Nat.succ_le_of_lt inside).trans (cap.trans max)))
        have atNext : next.val = j.val + 1 := atNext
        have arrayInside : j.val < values.length := by
          rw [Std.Array.length, values.property]
          exact inside.trans_le cap
        obtain ⟨updated, write, _⟩ := spec_imp_exists (Std.Array.update_spec values j (lo, hi) arrayInside)
        have go : j < cert.nodes.len := (UScalar.lt_equiv _ _).mpr (by simpa [Slice.len_val] using inside)
        simp only [body, anchors.node_bounds_loop.body, if_pos go, read, bind_tc_ok, decode, ran, write,
          advance, WP.spec_ok]
        change next.val ≤ count ∧ count - next.val < count - j.val
        omega
      · have stop : ¬ j < cert.nodes.len := by
          simpa [UScalar.lt_equiv, Slice.len_val] using inside
        simp only [body, anchors.node_bounds_loop.body, if_neg stop, WP.spec_ok]
        exact ⟨values, rfl⟩
    · exact Nat.zero_le _
  obtain ⟨_, run, bounds, rfl⟩ := spec_imp_exists execution
  exact ⟨bounds, by simpa only [anchors.node_bounds, anchors.node_bounds_loop,
    Fraction.whole, bind_tc_ok, initial, zero, body] using run⟩

/-- info: 'Max.BackwardEulerAnchorPowerCompleteness.power_bounds_success_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms power_bounds_success_iff

/-- info: 'Max.BackwardEulerAnchorPowerCompleteness.power_bounds_complete_with_width' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms power_bounds_complete_with_width

/-- info: 'Max.BackwardEulerAnchorPowerCompleteness.max_column_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms max_column_error_le

/-- info: 'Max.BackwardEulerAnchorPowerCompleteness.lower_endpoint_fits_half_radius' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lower_endpoint_fits_half_radius

end Max.BackwardEulerAnchorPowerCompleteness
