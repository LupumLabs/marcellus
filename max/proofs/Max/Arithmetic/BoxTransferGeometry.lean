import Max.Arithmetic.RegisteredBoxTransfer
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Geometry of the exact normalized overlap factors used by the registered
box transfer. Both partitions use the same Cartesian tick coordinates. -/

namespace Max.BoxTransferGeometry

open Aeneas Aeneas.Std Result WP MaxBoxTransferSource.transfer
open Max.RegisteredBoxTransfer
open scoped BigOperators

set_option autoImplicit false

private def clippedLength (a b low high : Nat) : Nat := min b high - max a low

private def endpoints (a b start finish : Nat) (rising : Bool) : Nat :=
  if rising then (start - a) + (finish - a) else (b - start) + (b - finish)

private def wing (a b low high : Nat) (rising : Bool) (hatScale intervalScale : Nat) : Nat :=
  clippedLength a b low high * endpoints a b (max a low) (min b high) rising *
    (hatScale / (b - a)) * (intervalScale / (high - low))

def axisScale (hatScale intervalScale : Nat) : Nat := 2 * hatScale * intervalScale

/-- A scale is a positive common multiple of the relevant mesh widths. -/
structure WingScale (a b low high hatScale intervalScale : Nat) : Prop where
  interval : low < high
  hatPositive : 0 < hatScale
  intervalPositive : 0 < intervalScale
  hatDivides : a < b → b - a ∣ hatScale
  intervalDivides : high - low ∣ intervalScale
  fits : axisScale hatScale intervalScale ≤ U64.max

private theorem le_scale_right {x y : Nat} (positive : 0 < y) : x ≤ x * y := by
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left x positive

private theorem endpoint_bound {a b x y : Nat} (ax : a ≤ x) (xy : x ≤ y) (yb : y ≤ b) (rising : Bool) :
    endpoints a b x y rising ≤ 2 * (b - a) := by
  cases rising <;> simp [endpoints] <;> omega

private theorem wing_bound (a b low high : Nat) (rising : Bool) (hatScale intervalScale : Nat)
    (scale : WingScale a b low high hatScale intervalScale) :
    wing a b low high rising hatScale intervalScale ≤
      2 * hatScale * clippedLength a b low high * (intervalScale / (high - low)) := by
  by_cases active : max a low < min b high
  · have ax := le_max_left a low
    have yb := min_le_left b high
    have order : a < b := ax.trans_lt (active.trans_le yb)
    unfold wing
    calc
      clippedLength a b low high * endpoints a b (max a low) (min b high) rising *
          (hatScale / (b - a)) * (intervalScale / (high - low))
        ≤ clippedLength a b low high * (2 * (b - a)) * (hatScale / (b - a)) *
            (intervalScale / (high - low)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left _ (endpoint_bound ax active.le yb rising)))
      _ = 2 * ((b - a) * (hatScale / (b - a))) * clippedLength a b low high *
            (intervalScale / (high - low)) := by ring
      _ = _ := by rw [Nat.mul_div_cancel' (scale.hatDivides order)]
  · have empty : clippedLength a b low high = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_gt active)
    simp [wing, empty]

private theorem sub_word (a b : U64) (order : b.val ≤ a.val) :
    ∃ n : U64, a - b = ok n ∧ n.val = a.val - b.val := by
  obtain ⟨n, ran, value, _⟩ := spec_imp_exists (U64.sub_spec order)
  exact ⟨n, ran, value⟩

private theorem endpoint_execution (a b x y : U64) (rising : Bool)
    (ax : a.val ≤ x.val) (xy : x.val ≤ y.val) (yb : y.val ≤ b.val)
    (fits : 2 * (b.val - a.val) ≤ U64.max) :
    ∃ n : U64,
      (if rising then do
        let left ← x - a
        let right ← y - a
        left + right
      else do
        let left ← b - x
        let right ← b - y
        left + right) = ok n ∧ n.val = endpoints a.val b.val x.val y.val rising := by
  have cap := (endpoint_bound ax xy yb rising).trans fits
  cases rising
  · obtain ⟨left, lrun, lval⟩ := sub_word b x (xy.trans yb)
    obtain ⟨right, rrun, rval⟩ := sub_word b y yb
    have fitsAdd : left.val + right.val ≤ U64.max := by
      rw [lval, rval]
      exact cap
    obtain ⟨n, ran, value⟩ := spec_imp_exists (U64.add_spec fitsAdd)
    exact ⟨n, by simp [lrun, rrun, ran], by simpa only [lval, rval, endpoints, Bool.false_eq_true, if_false, if_true] using value⟩
  · obtain ⟨left, lrun, lval⟩ := sub_word x a ax
    obtain ⟨right, rrun, rval⟩ := sub_word y a (ax.trans xy)
    have fitsAdd : left.val + right.val ≤ U64.max := by
      rw [lval, rval]
      exact cap
    obtain ⟨n, ran, value⟩ := spec_imp_exists (U64.add_spec fitsAdd)
    exact ⟨n, by simp [lrun, rrun, ran], by simpa only [lval, rval, endpoints, Bool.false_eq_true, if_false, if_true] using value⟩

/-- The native clipped wing gives its exact integer numerator at the
chosen common denominator. Disjoint or degenerate support contributes zero. -/
theorem wing_execution (a b low high hatScale intervalScale : U64) (rising : Bool)
    (scale : WingScale a.val b.val low.val high.val hatScale.val intervalScale.val) :
    ∃ n : U64, hat_piece a b low high rising hatScale intervalScale = ok n ∧
      n.val = wing a.val b.val low.val high.val rising hatScale.val intervalScale.val := by
  let x := if low.val < a.val then a else low
  let y := if b.val < high.val then b else high
  have start : x.val = max a.val low.val := by
    by_cases left : low.val < a.val
    · simp [x, left, max_eq_left left.le]
    · simp [x, left, max_eq_right (Nat.le_of_not_gt left)]
  have finish : y.val = min b.val high.val := by
    by_cases right : b.val < high.val
    · simp [y, right, min_eq_left right.le]
    · simp [y, right, min_eq_right (Nat.le_of_not_gt right)]
  have startRun : (if a > low then ok a else ok low) = ok x := by
    by_cases left : low.val < a.val <;> simp [UScalar.lt_equiv, x, left]
  have finishRun : (if b < high then ok b else ok high) = ok y := by
    by_cases right : b.val < high.val <;> simp [UScalar.lt_equiv, y, right]
  by_cases active : x.val < y.val
  · have ax : a.val ≤ x.val := start ▸ le_max_left a.val low.val
    have yb : y.val ≤ b.val := finish ▸ min_le_left b.val high.val
    have ab : a.val < b.val := ax.trans_lt (active.trans_le yb)
    have width := Nat.le_of_dvd scale.hatPositive (scale.hatDivides ab)
    have clipWidth := Nat.le_of_dvd scale.intervalPositive scale.intervalDivides
    have extent : y.val - x.val ≤ high.val - low.val := by
      have xl : low.val ≤ x.val := start ▸ le_max_right a.val low.val
      have yh : y.val ≤ high.val := finish ▸ min_le_right b.val high.val
      omega
    have endpointsFit : 2 * (b.val - a.val) ≤ U64.max :=
      (Nat.mul_le_mul_left 2 width).trans ((le_scale_right scale.intervalPositive).trans scale.fits)
    obtain ⟨e, erun, evalue⟩ := endpoint_execution a b x y rising ax active.le yb endpointsFit
    obtain ⟨span, spanRun, spanVal⟩ := sub_word y x active.le
    obtain ⟨hatWidth, hatRun, hatVal⟩ := sub_word b a ab.le
    obtain ⟨intWidth, intRun, intVal⟩ := sub_word high low scale.interval.le
    obtain ⟨hatFactor, factorRun, factorVal⟩ := UScalar.div_spec hatScale (y := hatWidth)
      (by rw [hatVal]; omega)
    obtain ⟨intFactor, clipRun, clipVal⟩ := UScalar.div_spec intervalScale (y := intWidth)
      (by rw [intVal]; omega)
    have areaBound : span.val * e.val ≤ (high.val - low.val) * (2 * (b.val - a.val)) := by
      rw [spanVal, evalue]
      exact Nat.mul_le_mul extent (endpoint_bound ax active.le yb rising)
    have areaFits : span.val * e.val ≤ U64.max :=
      areaBound.trans ((Nat.mul_le_mul clipWidth (Nat.mul_le_mul_left 2 width)).trans
        (by
          rw [Nat.mul_comm intervalScale.val]
          exact scale.fits))
    obtain ⟨area, areaRun, areaVal⟩ := spec_imp_exists (U64.mul_spec areaFits)
    have scaledAreaBound : area.val * hatFactor.val ≤ 2 * hatScale.val * (high.val - low.val) := by
      rw [areaVal, factorVal, hatVal]
      calc
        span.val * e.val * (hatScale.val / (b.val - a.val)) ≤
            (high.val - low.val) * (2 * (b.val - a.val)) * (hatScale.val / (b.val - a.val)) :=
          Nat.mul_le_mul_right _ areaBound
        _ = 2 * ((b.val - a.val) * (hatScale.val / (b.val - a.val))) * (high.val - low.val) := by ring
        _ = _ := by rw [Nat.mul_div_cancel' (scale.hatDivides ab)]
    have scaledAreaFits := scaledAreaBound.trans ((Nat.mul_le_mul_left _ clipWidth).trans scale.fits)
    obtain ⟨scaled, scaledRun, scaledVal⟩ := spec_imp_exists (U64.mul_spec scaledAreaFits)
    have fits : scaled.val * intFactor.val ≤ U64.max := by
      rw [scaledVal, clipVal, intVal]
      refine (Nat.mul_le_mul_right _ scaledAreaBound).trans ?_
      rw [Nat.mul_assoc, Nat.mul_div_cancel' scale.intervalDivides]
      exact scale.fits
    obtain ⟨n, ran, nval⟩ := spec_imp_exists (U64.mul_spec fits)
    have active' : ¬ y ≤ x := by rw [UScalar.le_equiv]; exact Nat.not_le_of_gt active
    refine ⟨n, ?_, ?_⟩
    · simp only [hat_piece, startRun, finishRun, bind_tc_ok, active', if_false,
        erun, spanRun, areaRun, hatRun, factorRun, scaledRun, intRun, clipRun, ran]
    · rw [nval, scaledVal, areaVal, spanVal, evalue, factorVal, hatVal, clipVal, intVal, start, finish]
      rfl
  · have inactive : y ≤ x := by rw [UScalar.le_equiv]; exact Nat.le_of_not_gt active
    refine ⟨0#u64, by simp only [hat_piece, startRun, finishRun, bind_tc_ok, inactive, if_true], ?_⟩
    have empty : clippedLength a.val b.val low.val high.val = 0 := by
      dsimp [clippedLength]
      rw [← start, ← finish]
      exact Nat.sub_eq_zero_of_le (Nat.le_of_not_gt active)
    simp [wing, empty]

/-- The clipped integral of one affine wing divided by the target interval
length. Integration across a degenerate or disjoint wing contributes zero. -/
noncomputable def wingAverage (a b low high : Nat) (rising : Bool) : ℝ :=
  let x := max a low
  let y := min b high
  if x < y then
    (∫ t : ℝ in (x : ℝ)..(y : ℝ),
      (if rising then t - (a : ℝ) else (b : ℝ) - t) / ((b : ℝ) - a)) / ((high : ℝ) - low)
  else 0

private theorem wingAverage_formula (a b low high : Nat) (rising : Bool) :
    wingAverage a b low high rising =
      (clippedLength a b low high : ℝ) * (endpoints a b (max a low) (min b high) rising : ℝ) /
        (2 * ((b : ℝ) - a) * ((high : ℝ) - low)) := by
  let x := max a low
  let y := min b high
  by_cases overlap : x < y
  · have ax : a ≤ x := le_max_left a low
    have ay : a ≤ y := ax.trans overlap.le
    have yb : y ≤ b := min_le_left b high
    have xb : x ≤ b := overlap.le.trans yb
    have ab : a < b := ax.trans_lt (overlap.trans_le yb)
    have interval : low < high := (le_max_right a low).trans_lt (overlap.trans_le (min_le_right b high))
    have width : (b : ℝ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ab.ne')
    have length : (high : ℝ) - low ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast interval.ne')
    have line : IntervalIntegrable (fun t : ℝ => t) MeasureTheory.volume (x : ℝ) y :=
      continuous_id.intervalIntegrable _ _
    have constant (r : ℝ) :
        IntervalIntegrable (fun _ : ℝ => r) MeasureTheory.volume (x : ℝ) y :=
      continuous_const.intervalIntegrable _ _
    unfold wingAverage
    change (if x < y then _ else _) = _
    rw [if_pos overlap, intervalIntegral.integral_div]
    change _ = ((y - x : Nat) : ℝ) * (endpoints a b x y rising : ℝ) / _
    rw [Nat.cast_sub overlap.le]
    cases rising
    · simp only [endpoints, Bool.false_eq_true, if_false, Nat.cast_add, Nat.cast_sub xb, Nat.cast_sub yb]
      rw [intervalIntegral.integral_sub (constant b) line, integral_id,
        intervalIntegral.integral_const, smul_eq_mul]
      field_simp [width, length]
      ring
    · simp only [endpoints, if_true, Nat.cast_add, Nat.cast_sub ax, Nat.cast_sub ay]
      rw [intervalIntegral.integral_sub line (constant a), integral_id,
        intervalIntegral.integral_const, smul_eq_mul]
      field_simp [width, length]
      ring
  · have empty : clippedLength a b low high = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_gt overlap)
    simp only [wingAverage, ← show x = max a low from rfl, ← show y = min b high from rfl,
      if_neg overlap, empty, Nat.cast_zero, zero_mul, zero_div]

/-- The scaled native wing agrees with its physical normalized integral. -/
theorem wing_volume (a b low high : Nat) (rising : Bool) (hatScale intervalScale : Nat)
    (scale : WingScale a b low high hatScale intervalScale) :
    (wing a b low high rising hatScale intervalScale : ℝ) / axisScale hatScale intervalScale =
      wingAverage a b low high rising := by
  rw [wingAverage_formula]
  by_cases overlap : max a low < min b high
  · have ab : a < b := (le_max_left a low).trans_lt (overlap.trans_le (min_le_left b high))
    let p := ((hatScale / (b - a) : Nat) : ℝ)
    let q := ((intervalScale / (high - low) : Nat) : ℝ)
    have pPos : 0 < p := by
      dsimp [p]
      exact_mod_cast Nat.div_pos (Nat.le_of_dvd scale.hatPositive (scale.hatDivides ab)) (by omega : 0 < b - a)
    have qPos : 0 < q := by
      dsimp [q]
      have before := scale.interval
      exact_mod_cast Nat.div_pos (Nat.le_of_dvd scale.intervalPositive scale.intervalDivides)
        (by omega : 0 < high - low)
    have pScale : ((b : ℝ) - a) * p = hatScale := by
      rw [← Nat.cast_sub ab.le]
      dsimp [p]
      exact_mod_cast Nat.mul_div_cancel' (scale.hatDivides ab)
    have qScale : ((high : ℝ) - low) * q = intervalScale := by
      rw [← Nat.cast_sub scale.interval.le]
      dsimp [q]
      exact_mod_cast Nat.mul_div_cancel' scale.intervalDivides
    have nonzeroH : (b : ℝ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ab.ne')
    have nonzeroI : (high : ℝ) - low ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast scale.interval.ne')
    unfold wing axisScale
    push_cast
    change _ * _ * p * q / (2 * (hatScale : ℝ) * intervalScale) = _
    rw [← pScale, ← qScale]
    field_simp [pPos.ne', qPos.ne', nonzeroH, nonzeroI]
  · have empty : clippedLength a b low high = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_gt overlap)
    simp [wing, empty]

/-- Geometric average of the complete hat formed by its two adjacent wings. -/
noncomputable def hatAverage (a peak b low high : Nat) : ℝ :=
  wingAverage a peak low high true + wingAverage peak b low high false

private theorem twoLengths (a peak b low high : Nat) :
    clippedLength a peak low high + clippedLength peak b low high ≤ high - low := by
  unfold clippedLength
  simp only [min_def, max_def]
  split <;> split <;> split <;> split <;> omega

private theorem twoWings_bound (a peak b low high hatScale intervalScale : Nat)
    (left : WingScale a peak low high hatScale intervalScale)
    (right : WingScale peak b low high hatScale intervalScale) :
    wing a peak low high true hatScale intervalScale + wing peak b low high false hatScale intervalScale
      ≤ axisScale hatScale intervalScale := by
  calc
    _ ≤ 2 * hatScale * clippedLength a peak low high * (intervalScale / (high - low)) +
        2 * hatScale * clippedLength peak b low high * (intervalScale / (high - low)) :=
      Nat.add_le_add (wing_bound a peak low high true hatScale intervalScale left)
        (wing_bound peak b low high false hatScale intervalScale right)
    _ = 2 * hatScale * (clippedLength a peak low high + clippedLength peak b low high) *
          (intervalScale / (high - low)) := by ring
    _ ≤ 2 * hatScale * (high - low) * (intervalScale / (high - low)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (twoLengths a peak b low high))
    _ = axisScale hatScale intervalScale := by
      rw [Nat.mul_assoc, Nat.mul_div_cancel' left.intervalDivides, axisScale]

/-- Both wings of the native table entry give the exact hat average. A knot
on the box boundary has a degenerate outer wing. -/
theorem average_hat_volume (hat : Std.Array U64 3#usize) (low high hatScale intervalScale : U64)
    (left : WingScale hat.val[0].val hat.val[1].val low.val high.val hatScale.val intervalScale.val)
    (right : WingScale hat.val[1].val hat.val[2].val low.val high.val hatScale.val intervalScale.val) :
    ∃ n : U64, average_hat hat low high hatScale intervalScale = ok n ∧
      n.val ≤ axisScale hatScale.val intervalScale.val ∧
      (n.val : ℝ) / axisScale hatScale.val intervalScale.val =
        hatAverage hat.val[0].val hat.val[1].val hat.val[2].val low.val high.val := by
  have first : Array.index_usize hat 0#usize = ok hat.val[0] := by
    obtain ⟨entry, run, eq⟩ := spec_imp_exists (Array.index_usize_spec hat 0#usize (by simp))
    exact run.trans (congrArg ok eq)
  have centre : Array.index_usize hat 1#usize = ok hat.val[1] := by
    obtain ⟨entry, run, eq⟩ := spec_imp_exists (Array.index_usize_spec hat 1#usize (by simp))
    exact run.trans (congrArg ok eq)
  have last : Array.index_usize hat 2#usize = ok hat.val[2] := by
    obtain ⟨entry, run, eq⟩ := spec_imp_exists (Array.index_usize_spec hat 2#usize (by simp))
    exact run.trans (congrArg ok eq)
  obtain ⟨l, lrun, lval⟩ := wing_execution hat.val[0] hat.val[1] low high hatScale intervalScale true left
  obtain ⟨r, rrun, rval⟩ := wing_execution hat.val[1] hat.val[2] low high hatScale intervalScale false right
  have sumBound : l.val + r.val ≤ axisScale hatScale.val intervalScale.val := by
    rw [lval, rval]
    exact twoWings_bound _ _ _ _ _ _ _ left right
  obtain ⟨n, ran, value⟩ := spec_imp_exists (U64.add_spec (sumBound.trans left.fits))
  refine ⟨n, by simp [average_hat, first, centre, lrun, last, rrun, ran], value ▸ sumBound, ?_⟩
  rw [value, Nat.cast_add, add_div, lval, rval, wing_volume _ _ _ _ _ _ _ left,
    wing_volume _ _ _ _ _ _ _ right]
  rfl

/-- Values of the hat knots and the averaging interval in the common ticks. -/
structure OverlapGeometry where
  left : Nat
  peak : Nat
  right : Nat
  low : Nat
  high : Nat

abbrev GridKnots := Dimension → List Nat

def lowerKnot (entity : BoxIndex) (d : Dimension) : Nat :=
  (entity.knots.val[d.val]'(by simp)).val

def overlapAt (hatGrid intervalGrid : List Nat) (hat interval : Nat) : OverlapGeometry :=
  ⟨hatGrid[hat - 1]?.getD 0, hatGrid[hat]?.getD 0,
    hatGrid[min (hat + 1) (hatGrid.length - 1)]?.getD 0,
    intervalGrid[interval]?.getD 0, intervalGrid[interval + 1]?.getD 0⟩

/-- At the normal coordinate the face supplies the hat and the field edge
supplies the interval. At each transverse coordinate these roles reverse. -/
def overlapGeometry (conductor field : GridKnots) (face edge : BoxIndex) (d : Dimension) :
    OverlapGeometry :=
  if d = axis face.axis then
    overlapAt (conductor d) (field d) (lowerKnot face d) (lowerKnot edge d)
  else
    overlapAt (field d) (conductor d) (lowerKnot edge d) (lowerKnot face d)

/-- A table registration records the actual scaled result of averaging the
given physical hat on the specified interval. -/
def StoredAverage (geometry : OverlapGeometry) (scale value : Nat) : Prop :=
  ∃ (hat : Std.Array U64 3#usize) (low high hatScale intervalScale n : U64),
    geometry = ⟨hat.val[0].val, hat.val[1].val, hat.val[2].val, low.val, high.val⟩ ∧
    scale = axisScale hatScale.val intervalScale.val ∧
    WingScale hat.val[0].val hat.val[1].val low.val high.val hatScale.val intervalScale.val ∧
    WingScale hat.val[1].val hat.val[2].val low.val high.val hatScale.val intervalScale.val ∧
    average_hat hat low high hatScale intervalScale = ok n ∧ n.val = value

noncomputable def OverlapGeometry.average (geometry : OverlapGeometry) : ℝ :=
  hatAverage geometry.left geometry.peak geometry.right geometry.low geometry.high

theorem stored_average (geometry : OverlapGeometry) (scale value : Nat)
    (stored : StoredAverage geometry scale value) :
    value ≤ scale ∧ (value : ℝ) / scale = geometry.average := by
  obtain ⟨hat, low, high, hatScale, intervalScale, n, geom, denom, left, right, ran, encoded⟩ := stored
  obtain ⟨checked, run, bound, exactVolume⟩ := average_hat_volume hat low high hatScale intervalScale left right
  rw [ran] at run
  cases run
  rw [← encoded, geom, denom]
  exact ⟨bound, exactVolume⟩

/-- Separating a product of independent one-dimensional integrands gives
the product of the three factors used by the registered box pairing. -/
theorem tensor_integral (u v w : ℝ → ℝ) (a b c d e f : ℝ) :
    (∫ x in a..b, ∫ y in c..d, ∫ z in e..f, u x * (v y * w z)) =
      (∫ x in a..b, u x) * (∫ y in c..d, v y) * (∫ z in e..f, w z) := by
  simp_rw [intervalIntegral.integral_const_mul]
  simp_rw [intervalIntegral.integral_mul_const]
  ring

/-- The separable volume pairing of the positive-oriented face reconstruction
and the field edge test. The unit-line-integral edge basis supplies the
normal interval divisor. The face area supplies the transverse divisors. -/
noncomputable def volumeCoefficient (conductor field : GridKnots) (face edge : BoxIndex) : ℝ :=
  if axis face.axis = axis edge.axis then
    (overlapGeometry conductor field face edge 0).average *
    (overlapGeometry conductor field face edge 1).average *
    (overlapGeometry conductor field face edge 2).average
  else 0

def tensorScale (scales : Dimension → Nat) : Nat := scales 0 * scales 1 * scales 2

/-- The slot premise identifies the actual values read from the normal
and transverse tables with the samples on the registered physical grid. -/
def RegisteredPair (measures : Tables) (conductor field : GridKnots)
    (scales : Dimension → Nat) (face edge : BoxIndex) : Prop :=
  axis face.axis = axis edge.axis →
    Indexed measures face edge ∧ ∀ d : Dimension,
      StoredAverage (overlapGeometry conductor field face edge d)
        (scales d) (factor measures face edge d)

private theorem pair_bounds (measures : Tables) (conductor field : GridKnots)
    (scales : Dimension → Nat) (face edge : BoxIndex)
    (registered : RegisteredPair measures conductor field scales face edge)
    (positive : ∀ d, 0 < scales d) (fits : tensorScale scales ≤ U64.max)
    (aligned : axis face.axis = axis edge.axis) :
    factor measures face edge 0 * factor measures face edge 1 ≤ U64.max ∧
      factor measures face edge 0 * factor measures face edge 1 * factor measures face edge 2 ≤ U64.max := by
  have bounded (d : Dimension) :=
    (stored_average _ _ _ ((registered aligned).2 d)).1
  have first := Nat.mul_le_mul (bounded 0) (bounded 1)
  exact ⟨first.trans ((le_scale_right (positive 2)).trans fits),
    (Nat.mul_le_mul first (bounded 2)).trans fits⟩

/-- A checked common denominator and correctly registered table samples
suffice for both native contractions. -/
theorem register_volume (measures : Tables) (conductor field : GridKnots) (scales : Dimension → Nat)
    (faces edges : Slice BoxIndex) (positive : ∀ d, 0 < scales d) (fits : tensorScale scales ≤ U64.max)
    (pairs : ∀ (face : BoxIndex) (_ : face ∈ faces.val) (edge : BoxIndex) (_ : edge ∈ edges.val),
      RegisteredPair measures conductor field scales face edge) : Registered measures faces edges := by
  refine ⟨?_, ?_, ?_⟩
  · intro face fm edge em same
    exact (pairs face fm edge em same).1
  · intro face fm edge em same
    exact (pair_bounds measures conductor field scales face edge (pairs face fm edge em) positive fits same).1
  · intro face fm edge em same
    exact (pair_bounds measures conductor field scales face edge (pairs face fm edge em) positive fits same).2

/-- The captured indexed tensor lookup returns the exact normalized volume
pairing for a registered face/edge pair. The result divides by one common
coefficient denominator, shared by voltage projection and load deposition. -/
theorem weight_volume (measures : Tables) (conductor field : GridKnots)
    (scales : Dimension → Nat) (face edge : BoxIndex)
    (registered : RegisteredPair measures conductor field scales face edge)
    (positive : ∀ d, 0 < scales d) (fits : tensorScale scales ≤ U64.max) :
    ∃ n : U64, weight measures face edge = ok n ∧
      (n.val : ℝ) / tensorScale scales = volumeCoefficient conductor field face edge := by
  obtain ⟨n, ran, value⟩ := weight_execution measures face edge (fun h => (registered h).1)
    (fun h => (pair_bounds measures conductor field scales face edge registered positive fits h).1)
    (fun h => (pair_bounds measures conductor field scales face edge registered positive fits h).2)
  refine ⟨n, ran, ?_⟩
  rw [value]
  by_cases aligned : axis face.axis = axis edge.axis
  · have arithmetic (d : Dimension) := (stored_average _ _ _ ((registered aligned).2 d)).2
    have nonzero (d : Dimension) : (scales d : ℝ) ≠ 0 := by
      exact_mod_cast (positive d).ne'
    rw [numerator, volumeCoefficient, if_pos aligned, if_pos aligned, tensorScale]
    push_cast
    rw [← arithmetic 0, ← arithmetic 1, ← arithmetic 2]
    field_simp [nonzero 0, nonzero 1, nonzero 2]
  · simp [numerator, volumeCoefficient, aligned]

end Max.BoxTransferGeometry

/-- info: 'Max.BoxTransferGeometry.wing_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferGeometry.wing_execution

/-- info: 'Max.BoxTransferGeometry.average_hat_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferGeometry.average_hat_volume

/-- info: 'Max.BoxTransferGeometry.register_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferGeometry.register_volume

/-- info: 'Max.BoxTransferGeometry.weight_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferGeometry.weight_volume
