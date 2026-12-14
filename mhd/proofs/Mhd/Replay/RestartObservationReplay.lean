import Mhd.Generated.RestartObservationReplay
import Mhd.Restart.RestartObservationBounds
import Mhd.Restart.RestartObservationSharedEndpoints

/-!
# Scalar replay for the fixed three-meter restart experiment

An admitted coordinate is a signed word divided by the common positive scale.
Heat numerators decode with the unit `1 / (64 * scale²)`. The physical hull
encloses real restarts, and the separate lifted bound encloses PSD moments.
-/

namespace Mhd.RestartObservationReplay

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.RestartObservation.restart_observation.kernel
open scoped Matrix BigOperators

private theorem i64_fits {n : ℤ} (h : |n| ≤ 2 ^ 62) : I64.min ≤ n ∧ n ≤ I64.max := by
  rw [abs_le] at h
  rw [I64.min_eq, I64.max_eq]
  omega

private theorem add64 (x y : I64) {a b : ℤ} (hx : |x.val| ≤ a) (hy : |y.val| ≤ b)
    (fits : a + b ≤ 2 ^ 62 := by norm_num) :
    ∃ n : I64, x + y = ok n ∧ n.val = x.val + y.val ∧ |n.val| ≤ a + b := by
  have bound := (abs_add_le x.val y.val).trans (add_le_add hx hy)
  have range := i64_fits (bound.trans fits)
  obtain ⟨n, run, value⟩ := spec_imp_exists (I64.add_spec range.1 range.2)
  exact ⟨n, run, value, value ▸ bound⟩

private theorem sub64 (x y : I64) {a b : ℤ} (hx : |x.val| ≤ a) (hy : |y.val| ≤ b)
    (fits : a + b ≤ 2 ^ 62 := by norm_num) :
    ∃ n : I64, x - y = ok n ∧ n.val = x.val - y.val ∧ |n.val| ≤ a + b := by
  have bound : |x.val - y.val| ≤ a + b := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (add_le_add hx (by rwa [abs_neg]))
  have range := i64_fits (bound.trans fits)
  obtain ⟨n, run, value⟩ := spec_imp_exists (I64.sub_spec range.1 range.2)
  exact ⟨n, run, value, value ▸ bound⟩

private theorem mul64 (x y : I64) {a b : ℤ} (hx : |x.val| ≤ a) (hy : |y.val| ≤ b)
    (fits : a * b ≤ 2 ^ 62 := by norm_num) :
    ∃ n : I64, x * y = ok n ∧ n.val = x.val * y.val ∧ |n.val| ≤ a * b := by
  have bound : |x.val * y.val| ≤ a * b := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg y.val) ((abs_nonneg x.val).trans hx)
  have range := i64_fits (bound.trans fits)
  obtain ⟨n, run, value⟩ := spec_imp_exists (I64.mul_spec range.1 range.2)
  exact ⟨n, run, value, value ▸ bound⟩

private theorem widen16 (x : I16) : (IScalar.cast .I64 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I64 x (by decide)

private theorem widen32 (x : I32) : (IScalar.cast .I64 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I64 x (by decide)

private theorem widen64 (x : I64) : (IScalar.cast .I128 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I128 x (by decide)

private theorem widenU16 (x : U16) : (UScalar.hcast .I64 x).val = (x.val : ℤ) := by
  have upper : x.val < 2 ^ 16 := x.bv.isLt
  simpa only [lift, spec_ok] using UScalar.hcast_inBounds_spec .I64 x
    (by rw [IScalar.max_IScalarTy_I64_eq, I64.max_eq]; omega)

private theorem widenU32 (x : U32) : (UScalar.hcast .I64 x).val = (x.val : ℤ) := by
  have upper : x.val < 2 ^ 32 := x.bv.isLt
  simpa only [lift, spec_ok] using UScalar.hcast_inBounds_spec .I64 x
    (by rw [IScalar.max_IScalarTy_I64_eq, I64.max_eq]; omega)

private theorem widenU64 (x : U64) : (UScalar.hcast .I128 x).val = (x.val : ℤ) := by
  have upper : x.val < 2 ^ 64 := x.bv.isLt
  simpa only [lift, spec_ok] using UScalar.hcast_inBounds_spec .I128 x
    (by rw [IScalar.max_IScalarTy_I128_eq, I128.max_eq]; omega)

private theorem i16_bound (x : I16) : |(IScalar.cast .I64 x).val| ≤ 2 ^ 15 := by
  rw [widen16, abs_le]
  exact ⟨x.hmin, x.hmax.le⟩

private theorem i32_bound (x : I32) : |(IScalar.cast .I64 x).val| ≤ 2 ^ 31 := by
  rw [widen32, abs_le]
  exact ⟨x.hmin, x.hmax.le⟩

private theorem u16_bound (x : U16) : |(UScalar.hcast .I64 x).val| ≤ 2 ^ 16 := by
  have upper : x.val < 2 ^ 16 := x.bv.isLt
  rw [widenU16, abs_le]
  omega

private theorem u32_bound (x : U32) : |(UScalar.hcast .I64 x).val| ≤ 2 ^ 32 := by
  have upper : x.val < 2 ^ 32 := x.bv.isLt
  rw [widenU32, abs_le]
  omega

abbrev meterCondition (m scale slack : ℤ) : Prop :=
  scale ^ 2 - slack ≤ m ^ 2 ∧ m ^ 2 ≤ scale ^ 2 + slack

/-- Both meter limits and the signed coordinate square fit for every input. -/
theorem meter_contains_spec (m : I16) (scale : U16) (slack : U32) :
    meter_contains m scale slack = ok (decide (meterCondition m.val scale.val slack.val)) := by
  obtain ⟨squared, sqRun, sqVal, _⟩ := mul64 _ _ (i16_bound m) (i16_bound m)
  obtain ⟨scaleSquared, scaleRun, scaleVal, scaleBound⟩ :=
    mul64 _ _ (u16_bound scale) (u16_bound scale)
  obtain ⟨lower, loRun, loVal, _⟩ := sub64 _ _ scaleBound (u32_bound slack)
  obtain ⟨upper, hiRun, hiVal, _⟩ := add64 _ _ scaleBound (u32_bound slack)
  simp only [meter_contains, lift, bind_tc_ok, sqRun, scaleRun, loRun, hiRun,
    IScalar.le_equiv, sqVal, loVal, hiVal, scaleVal, widen16, widenU16, widenU32,
    meterCondition, pow_two]
  split <;> simp_all

private theorem difference_square (a b : I16) :
    ∃ d n : I64, IScalar.cast .I64 a - IScalar.cast .I64 b = ok d ∧
      d * d = ok n ∧ n.val = (a.val - b.val) ^ 2 ∧ |n.val| ≤ 2 ^ 32 := by
  obtain ⟨d, dRun, dVal, dBound⟩ := sub64 _ _ (i16_bound a) (i16_bound b)
  obtain ⟨n, nRun, nVal, nBound⟩ := mul64 _ _ dBound dBound
  exact ⟨d, n, dRun, nRun, by rw [nVal, dVal, widen16, widen16, pow_two],
    nBound.trans (by norm_num)⟩

def heatNumerator (z0 z1 z2 : ℤ) : ℤ :=
  (z0 - z1) ^ 2 + (z1 - z2) ^ 2 + (z2 - z0) ^ 2

/-- The three squared differences and their sum execute without overflow. -/
theorem owner_heat_spec (z0 z1 z2 : I16) :
    ∃ n : I64, owner_heat z0 z1 z2 = ok n ∧
      n.val = heatNumerator z0.val z1.val z2.val ∧ 0 ≤ n.val ∧ n.val ≤ 3 * 2 ^ 32 := by
  obtain ⟨_, a, ar, asq, av, ab⟩ := difference_square z0 z1
  obtain ⟨_, b, br, bsq, bv, bb⟩ := difference_square z1 z2
  obtain ⟨_, c, cr, csq, cv, cb⟩ := difference_square z2 z0
  obtain ⟨s, sr, sv, sb⟩ := add64 _ _ ab bb
  obtain ⟨n, nr, nv, nb⟩ := add64 _ _ sb cb
  have eq : n.val = heatNumerator z0.val z1.val z2.val := by
    rw [nv, sv, av, bv, cv, heatNumerator]
  refine ⟨n, ?_, eq, ?_, (le_abs_self _).trans (nb.trans (by norm_num))⟩
  · simp only [owner_heat, lift, bind_tc_ok, ar, br, cr, asq, bsq, csq, sr, nr]
  · rw [eq, heatNumerator]
    positivity

/-- The exact integer endpoints fit for every scale and slack word. -/
theorem bound_numerators_spec (scale : U16) (slack : U32) :
    ∃ physical relaxed : I64, bound_numerators scale slack = ok (physical, relaxed) ∧
      physical.val = 8 * ((scale.val : ℤ) ^ 2 + slack.val) ∧
      relaxed.val = 9 * ((scale.val : ℤ) ^ 2 + slack.val) := by
  obtain ⟨s, sr, sv, sb⟩ := mul64 _ _ (u16_bound scale) (u16_bound scale)
  obtain ⟨b, br, bv, bb⟩ := add64 _ _ sb (u32_bound slack)
  have eight : (8#i64 : I64).val = 8 := rfl
  have nine : (9#i64 : I64).val = 9 := rfl
  have bound8 : |(8#i64 : I64).val| ≤ 8 := by rw [eight]; norm_num
  have bound9 : |(9#i64 : I64).val| ≤ 9 := by rw [nine]; norm_num
  obtain ⟨p, pr, pv, _⟩ := mul64 _ _ bound8 bb
  obtain ⟨r, rr, rv, _⟩ := mul64 _ _ bound9 bb
  refine ⟨p, r, ?_, ?_, ?_⟩
  · simp only [bound_numerators, lift, bind_tc_ok, sr, br, pr, rr]
  · rw [pv, eight, bv, sv, pow_two, widenU16, widenU32]
  · rw [rv, nine, bv, sv, pow_two, widenU16, widenU32]

private theorem residual (x y : I64) :
    ∃ n : I128, IScalar.cast .I128 x - IScalar.cast .I128 y = ok n ∧
      n.val = x.val - y.val := by
  have xLo : -(2 : ℤ) ^ 63 ≤ x.val := x.hmin
  have xHi : x.val < (2 : ℤ) ^ 63 := x.hmax
  have yLo : -(2 : ℤ) ^ 63 ≤ y.val := y.hmin
  have yHi : y.val < (2 : ℤ) ^ 63 := y.hmax
  obtain ⟨n, run, value⟩ := spec_imp_exists
    (I128.sub_spec (x := IScalar.cast .I128 x) (y := IScalar.cast .I128 y)
      (by rw [widen64, widen64, I128.min_eq]; omega)
      (by rw [widen64, widen64, I128.max_eq]; omega))
  exact ⟨n, run, by simpa only [widen64] using value⟩

private theorem negative_tolerance (t : U64) :
    ∃ n : I128, (-. UScalar.hcast .I128 t) = ok n ∧ n.val = -(t.val : ℤ) := by
  have h : (UScalar.hcast .I128 t).val ≠ IScalar.min .I128 := by
    rw [widenU64, IScalar.min_IScalarTy_I128_eq, I128.min_eq]
    omega
  obtain ⟨n, run, value⟩ := spec_imp_exists (HNeg.hNeg.step (UScalar.hcast .I128 t) h)
  exact ⟨n, run, by simpa only [widenU64] using value⟩

/-- Wide residual subtraction and negation are total, even for extreme words. -/
theorem interval_verdict_spec (lower upper candidate : I64) (tolerance : U64) :
    interval_verdict lower upper candidate tolerance =
      ok (if -(tolerance.val : ℤ) ≤ lower.val - candidate.val ∧
          upper.val - candidate.val ≤ tolerance.val then
          .Certified
        else if upper.val - candidate.val < -(tolerance.val : ℤ) ∨
          (tolerance.val : ℤ) < lower.val - candidate.val then
          .DefinitelyOutside
        else .Unresolved) := by
  obtain ⟨lo, loRun, loVal⟩ := residual lower candidate
  obtain ⟨hi, hiRun, hiVal⟩ := residual upper candidate
  obtain ⟨neg, negRun, negVal⟩ := negative_tolerance tolerance
  simp only [interval_verdict, lift, bind_tc_ok, loRun, hiRun, negRun, IScalar.le_equiv,
    IScalar.lt_equiv, loVal, hiVal, negVal, widenU64, ite_and, ite_or,
    apply_ite (Result.ok : Verdict → Result Verdict)]

private theorem min64 (x y : I64) {b : ℤ} (hx : |x.val| ≤ b) (hy : |y.val| ≤ b) :
    let n := if y < x then y else x
    n.val = min x.val y.val ∧ |n.val| ≤ b := by
  dsimp only
  split
  · rename_i h
    exact ⟨(min_eq_right ((IScalar.lt_equiv _ _).mp h).le).symm, hy⟩
  · rename_i h
    exact ⟨(min_eq_left (le_of_not_gt (fun lt ↦ h ((IScalar.lt_equiv _ _).mpr lt)))).symm, hx⟩

private theorem max64 (x y : I64) {b : ℤ} (hx : |x.val| ≤ b) (hy : |y.val| ≤ b) :
    let n := if x < y then y else x
    n.val = max x.val y.val ∧ |n.val| ≤ b := by
  dsimp only
  split
  · rename_i h
    exact ⟨(max_eq_right ((IScalar.lt_equiv _ _).mp h).le).symm, hy⟩
  · rename_i h
    exact ⟨(max_eq_left (le_of_not_gt (fun lt ↦ h ((IScalar.lt_equiv _ _).mpr lt)))).symm, hx⟩

def sharedSpan (first second : ℤ) : ℤ :=
  max 0 (max first (first + second)) - min 0 (min first (first + second))

/-- All differences, extrema, and the radius product fit on the full word range. -/
theorem shared_record_spec (p0 p1 q0 q1 : I32) (radius : U32) :
    shared_record p0 p1 q0 q1 radius =
      ok (decide (sharedSpan (p0.val - q0.val) (p1.val - q1.val) ≤ 4 * (radius.val : ℤ))) := by
  obtain ⟨first, firstRun, firstVal, firstBound⟩ := sub64 _ _ (i32_bound p0) (i32_bound q0)
  obtain ⟨second, secondRun, secondVal, secondBound⟩ := sub64 _ _ (i32_bound p1) (i32_bound q1)
  obtain ⟨total, totalRun, totalVal, totalBound⟩ := add64 _ _ firstBound secondBound
  let zero : I64 := 0#i64
  have zeroVal : zero.val = 0 := rfl
  have zeroBound : |zero.val| ≤ 2 ^ 33 := by rw [zeroVal]; norm_num
  have firstBound' : |first.val| ≤ 2 ^ 33 := firstBound.trans (by norm_num)
  have totalBound' : |total.val| ≤ 2 ^ 33 := totalBound.trans (by norm_num)
  let low := if first < zero then first else zero
  let high := if zero < first then first else zero
  let lower := if total < low then total else low
  let upper := if high < total then total else high
  have lo : low.val = min zero.val first.val ∧ |low.val| ≤ 2 ^ 33 :=
    min64 zero first zeroBound firstBound'
  have hi : high.val = max zero.val first.val ∧ |high.val| ≤ 2 ^ 33 :=
    max64 zero first zeroBound firstBound'
  have l : lower.val = min low.val total.val ∧ |lower.val| ≤ 2 ^ 33 :=
    min64 low total lo.2 totalBound'
  have u : upper.val = max high.val total.val ∧ |upper.val| ≤ 2 ^ 33 :=
    max64 high total hi.2 totalBound'
  obtain ⟨span, spanRun, spanVal, _⟩ := sub64 upper lower u.2 l.2
  have four : (4#i64 : I64).val = 4 := rfl
  have bound4 : |(4#i64 : I64).val| ≤ 4 := by rw [four]; norm_num
  obtain ⟨limit, limitRun, limitVal, _⟩ := mul64 _ _ bound4 (u32_bound radius)
  simp only [shared_record, lift, bind_tc_ok, firstRun, secondRun, totalRun, ← apply_ite Result.ok]
  change (do
    let width ← upper - lower
    let bound ← 4#i64 * UScalar.hcast .I64 radius
    ok (decide (width ≤ bound))) = _
  simp only [spanRun, limitRun, bind_tc_ok, IScalar.le_equiv, spanVal, limitVal,
    u.1, l.1, lo.1, hi.1, zeroVal, max_assoc, min_assoc, totalVal, firstVal, secondVal,
    widen32, widenU32, four, sharedSpan, Result.ok.injEq, decide_eq_decide]

open Mhd.RestartObservationBounds

/-- The fixture guards in the Rust wrapper. -/
def ValidFixture (scale : U16) (slack : U32) : Prop :=
  0 < scale.val ∧ slack.val < scale.val ^ 2

/-- The wrapper's squared scale and heat denominator fit in its unsigned arithmetic. -/
theorem denominator_bounds (scale : U16) :
    scale.val ^ 2 < 2 ^ 32 ∧ 64 * scale.val ^ 2 < 2 ^ 38 := by
  have scale_bound : scale.val < 2 ^ 16 := scale.bv.isLt
  have squared := Nat.pow_lt_pow_left scale_bound (n := 2) (by decide)
  norm_num at squared ⊢
  omega

noncomputable section

def noise (scale : U16) (slack : U32) : ℝ :=
  (slack.val : ℝ) / (scale.val : ℝ) ^ 2

def decodeHeat (scale : U16) (numerator : ℤ) : ℝ :=
  (numerator : ℝ) / (64 * (scale.val : ℝ) ^ 2)

def decodeCoordinate (scale : U16) (word : I16) : ℝ := (word.val : ℝ) / scale.val

def signedState (scale : U16) (z0 z1 z2 : I16) : State :=
  ![decodeCoordinate scale z0, decodeCoordinate scale z1, decodeCoordinate scale z2]

private theorem scale_pos {scale : U16} {slack : U32} (h : ValidFixture scale slack) :
    0 < (scale.val : ℝ) := by exact_mod_cast h.1

theorem noise_range {scale : U16} {slack : U32} (h : ValidFixture scale slack) :
    0 ≤ noise scale slack ∧ noise scale slack < 1 := by
  have hp := sq_pos_of_pos (scale_pos h)
  refine ⟨div_nonneg (Nat.cast_nonneg _) hp.le, (div_lt_iff₀ hp).2 ?_⟩
  rw [one_mul]
  exact_mod_cast h.2

/-- A signed coordinate passes the exact closed analog meter condition. -/
theorem meter_decode_iff {scale : U16} {slack : U32} (h : ValidFixture scale slack) (m : I16) :
    meter_contains m scale slack = ok true ↔ Meter (noise scale slack) (decodeCoordinate scale m ^ 2) := by
  have hd := sq_pos_of_pos (scale_pos h)
  have lo : 1 - noise scale slack =
      ((scale.val : ℝ) ^ 2 - slack.val) / (scale.val : ℝ) ^ 2 := by
    rw [noise, sub_div, div_self hd.ne']
  have hi : 1 + noise scale slack =
      ((scale.val : ℝ) ^ 2 + slack.val) / (scale.val : ℝ) ^ 2 := by
    rw [noise, add_div, div_self hd.ne']
  rw [meter_contains_spec, Result.ok.injEq, decide_eq_true_eq, meter_iff, lo, hi,
    decodeCoordinate, div_pow, div_le_div_iff_of_pos_right hd, div_le_div_iff_of_pos_right hd]
  unfold meterCondition
  norm_cast

/-- Three closed coordinate checks imply the physical energy prior as well. -/
theorem signed_admission_iff {scale : U16} {slack : U32} (h : ValidFixture scale slack) (z0 z1 z2 : I16) :
    (meter_contains z0 scale slack = ok true ∧
      meter_contains z1 scale slack = ok true ∧ meter_contains z2 scale slack = ok true) ↔
      Physical (noise scale slack) (signedState scale z0 z1 z2) := by
  simp only [meter_decode_iff h]
  constructor
  · rintro ⟨m0, m1, m2⟩
    have meters : ∀ i, Meter (noise scale slack) (signedState scale z0 z1 z2 i ^ 2) := by
      intro i
      fin_cases i <;> simpa [signedState, Matrix.cons_val_two] using ‹_›
    refine ⟨meters, ?_⟩
    rw [Fin.sum_univ_three]
    linarith only [((meter_iff _ _).mp (meters 0)).2, ((meter_iff _ _).mp (meters 1)).2,
      ((meter_iff _ _).mp (meters 2)).2]
  · intro hz
    exact ⟨hz.1 0, hz.1 1, hz.1 2⟩

/-- The returned signed-word heat decodes to the integrated owner heat. -/
theorem owner_heat_units {scale : U16} {slack : U32} (h : ValidFixture scale slack)
    {z0 z1 z2 : I16} {numerator : I64} (run : owner_heat z0 z1 z2 = ok numerator) :
    decodeHeat scale numerator.val = ownerHeat (signedState scale z0 z1 z2) := by
  obtain ⟨n, returns, value, _⟩ := owner_heat_spec z0 z1 z2
  have same := Result.ok.inj (run.symm.trans returns)
  rw [same, value]
  simp [decodeHeat, heatNumerator, ownerHeat, signedState, decodeCoordinate, Matrix.cons_val_two]
  field_simp [(scale_pos h).ne']

/-- A returned physical witness supplies a single admitted signed restart and its exact heat. -/
theorem admitted_owner_heat {scale : U16} {slack : U32} (h : ValidFixture scale slack)
    {z0 z1 z2 : I16} {numerator : I64}
    (m0 : meter_contains z0 scale slack = ok true) (m1 : meter_contains z1 scale slack = ok true)
    (m2 : meter_contains z2 scale slack = ok true) (run : owner_heat z0 z1 z2 = ok numerator) :
    Physical (noise scale slack) (signedState scale z0 z1 z2) ∧
      decodeHeat scale numerator.val = ownerHeat (signedState scale z0 z1 z2) :=
  ⟨(signed_admission_iff h z0 z1 z2).mp ⟨m0, m1, m2⟩, owner_heat_units h run⟩

/-- Decoding preserves the distinct physical and relaxed upper endpoints. -/
theorem bound_units {scale : U16} {slack : U32} (h : ValidFixture scale slack)
    {physical relaxed : I64} (run : bound_numerators scale slack = ok (physical, relaxed)) :
    decodeHeat scale physical.val = (1 + noise scale slack) / 8 ∧
      decodeHeat scale relaxed.val = 9 * (1 + noise scale slack) / 64 := by
  obtain ⟨p, r, returns, pVal, rVal⟩ := bound_numerators_spec scale slack
  obtain ⟨sameP, sameR⟩ := Prod.mk.inj (Result.ok.inj (run.symm.trans returns))
  rw [sameP, sameR, pVal, rVal]
  constructor
  all_goals
    simp [decodeHeat, noise]
    field_simp [(scale_pos h).ne']
  ring

open Matrix in
private theorem relaxed_lower {ρ : ℝ} {X : Moment} (h : Relaxed ρ X) : 0 ≤ liftedHeat X := by
  let v01 : State := ![1, -1, 0]
  let v12 : State := ![0, 1, -1]
  let v20 : State := ![-1, 0, 1]
  have nonnegative (v : State) : 0 ≤ v ⬝ᵥ (X *ᵥ v) := by
    simpa only [star_trivial] using h.1.dotProduct_mulVec_nonneg v
  have h01 := nonnegative v01
  have h12 := nonnegative v12
  have h20 := nonnegative v20
  simp [v01, v12, v20, liftedHeat, ones, trace, mulVec, dotProduct, Fin.sum_univ_three,
    cons_val_two] at h01 h12 h20 ⊢
  linarith only [h01, h12, h20]

/-- The actual physical and relaxed images have the computed minimum and maximum. -/
theorem computed_hulls {scale : U16} {slack : U32} (h : ValidFixture scale slack)
    {physical relaxed : I64} (run : bound_numerators scale slack = ok (physical, relaxed)) :
    let ρ := noise scale slack
    let p := decodeHeat scale physical.val
    let r := decodeHeat scale relaxed.val
    (∀ z, Physical ρ z → ownerHeat z ∈ Set.Icc 0 p) ∧
    (∃ z, Physical ρ z ∧ ownerHeat z = 0) ∧ (∃ z, Physical ρ z ∧ ownerHeat z = p) ∧
    (∀ X, Relaxed ρ X → liftedHeat X ∈ Set.Icc 0 r) ∧
    (∃ X, Relaxed ρ X ∧ liftedHeat X = 0) ∧ (∃ X, Relaxed ρ X ∧ liftedHeat X = r) := by
  dsimp only
  obtain ⟨physicalUnits, relaxedUnits⟩ := bound_units h run
  have ρ_nonnegative := (noise_range h).1
  have radius_nonnegative : 0 ≤ 1 + noise scale slack := by linarith
  obtain ⟨pBounds, pMin, pMax, rUpper, rMax⟩ := noisy_endpoints
    (B := Real.sqrt (1 + noise scale slack)) ρ_nonnegative (Real.sqrt_nonneg _)
    (Real.sq_sqrt radius_nonnegative)
  rw [Real.sq_sqrt radius_nonnegative] at pBounds pMax rUpper rMax
  rw [physicalUnits, relaxedUnits]
  refine ⟨pBounds, pMin, pMax, fun X hX ↦ ⟨relaxed_lower hX, rUpper X hX⟩, ?_, rMax⟩
  obtain ⟨z, hz, heat⟩ := pMin
  obtain ⟨rel, relHeat⟩ := physical_lifts hz
  exact ⟨Matrix.vecMulVec z z, rel, relHeat.trans heat⟩

/-- Even over real physical states, the optimizer of the PSD lift is above the physical hull. -/
theorem relaxed_upper_gap {scale : U16} {slack : U32} (h : ValidFixture scale slack)
    {physical relaxed : I64} (run : bound_numerators scale slack = ok (physical, relaxed))
    {z : State} (hz : Physical (noise scale slack) z) :
    ownerHeat z < decodeHeat scale relaxed.val := by
  have enclosed : ownerHeat z ≤ decodeHeat scale physical.val := ((computed_hulls h run).1 z hz).2
  obtain ⟨physicalUnits, relaxedUnits⟩ := bound_units h run
  linarith only [enclosed, physicalUnits, relaxedUnits, (noise_range h).1]

private theorem disjoint_intervals {lo hi a b : ℝ} (ordered : lo ≤ hi) (bandOrdered : a ≤ b) :
    Disjoint (Set.Icc lo hi) (Set.Icc a b) ↔ hi < a ∨ b < lo := by
  rw [Set.disjoint_iff_inter_eq_empty, Set.Icc_inter_Icc, Set.Icc_eq_empty_iff]
  simp only [le_inf_iff, sup_le_iff, ordered, bandOrdered, true_and, and_true, not_and_or, not_le]

/-- A closed hull is contained, strictly disjoint, or overlaps without containment. -/
theorem interval_verdict_units {scale : U16} {slack : U32} (h : ValidFixture scale slack)
    (lower upper candidate : I64) (tolerance : U64) (ordered : lower.val ≤ upper.val) :
    let lo := decodeHeat scale lower.val
    let hi := decodeHeat scale upper.val
    let s := decodeHeat scale candidate.val
    let t := decodeHeat scale tolerance.val
    let hull := Set.Icc lo hi
    let band := Set.Icc (s - t) (s + t)
    (interval_verdict lower upper candidate tolerance = ok .Certified ↔ hull ⊆ band) ∧
    (interval_verdict lower upper candidate tolerance = ok .DefinitelyOutside ↔ Disjoint hull band) ∧
    (interval_verdict lower upper candidate tolerance = ok .Unresolved ↔
      ¬ hull ⊆ band ∧ ¬ Disjoint hull band) := by
  dsimp only
  have hd : 0 < 64 * (scale.val : ℝ) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_pos (scale_pos h))
  have hullOrdered : decodeHeat scale lower.val ≤ decodeHeat scale upper.val :=
    (div_le_div_iff_of_pos_right hd).2 (by exact_mod_cast ordered)
  have nonnegative : 0 ≤ decodeHeat scale tolerance.val := div_nonneg (by positivity) hd.le
  have bandOrdered : decodeHeat scale candidate.val - decodeHeat scale tolerance.val ≤
      decodeHeat scale candidate.val + decodeHeat scale tolerance.val := by linarith
  have contained :
      (-(tolerance.val : ℤ) ≤ lower.val - candidate.val ∧
        upper.val - candidate.val ≤ tolerance.val) ↔
      Set.Icc (decodeHeat scale lower.val) (decodeHeat scale upper.val) ⊆
        Set.Icc (decodeHeat scale candidate.val - decodeHeat scale tolerance.val)
          (decodeHeat scale candidate.val + decodeHeat scale tolerance.val) := by
    rw [Set.Icc_subset_Icc_iff hullOrdered]
    simp only [decodeHeat, ← sub_div, ← add_div, div_le_div_iff_of_pos_right hd]
    norm_cast
    omega
  have outside :
      (upper.val - candidate.val < -(tolerance.val : ℤ) ∨
        (tolerance.val : ℤ) < lower.val - candidate.val) ↔
      Disjoint (Set.Icc (decodeHeat scale lower.val) (decodeHeat scale upper.val))
        (Set.Icc (decodeHeat scale candidate.val - decodeHeat scale tolerance.val)
          (decodeHeat scale candidate.val + decodeHeat scale tolerance.val)) := by
    rw [disjoint_intervals hullOrdered bandOrdered]
    simp only [decodeHeat, ← sub_div, ← add_div, div_lt_div_iff_of_pos_right hd]
    norm_cast
    omega
  rw [interval_verdict_spec, ← contained, ← outside]
  have exclusive :
      (-(tolerance.val : ℤ) ≤ lower.val - candidate.val ∧
        upper.val - candidate.val ≤ tolerance.val) →
      ¬ (upper.val - candidate.val < -(tolerance.val : ℤ) ∨
        (tolerance.val : ℤ) < lower.val - candidate.val) := by omega
  simp only [Result.ok.injEq]
  split
  · rename_i inside
    simp [inside, exclusive inside]
  · rename_i notInside
    split <;> simp_all

private theorem mem_band {x s t : ℝ} : x ∈ Set.Icc (s - t) (s + t) ↔ |x - s| ≤ t := by
  rw [Set.mem_Icc, abs_le]
  constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]

/-- The physical hull certifies exactly the queries meeting universal physical tolerance. -/
theorem certified_physical_iff {scale : U16} {slack : U32} (h : ValidFixture scale slack)
    {physical relaxed : I64} (run : bound_numerators scale slack = ok (physical, relaxed))
    (candidate : I64) (tolerance : U64) :
    interval_verdict 0#i64 physical candidate tolerance = ok .Certified ↔
      ∀ z, Physical (noise scale slack) z →
        |ownerHeat z - decodeHeat scale candidate.val| ≤ decodeHeat scale tolerance.val := by
  obtain ⟨enclosed, ⟨z0, admissible0, heat0⟩, ⟨z1, admissible1, heat1⟩, _⟩ := computed_hulls h run
  have upper_nonneg : 0 ≤ decodeHeat scale physical.val := by
    simpa only [heat0] using (enclosed z0 admissible0).2
  have hd : 0 < 64 * (scale.val : ℝ) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_pos (scale_pos h))
  have zeroVal : (0#i64 : I64).val = 0 := rfl
  have zeroHeat : decodeHeat scale (0#i64 : I64).val = 0 := by simp [decodeHeat, zeroVal]
  have ordered : (0#i64 : I64).val ≤ physical.val := by
    have realNonnegative : 0 ≤ (physical.val : ℝ) :=
      (div_le_div_iff_of_pos_right hd).mp (by simpa [decodeHeat] using upper_nonneg)
    rw [zeroVal]
    exact_mod_cast realNonnegative
  rw [(interval_verdict_units h _ _ _ _ ordered).1, zeroHeat, Set.Icc_subset_Icc_iff upper_nonneg]
  constructor
  · intro included z hz
    obtain ⟨lo, hi⟩ := enclosed z hz
    exact mem_band.mp (Set.mem_Icc.mpr
      ⟨included.1.trans lo, hi.trans included.2⟩)
  · intro universal
    have at0 := mem_band.mpr (universal z0 admissible0)
    have at1 := mem_band.mpr (universal z1 admissible1)
    rw [heat0] at at0
    rw [heat1] at at1
    exact ⟨(Set.mem_Icc.mp at0).1, (Set.mem_Icc.mp at1).2⟩

/-- A checked signed restart refutes the query exactly on strict violation of its closed tolerance. -/
theorem admitted_owner_refutation {scale : U16} {slack : U32} (h : ValidFixture scale slack)
    {z0 z1 z2 : I16} {numerator : I64} (candidate : I64) (tolerance : U64)
    (m0 : meter_contains z0 scale slack = ok true) (m1 : meter_contains z1 scale slack = ok true)
    (m2 : meter_contains z2 scale slack = ok true) (run : owner_heat z0 z1 z2 = ok numerator) :
    Physical (noise scale slack) (signedState scale z0 z1 z2) ∧
      (interval_verdict numerator numerator candidate tolerance = ok .DefinitelyOutside ↔
        decodeHeat scale tolerance.val <
          |ownerHeat (signedState scale z0 z1 z2) - decodeHeat scale candidate.val|) := by
  obtain ⟨admitted, heat⟩ := admitted_owner_heat h m0 m1 m2 run
  refine ⟨admitted, ?_⟩
  rw [(interval_verdict_units h numerator numerator candidate tolerance le_rfl).2.1,
    Set.Icc_self, Set.disjoint_singleton_left, heat, mem_band, not_le]

open Mhd.RestartObservationSharedEndpoints in
/-- A successful span comparison gives a whole common analog report at any positive tick unit. -/
theorem shared_record_decode_iff (p0 p1 q0 q1 : I32) (radius : U32) {tick : ℝ} (h : 0 < tick) :
    shared_record p0 p1 q0 q1 radius = ok true ↔
      CommonRecord ((radius.val : ℝ) * tick)
        ((p0.val : ℝ) * tick, (p1.val : ℝ) * tick)
        ((q0.val : ℝ) * tick, (q1.val : ℝ) * tick) := by
  have scale_span (a b : ℝ) :
      cumulativeSpan (a * tick) (b * tick) = cumulativeSpan a b * tick := by
    simp only [cumulativeSpan, sub_mul, max_mul_of_nonneg _ _ h.le, min_mul_of_nonneg _ _ h.le,
      add_mul, zero_mul]
  rw [shared_record_spec, Result.ok.injEq, decide_eq_true_eq, commonRecord_iff_span]
  change _ ↔ cumulativeSpan ((p0.val : ℝ) * tick - (q0.val : ℝ) * tick)
    ((p1.val : ℝ) * tick - (q1.val : ℝ) * tick) ≤ 4 * ((radius.val : ℝ) * tick)
  rw [← sub_mul, ← sub_mul, scale_span, ← mul_assoc, mul_le_mul_iff_of_pos_right h]
  unfold cumulativeSpan sharedSpan
  norm_cast

end

/-- The exact midpoint contains the physical hull, while the PSD bound extends past it. -/
theorem exact_midpoint_words :
    bound_numerators 1#u16 0#u32 = ok (8#i64, 9#i64) ∧
      interval_verdict 0#i64 8#i64 4#i64 4#u64 = ok .Certified ∧
      interval_verdict 0#i64 9#i64 4#i64 4#u64 = ok .Unresolved :=
  ⟨rfl, rfl, rfl⟩

/-- The two signed corners reach both physical endpoints for the positive-noise record. -/
theorem positive_noise_words :
    meter_contains 13#i16 12#u16 25#u32 = ok true ∧
      meter_contains (-13)#i16 12#u16 25#u32 = ok true ∧
      bound_numerators 12#u16 25#u32 = ok (1352#i64, 1521#i64) ∧
      owner_heat 13#i16 13#i16 13#i16 = ok 0#i64 ∧
      owner_heat 13#i16 13#i16 (-13)#i16 = ok 1352#i64 ∧
      interval_verdict 0#i64 1352#i64 676#i64 676#u64 = ok .Certified ∧
      interval_verdict 0#i64 1521#i64 676#i64 676#u64 = ok .Unresolved ∧
      interval_verdict 1352#i64 1352#i64 676#i64 675#u64 = ok .DefinitelyOutside :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- With ticks of 1/24, both marginal overlaps pass at radius 1/12 and joint contact is at 1/8. -/
theorem quarter_record_words :
    shared_record 6#i32 0#i32 0#i32 0#i32 2#u32 = ok true ∧
      shared_record 0#i32 6#i32 0#i32 0#i32 2#u32 = ok true ∧
      shared_record 6#i32 6#i32 0#i32 0#i32 2#u32 = ok false ∧
      shared_record 6#i32 6#i32 0#i32 0#i32 3#u32 = ok true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- info: 'Mhd.RestartObservationReplay.meter_contains_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms meter_contains_spec

/-- info: 'Mhd.RestartObservationReplay.owner_heat_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms owner_heat_spec

/-- info: 'Mhd.RestartObservationReplay.bound_numerators_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bound_numerators_spec

/-- info: 'Mhd.RestartObservationReplay.interval_verdict_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms interval_verdict_spec

/-- info: 'Mhd.RestartObservationReplay.shared_record_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shared_record_spec

/-- info: 'Mhd.RestartObservationReplay.denominator_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms denominator_bounds

/-- info: 'Mhd.RestartObservationReplay.signed_admission_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_admission_iff

/-- info: 'Mhd.RestartObservationReplay.admitted_owner_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms admitted_owner_heat

/-- info: 'Mhd.RestartObservationReplay.computed_hulls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms computed_hulls

/-- info: 'Mhd.RestartObservationReplay.relaxed_upper_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms relaxed_upper_gap

/-- info: 'Mhd.RestartObservationReplay.interval_verdict_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms interval_verdict_units

/-- info: 'Mhd.RestartObservationReplay.certified_physical_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certified_physical_iff

/-- info: 'Mhd.RestartObservationReplay.admitted_owner_refutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms admitted_owner_refutation

/-- info: 'Mhd.RestartObservationReplay.shared_record_decode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shared_record_decode_iff

/-- info: 'Mhd.RestartObservationReplay.exact_midpoint_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_midpoint_words

/-- info: 'Mhd.RestartObservationReplay.positive_noise_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_noise_words

/-- info: 'Mhd.RestartObservationReplay.quarter_record_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quarter_record_words

end Mhd.RestartObservationReplay
