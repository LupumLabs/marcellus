import Navier.Stokes3PiPilot.PhaseNormalization

open Aeneas Aeneas.Std Result NavierStokes3PiPilot
open Aeneas.Std.WP
open Navier.FreeSurface.PhaseSource (arrayWord array_read)

namespace Navier.Stokes3PiPilot

set_option autoImplicit false

open cartesian.stokes3.certificate.observation.row

local notation "T" => (281474976710656 : ℝ)
local notation "Capacity" => cartesian.stokes3.certificate.CertificateRefusal.Capacity
local notation "divideInterval" => cartesian.stokes3.certificate.observation.row.over

private theorem read_first {α : Type} (words : Array α 2#usize) :
    Array.index_usize words 0#usize = ok (arrayWord words 0) :=
  array_read words 0#usize (by decide)

private theorem read_second {α : Type} (words : Array α 2#usize) :
    Array.index_usize words 1#usize = ok (arrayWord words 1) :=
  array_read words 1#usize (by decide)

private theorem pair_first {α : Type} (a b : α) :
    arrayWord (Array.make 2#usize [a, b]) 0 = a := rfl

private theorem pair_second {α : Type} (a b : α) :
    arrayWord (Array.make 2#usize [a, b]) 1 = b := rfl

private theorem lower_divisor (a dl du : Std.I128) :
    (if a ≥ 0#i128 then ok du else ok dl) =
      ok (if 0 ≤ a.val then du else dl) := by
  have zero : (0#i128).val = 0 := by decide
  have same : a ≥ 0#i128 ↔ 0 ≤ a.val := by
    change (0#i128).val ≤ a.val ↔ 0 ≤ a.val
    rw [zero]
  by_cases sign : 0 ≤ a.val
  · simp only [if_pos (same.mpr sign), if_pos sign]
  · simp only [if_neg (mt same.mp sign), if_neg sign]

private theorem quotient_lower (a dl du : Std.I128) (x d : ℝ)
    (lowerX : (a.val : ℝ) ≤ x) (positive : 0 < (dl.val : ℝ))
    (lowerD : (dl.val : ℝ) ≤ d) (upperD : d ≤ (du.val : ℝ)) :
    (a.val : ℝ) / ((if 0 ≤ a.val then du else dl).val : ℝ) ≤ x / d := by
  have dPositive := positive.trans_le lowerD
  have compare : (a.val : ℝ) / ((if 0 ≤ a.val then du else dl).val : ℝ) ≤
      (a.val : ℝ) / d := by
    by_cases sign : 0 ≤ a.val
    · rw [if_pos sign]
      apply (div_le_div_iff₀ (dPositive.trans_le upperD) dPositive).mpr
      exact mul_le_mul_of_nonneg_left upperD (by exact_mod_cast sign)
    · rw [if_neg sign]
      apply (div_le_div_iff₀ positive dPositive).mpr
      exact mul_le_mul_of_nonpos_left lowerD (by exact_mod_cast (le_of_not_ge sign))
  exact compare.trans (div_le_div_of_nonneg_right lowerX dPositive.le)

private theorem quotient_upper (b dl du : Std.I128) (x d : ℝ)
    (upperX : x ≤ (b.val : ℝ)) (positive : 0 < (dl.val : ℝ))
    (lowerD : (dl.val : ℝ) ≤ d) (upperD : d ≤ (du.val : ℝ)) :
    x / d ≤ (b.val : ℝ) / ((if 0 ≤ b.val then dl else du).val : ℝ) := by
  have dPositive := positive.trans_le lowerD
  apply (div_le_div_of_nonneg_right upperX dPositive.le).trans
  by_cases sign : 0 ≤ b.val
  · rw [if_pos sign]
    apply (div_le_div_iff₀ dPositive positive).mpr
    exact mul_le_mul_of_nonneg_left lowerD (by exact_mod_cast sign)
  · rw [if_neg sign]
    apply (div_le_div_iff₀ dPositive (dPositive.trans_le upperD)).mpr
    exact mul_le_mul_of_nonpos_left upperD (by exact_mod_cast (le_of_not_ge sign))

/-- The emitted division encloses the real quotient of two intervals when
the denominator interval is strictly positive. -/
theorem over_encloses (a b dl du : Std.I128) (x d : ℝ)
    (lowerX : (a.val : ℝ) ≤ x) (upperX : x ≤ (b.val : ℝ))
    (positive : 0 < (dl.val : ℝ)) (lowerD : (dl.val : ℝ) ≤ d) (upperD : d ≤ (du.val : ℝ)) :
    ∃ lo hi : Std.I128,
      divideInterval (Array.make 2#usize [a, b]) (Array.make 2#usize [dl, du]) =
        ok (Array.make 2#usize [lo, hi]) ∧
      (lo.val : ℝ) ≤ x / d ∧ x / d ≤ (hi.val : ℝ) := by
  let lower := if 0 ≤ a.val then du else dl
  let upper := if 0 ≤ b.val then dl else du
  have dlPositive : 0 < dl.val := by exact_mod_cast positive
  have duPositive : 0 < du.val := by exact_mod_cast positive.trans_le (lowerD.trans upperD)
  have lowerPositive : 0 < lower.val := by dsimp only [lower]; split <;> assumption
  have upperPositive : 0 < upper.val := by dsimp only [upper]; split <;> assumption
  obtain ⟨lo, floor, loBound, _⟩ := floor_div_total a lower lowerPositive
  obtain ⟨hi, ceil, _, hiBound⟩ := ceil_div_total b upper upperPositive
  have lowerReal : 0 < (lower.val : ℝ) := by exact_mod_cast lowerPositive
  have upperReal : 0 < (upper.val : ℝ) := by exact_mod_cast upperPositive
  refine ⟨lo, hi, ?_, ?_, ?_⟩
  · simp only [cartesian.stokes3.certificate.observation.row.over, read_first, read_second,
      pair_first, pair_second, bind_tc_ok, lower_divisor]
    change (do let l ← kernel.floor_div a lower; let h ← kernel.ceil_div b upper
               ok (Array.make 2#usize [l, h])) = _
    simp only [floor, ceil, bind_tc_ok]
  · exact ((le_div_iff₀ lowerReal).mpr (by exact_mod_cast loBound)).trans
      (quotient_lower a dl du x d lowerX positive lowerD upperD)
  · exact (quotient_upper b dl du x d upperX positive lowerD upperD).trans
      ((div_le_iff₀ upperReal).mpr (by exact_mod_cast hiBound))

/-- info: 'Navier.Stokes3PiPilot.over_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms over_encloses

local notation "timesCall" =>
  sinc_fixed.closure_1.Insts.CoreOpsFunctionFnPairI128I128ResultI128CertificateRefusal.call

private noncomputable def product_then {α : Type} (x y : Std.I128)
    (next : Std.I128 → Result (core.result.Result α cartesian.stokes3.certificate.CertificateRefusal)) :
    Result (core.result.Result α cartesian.stokes3.certificate.CertificateRefusal) := do
  let res ← timesCall () (x, y)
  let branch ← core.result.Result.Insts.CoreOpsTry.branch res
  match branch with
  | .Continue product => next product
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
      (core.convert.FromSame cartesian.stokes3.certificate.CertificateRefusal) residual

private theorem product_then_eq {α : Type} (x y : Std.I128)
    (next : Std.I128 → Result (core.result.Result α cartesian.stokes3.certificate.CertificateRefusal)) :
    product_then x y next =
      match Std.I128.checked_mul x y with
      | some z => next z
      | none => ok (.Err Capacity) := by
  unfold product_then
  have timesEquation :
      timesCall () (x, y) =
        match Std.I128.checked_mul x y with
        | some z => ok (.Ok z)
        | none => ok (.Err Capacity) := by
    unfold sinc_fixed.closure_1.Insts.CoreOpsFunctionFnPairI128I128ResultI128CertificateRefusal.call
    change
      NavierStokes3PiPilot.core.option.Option.ok_or_else
        sinc_fixed.closure.Insts.CoreOpsFunctionFnOnceTupleCertificateRefusal (Std.I128.checked_mul x y) () =
      _
    cases Std.I128.checked_mul x y <;> rfl
  rw [timesEquation]
  cases Std.I128.checked_mul x y <;> rfl

private theorem product_success {α : Type} (x y : Std.I128)
    (next : Std.I128 → Result (core.result.Result α cartesian.stokes3.certificate.CertificateRefusal))
    (returned : α) (success : product_then x y next = ok (.Ok returned)) :
    ∃ z : Std.I128, z.val = x.val * y.val ∧ next z = ok (.Ok returned) := by
  have checked := Std.I128.checked_mul_bv_spec x y
  rw [product_then_eq] at success
  revert success
  cases test : Std.I128.checked_mul x y with
  | none =>
    intro success
    cases success
  | some z =>
    intro success
    unfold Std.I128.checked_mul at test
    rw [test] at checked
    exact ⟨z, checked.2.2.1, success⟩

/-- Enclosure stated using the two machine words returned by the sinc checker. -/
def SincContains (interval : Array Std.I64 2#usize) (value : ℝ) : Prop :=
  ((arrayWord interval 0).val : ℝ) / T ≤ value ∧
    value ≤ ((arrayWord interval 1).val : ℝ) / T

private theorem narrow_cast (x : Std.I128)
    (fits : IScalar.inBounds .I64 x.val) :
    ∃ w : Std.I64,
      I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from x = ok (.Ok w) ∧
      w.val = x.val := by
  have spec := IScalar.tryMkOpt_eq .I64 x.val
  cases call : IScalar.tryMkOpt .I64 x.val with
  | none =>
    rw [call] at spec
    exact (spec fits).elim
  | some w =>
    rw [call] at spec
    exact ⟨w, by simp only [I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from, call], spec.1⟩

private theorem narrow_exact (lo hi : Std.I128)
    (loFits : IScalar.inBounds .I64 lo.val) (hiFits : IScalar.inBounds .I64 hi.val) :
    ∃ l h : Std.I64,
      narrow (Array.make 2#usize [lo, hi]) = ok (.Ok (Array.make 2#usize [l, h])) ∧
      l.val = lo.val ∧ h.val = hi.val := by
  obtain ⟨l, lower, lValue⟩ := narrow_cast lo loFits
  obtain ⟨h, upper, hValue⟩ := narrow_cast hi hiFits
  refine ⟨l, h, ?_, lValue, hValue⟩
  simp only [narrow, read_first, read_second, pair_first, pair_second, bind_tc_ok, lower, upper,
    NavierStokes3PiPilot.core.result.Result.map_err,
    NavierFreeSurfaceResponsePiecewiseChargeSource.core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch]

private theorem clip_lower_call (a b : Std.I128) :
    NavierStokes3PiPilot.core.cmp.Ord.max.default core.cmp.OrdI128 a b =
      ok (core.cmp.impls.OrdI128.max a b) := by
  simp [NavierStokes3PiPilot.core.cmp.Ord.max.default, Aeneas.Std.core.cmp.Ord.max.default,
    Aeneas.Std.core.cmp.Ord.max_body, core.cmp.impls.PartialOrdI128.lt,
    core.cmp.impls.OrdI128.max]
  split_ifs <;> rfl

private theorem clip_upper_call (a b : Std.I128) :
    core.cmp.Ord.min.trait_default core.cmp.OrdI128 a b =
      ok (core.cmp.impls.OrdI128.min a b) := by
  simp [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default, core.cmp.Ord.min_body,
    core.cmp.impls.PartialOrdI128.lt, core.cmp.impls.OrdI128.min]
  split_ifs <;> rfl

private theorem clipped_fits (w : Std.I128) (lower : -T ≤ (w.val : ℝ)) (upper : (w.val : ℝ) ≤ T) :
    IScalar.inBounds .I64 w.val := by
  have low : -(281474976710656 : ℤ) ≤ w.val := by exact_mod_cast lower
  have high : w.val ≤ (281474976710656 : ℤ) := by exact_mod_cast upper
  unfold IScalar.inBounds
  norm_num
  omega

private theorem finish_encloses (lo hi : Std.I128) (scaled : ℝ)
    (lower : (lo.val : ℝ) ≤ scaled) (upper : scaled ≤ (hi.val : ℝ))
    (range : |scaled| ≤ T) :
    ∃ out,
      (do
        let neg ← -. (281474976710656#i128)
        let l ← NavierStokes3PiPilot.core.cmp.Ord.max.default core.cmp.OrdI128 lo neg
        let h ← core.cmp.Ord.min.trait_default core.cmp.OrdI128 hi (281474976710656#i128)
        narrow (Array.make 2#usize [l, h])) = ok (.Ok out) ∧
      SincContains out (scaled / T) := by
  have scaleValue : (281474976710656#i128).val = (281474976710656 : ℤ) := by decide
  have notMin : (281474976710656#i128).val ≠ IScalar.min .I128 := by scalar_tac
  obtain ⟨neg, negated, negValue⟩ :=
    spec_imp_exists (HNeg.hNeg.step (281474976710656#i128) notMin)
  let l := core.cmp.impls.OrdI128.max lo neg
  let h := core.cmp.impls.OrdI128.min hi (281474976710656#i128)
  have lValue : (l.val : ℝ) = max (lo.val : ℝ) (-T) := by
    simp only [l, core.cmp.impls.OrdI128.max_val, negValue, scaleValue,
      Int.cast_max, Int.cast_neg, Int.cast_ofNat]
  have hValue : (h.val : ℝ) = min (hi.val : ℝ) T := by
    simp only [h, core.cmp.impls.OrdI128.min_val, scaleValue, Int.cast_min, Int.cast_ofNat]
  obtain ⟨lowRange, highRange⟩ := abs_le.mp range
  have lBound : (l.val : ℝ) ≤ scaled := by
    rw [lValue]
    exact max_le lower lowRange
  have hBound : scaled ≤ (h.val : ℝ) := by
    rw [hValue]
    exact le_min upper highRange
  have lFits := clipped_fits l (by rw [lValue]; exact le_max_right _ _) (lBound.trans highRange)
  have hFits := clipped_fits h (lowRange.trans hBound) (by rw [hValue]; exact min_le_right _ _)
  obtain ⟨l', h', narrowed, lExact, hExact⟩ := narrow_exact l h lFits hFits
  refine ⟨Array.make 2#usize [l', h'], ?_, ?_, ?_⟩
  · rw [negated]
    simp only [bind_tc_ok, clip_lower_call, clip_upper_call]
    exact narrowed
  · rw [pair_first, lExact]
    exact div_le_div_of_nonneg_right lBound (by norm_num)
  · rw [pair_second, hExact]
    exact div_le_div_of_nonneg_right hBound (by norm_num)

private theorem scale_call : kernel.ONE = ok (281474976710656#i128) := by
  rw [kernel.ONE, kernel.FRACTION]
  rfl

private theorem widened_u64 (n : Std.U64) :
    ∃ wide : Std.I128, I128.Insts.CoreConvertFromU64.from n = ok wide ∧
      wide.val = (n.val : ℤ) := by
  let wide := UScalar.hcast .I128 n
  have bounded : n.val ≤ IScalar.max .I128 := by scalar_tac
  exact ⟨wide, rfl, by
    simpa only [wide, lift, spec_ok] using UScalar.hcast_inBounds_spec .I128 n bounded⟩

private theorem sinc_tail_equation (wideSize : Std.I128) (p q : Std.U64)
    (pi : Array Std.I128 2#usize) (phase : Array (Array Std.I128 2#usize) 2#usize) :
    sinc_tail wideSize p q pi phase = (
      let sine := arrayWord phase 1
      let one := 281474976710656#i128
      product_then (arrayWord pi 0) wideSize fun scaleLow =>
        product_then (arrayWord pi 1) wideSize fun scaleHigh =>
          product_then (arrayWord sine 0) one fun sinLow =>
            product_then (arrayWord sine 1) one fun sinHigh => do
              let first ← divideInterval (Array.make 2#usize [sinLow, sinHigh])
                (Array.make 2#usize [scaleLow, scaleHigh])
              let qWide ← I128.Insts.CoreConvertFromU64.from q
              let pWide ← I128.Insts.CoreConvertFromU64.from p
              product_then (arrayWord first 0) qWide fun low =>
                product_then (arrayWord first 1) qWide fun high => do
                  let second ← divideInterval (Array.make 2#usize [low, high])
                    (Array.make 2#usize [pWide, pWide])
                  let neg ← -. one
                  let l ← NavierStokes3PiPilot.core.cmp.Ord.max.default core.cmp.OrdI128
                    (arrayWord second 0) neg
                  let h ← core.cmp.Ord.min.trait_default core.cmp.OrdI128 (arrayWord second 1) one
                  narrow (Array.make 2#usize [l, h])) := by
  simp only [sinc_tail, product_then, read_first, read_second, scale_call, bind_tc_ok]
  rfl

private theorem first_quotient
    (piLow piHigh size sinLow sinHigh denomLow denomHigh numLow numHigh : Std.I128)
    (sine : ℝ) (sizePositive : 0 < (size.val : ℝ))
    (piPositive : 0 < (piLow.val : ℝ)) (piLower : (piLow.val : ℝ) / T ≤ Real.pi)
    (piUpper : Real.pi ≤ (piHigh.val : ℝ) / T)
    (sineLower : (sinLow.val : ℝ) / T ≤ sine) (sineUpper : sine ≤ (sinHigh.val : ℝ) / T)
    (dlValue : denomLow.val = piLow.val * size.val)
    (duValue : denomHigh.val = piHigh.val * size.val)
    (nlValue : numLow.val = sinLow.val * (281474976710656 : ℤ))
    (nuValue : numHigh.val = sinHigh.val * (281474976710656 : ℤ)) :
    ∃ l h : Std.I128,
      divideInterval (Array.make 2#usize [numLow, numHigh])
        (Array.make 2#usize [denomLow, denomHigh]) = ok (Array.make 2#usize [l, h]) ∧
      (l.val : ℝ) ≤ sine * T / (Real.pi * (size.val : ℝ)) ∧
      sine * T / (Real.pi * (size.val : ℝ)) ≤ (h.val : ℝ) := by
  have scalePositive : 0 < T := by norm_num
  have lowerNum : (numLow.val : ℝ) ≤ sine * T * T := by
    rw [nlValue, Int.cast_mul, Int.cast_ofNat]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ scalePositive).mp sineLower) scalePositive.le
  have upperNum : sine * T * T ≤ (numHigh.val : ℝ) := by
    rw [nuValue, Int.cast_mul, Int.cast_ofNat]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ scalePositive).mp sineUpper) scalePositive.le
  have denomPositive : 0 < (denomLow.val : ℝ) := by
    rw [dlValue, Int.cast_mul]
    exact mul_pos piPositive sizePositive
  have lowerDenom : (denomLow.val : ℝ) ≤ Real.pi * (size.val : ℝ) * T := by
    rw [dlValue, Int.cast_mul]
    have bound := mul_le_mul_of_nonneg_right ((div_le_iff₀ scalePositive).mp piLower)
      sizePositive.le
    calc
      _ ≤ Real.pi * T * (size.val : ℝ) := bound
      _ = _ := by ring
  have upperDenom : Real.pi * (size.val : ℝ) * T ≤ (denomHigh.val : ℝ) := by
    rw [duValue, Int.cast_mul]
    have bound := mul_le_mul_of_nonneg_right ((le_div_iff₀ scalePositive).mp piUpper)
      sizePositive.le
    calc
      _ = Real.pi * T * (size.val : ℝ) := by ring
      _ ≤ _ := bound
  obtain ⟨lo, hi, called, lower, upper⟩ := over_encloses numLow numHigh denomLow denomHigh _ _
    lowerNum upperNum denomPositive lowerDenom upperDenom
  have cancel : sine * T * T / (Real.pi * (size.val : ℝ) * T) =
      sine * T / (Real.pi * (size.val : ℝ)) := by
    exact mul_div_mul_right _ _ scalePositive.ne'
  rw [cancel] at lower upper
  exact ⟨lo, hi, called, lower, upper⟩

private theorem second_quotient (lo hi p q numLow numHigh : Std.I128) (x : ℝ)
    (pPositive : 0 < (p.val : ℝ)) (qPositive : 0 < (q.val : ℝ))
    (xLower : (lo.val : ℝ) ≤ x) (xUpper : x ≤ (hi.val : ℝ))
    (nlValue : numLow.val = lo.val * q.val) (nuValue : numHigh.val = hi.val * q.val) :
    ∃ l h : Std.I128,
      divideInterval (Array.make 2#usize [numLow, numHigh]) (Array.make 2#usize [p, p]) =
        ok (Array.make 2#usize [l, h]) ∧
      (l.val : ℝ) ≤ x * (q.val : ℝ) / (p.val : ℝ) ∧
      x * (q.val : ℝ) / (p.val : ℝ) ≤ (h.val : ℝ) := by
  have lower : (numLow.val : ℝ) ≤ x * (q.val : ℝ) := by
    rw [nlValue, Int.cast_mul]
    exact mul_le_mul_of_nonneg_right xLower qPositive.le
  have upper : x * (q.val : ℝ) ≤ (numHigh.val : ℝ) := by
    rw [nuValue, Int.cast_mul]
    exact mul_le_mul_of_nonneg_right xUpper qPositive.le
  exact over_encloses numLow numHigh p p _ _ lower upper pPositive le_rfl le_rfl

/-- Given a positive outward Q48 bracket for pi, a successful execution of
the actual sinc tail encloses the directed quotient of the certified sine. -/
theorem sinc_tail_encloses (size : Std.I128) (p q : Std.U64) (pi : Array Std.I128 2#usize)
    (phase : Array (Array Std.I128 2#usize) 2#usize) (sine : ℝ) (out : Array Std.I64 2#usize)
    (sizePositive : 0 < size.val) (pPositive : 0 < p.val) (qPositive : 0 < q.val)
    (piPositive : 0 < (arrayWord pi 0).val) (piBracket : Q48Contains pi Real.pi)
    (sineBounds : Q48Contains (arrayWord phase 1) sine)
    (range : |sine * (q.val : ℝ) / (Real.pi * (size.val : ℝ) * (p.val : ℝ))| ≤ 1)
    (success : sinc_tail size p q pi phase = ok (.Ok out)) :
    SincContains out (sine * (q.val : ℝ) / (Real.pi * (size.val : ℝ) * (p.val : ℝ))) := by
  rw [sinc_tail_equation] at success
  have scaleWord : (281474976710656#i128).val = (281474976710656 : ℤ) := by decide
  obtain ⟨denomLow, denomLowValue, step⟩ := product_success _ _ _ _ success
  obtain ⟨denomHigh, denomHighValue, step⟩ := product_success _ _ _ _ step
  obtain ⟨numLow, numLowValue, step⟩ := product_success _ _ _ _ step
  obtain ⟨numHigh, numHighValue, step⟩ := product_success _ _ _ _ step
  rw [scaleWord] at numLowValue numHighValue
  obtain ⟨lo, hi, firstCall, firstLower, firstUpper⟩ := first_quotient _ _ _ _ _
    denomLow denomHigh numLow numHigh sine (by exact_mod_cast sizePositive)
    (by exact_mod_cast piPositive) piBracket.1 piBracket.2 sineBounds.1 sineBounds.2
    denomLowValue denomHighValue numLowValue numHighValue
  rw [firstCall] at step
  simp only [bind_tc_ok, pair_first, pair_second] at step
  obtain ⟨qWide, qCall, qValue⟩ := widened_u64 q
  obtain ⟨pWide, pCall, pValue⟩ := widened_u64 p
  rw [qCall] at step
  simp only [bind_tc_ok] at step
  rw [pCall] at step
  simp only [bind_tc_ok] at step
  obtain ⟨low, lowValue, step⟩ := product_success _ _ _ _ step
  obtain ⟨high, highValue, step⟩ := product_success _ _ _ _ step
  have pWidePositive : 0 < (pWide.val : ℝ) := by rw [pValue]; exact_mod_cast pPositive
  have qWidePositive : 0 < (qWide.val : ℝ) := by rw [qValue]; exact_mod_cast qPositive
  obtain ⟨l, h, secondCall, secondLower, secondUpper⟩ := second_quotient _ _ _ _ low high
    _ pWidePositive qWidePositive firstLower firstUpper lowValue highValue
  rw [secondCall] at step
  simp only [bind_tc_ok, pair_first, pair_second] at step
  rw [pValue, qValue, Int.cast_natCast, Int.cast_natCast] at secondLower secondUpper
  let value := sine * (q.val : ℝ) / (Real.pi * (size.val : ℝ) * (p.val : ℝ))
  have scaled : sine * T / (Real.pi * (size.val : ℝ)) * (q.val : ℝ) / (p.val : ℝ) =
      value * T := by
    dsimp only [value]
    ring
  rw [scaled] at secondLower secondUpper
  have scalePositive : 0 < T := by norm_num
  have scaledRange : |value * T| ≤ T := by
    rw [abs_mul, abs_of_pos scalePositive]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right range scalePositive.le
  obtain ⟨expected, called, enclosure⟩ :=
    finish_encloses l h (value * T) secondLower secondUpper scaledRange
  have same : expected = out := core.result.Result.Ok.inj (Result.ok.inj (called.symm.trans step))
  rw [same] at enclosure
  simpa only [mul_div_cancel_right₀ _ scalePositive.ne'] using enclosure

/-- info: 'Navier.Stokes3PiPilot.sinc_tail_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sinc_tail_encloses

end Navier.Stokes3PiPilot
