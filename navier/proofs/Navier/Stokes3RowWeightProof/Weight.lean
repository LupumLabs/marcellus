import Navier.Stokes3RowFrequencyCapture.Frequency
import Navier.Stokes3NormalHeatDecayCapture.Enclosure
import Mathlib.Analysis.Real.Sqrt

open Aeneas Aeneas.Std Result WP
open NavierStokes3RowFrequencyCapture.cartesian.stokes3.certificate.observation.row
open NavierStokes3NormalHeatDecayCapture
  (scale value ceilQuotient series decay_fixed_exact series_reciprocal_bounds_exp)

namespace NavierStokes3RowWeightProof

private abbrev scale32 : Int := 4294967296

open NavierStokes3NormalHeatDecayCapture.cartesian.stokes3.certificate.observation.row.kernel
  renaming FRACTION -> heatFraction, ONE -> heatOne, WEIGHT_ORDER -> heatOrder,
    WEIGHT_REACH -> heatReach, least -> heatLeast, ceil_div -> heatCeil,
    decay_fixed_loop.body -> heatBody, decay_fixed_loop -> heatLoop, decay_fixed -> heatFixed

/-- The emitted static and heat paths share the same Taylor reciprocal. -/
theorem decay_fixed_same : kernel.decay_fixed = heatFixed := by
  funext x
  unfold kernel.decay_fixed heatFixed kernel.WEIGHT_REACH heatReach
  unfold kernel.least heatLeast kernel.ONE heatOne kernel.FRACTION heatFraction
  unfold kernel.ceil_div heatCeil kernel.decay_fixed_loop heatLoop kernel.decay_fixed_loop.body heatBody
  unfold kernel.WEIGHT_ORDER heatOrder kernel.FRACTION heatFraction
  unfold NavierStokes3RowFrequencyCapture.I128.Insts.CoreConvertFromU64.from
  rfl


/-- Q48 downward exponent before the emitted clamp. -/
def weightArgument (period decay root : Int) : Int :=
  (2 * decay * root) / (period * scale32)

/-- Exact returned Q48 reciprocal for the static row weight. -/
def weightWord (period decay root : Int) : Int :=
  ceilQuotient (scale * scale) (series (min (weightArgument period decay root) (8 * scale)) 24).2

private theorem mul_word (x y : I128) (nonneg : 0 ≤ x.val * y.val)
    (upper : x.val * y.val < 2^127) :
    ∃ z, x * y = ok z ∧ z.val = x.val * y.val := by
  exact spec_imp_exists (I128.mul_spec
    (by rw [I128.min_eq]; omega)
    (by rw [I128.max_eq]; norm_num at upper ⊢; omega))

private theorem period_word (period : I64) (pos : 0 < period.val) :
    ∃ d, (core.convert.num.FromI128I64.from period <<< 32#i32) = ok d ∧
      d.val = period.val * scale32 := by
  let wide := core.convert.num.FromI128I64.from period
  have wideVal : wide.val = period.val := core.convert.num.FromI128I64.from_val_eq period
  obtain ⟨d, called, val, _⟩ :=
    spec_imp_exists (I128.ShiftLeft_IScalar_spec wide 32#i32 (by decide) (by decide))
  have count : (32#i32).toNat = 32 := by decide
  have size : I128.size = (2 : Nat)^128 := by
    simp only [I128.size, I128.numBits, IScalarTy.I128_numBits_eq]
  rw [wideVal, count, size, Int.shiftLeft_eq] at val
  have upper := period.hmax
  change period.val < 2^63 at upper
  rw [Int.bmod_eq_of_le (by norm_num; omega) (by norm_num at upper ⊢; omega)] at val
  exact ⟨d, called, val⟩

private theorem floor_word (n d : I128) (nonneg : 0 ≤ n.val) (pos : 0 < d.val) :
    kernel.floor_div n d ⦃ z => z.val = n.val / d.val ⦄ := by
  obtain ⟨q, called, qval⟩ :=
    IScalar.div_spec (x := n) (y := d) pos.ne' (by intro invalid; omega)
  obtain ⟨r, remCalled, rval⟩ := spec_imp_exists (IScalar.rem_spec n (y := d) pos.ne')
  rw [Int.tmod_eq_emod_of_nonneg nonneg] at rval
  have remNonneg : ¬ r < 0#i128 := by
    change ¬ r.val < 0
    rw [rval]
    exact not_lt.mpr (Int.emod_nonneg _ pos.ne')
  simp only [kernel.floor_div, called, remCalled, bind_tc_ok, if_neg remNonneg, spec_ok]
  exact qval.trans (Int.tdiv_eq_ediv_of_nonneg nonneg)

/-- Exact checked return of the actual static weight with a prepared Q32 root.
The signed period and decay word widths suffice once the period is positive,
the decay is nonnegative and the root is in the native range. -/
theorem weight_from_root_exact (root : I128) (period decay : I64)
    (periodPos : 0 < period.val) (decayNonneg : 0 ≤ decay.val)
    (rootNonneg : 0 ≤ root.val) (rootCap : root.val < 2^53) :
    kernel.weight_from_root root period decay ⦃ out =>
      out.val = weightWord period.val decay.val root.val ∧ 0 ≤ out.val ∧ out.val ≤ scale ⦄ := by
  let decayWide := core.convert.num.FromI128I64.from decay
  have decayVal : decayWide.val = decay.val := core.convert.num.FromI128I64.from_val_eq decay
  have decayCap := decay.hmax
  change decay.val < 2^63 at decayCap
  obtain ⟨d, periodCall, periodVal⟩ := period_word period periodPos
  have dPos : 0 < d.val := by rw [periodVal]; positivity
  obtain ⟨twice, twiceCall, twiceVal⟩ := mul_word 2#i128 decayWide
    (by change 0 ≤ 2 * decayWide.val; rw [decayVal]; omega)
    (by change 2 * decayWide.val < (2 : Int)^127; rw [decayVal]; norm_num at decayCap ⊢; omega)
  change twice.val = 2 * decayWide.val at twiceVal
  rw [decayVal] at twiceVal
  have twiceNonneg : 0 ≤ twice.val := by rw [twiceVal]; omega
  have twiceCap : twice.val ≤ 2^64 := by rw [twiceVal]; norm_num at decayCap ⊢; omega
  have numNonneg := Int.mul_nonneg twiceNonneg rootNonneg
  have numCap := Int.mul_le_mul twiceCap rootCap.le rootNonneg (by decide : 0 ≤ (2 : Int)^64)
  obtain ⟨n, numCall, numVal⟩ :=
    mul_word twice root numNonneg (numCap.trans_lt (by decide))
  obtain ⟨argument, argCall, argVal⟩ :=
    spec_imp_exists (floor_word n d (numVal ▸ numNonneg) dPos)
  have argNonneg : 0 ≤ argument.val := by
    rw [argVal]
    exact Int.ediv_nonneg (numVal ▸ numNonneg) dPos.le
  have argExact : argument.val = weightArgument period.val decay.val root.val := by
    rw [argVal, numVal, twiceVal, periodVal, weightArgument]
  have twiceCall' : (2#i128 * core.convert.num.FromI128I64.from decay) = ok twice := twiceCall
  rw [kernel.weight_from_root]
  simp only [lift, bind_tc_ok, periodCall, twiceCall', numCall, argCall, decay_fixed_same]
  simpa only [weightWord, argExact] using decay_fixed_exact argument argNonneg

private theorem root_cap (norm root : I128) (normCap : norm.val < (2 : Int)^42)
    (floor : root.val^2 ≤ norm.val * (2 : Int)^64) : root.val < 2^53 := by
  by_contra! h
  have square := Int.mul_le_mul h h (by decide : 0 ≤ (2 : Int)^53)
    ((by decide : 0 ≤ (2 : Int)^53).trans h)
  have big := Int.mul_lt_mul_of_pos_right normCap (by decide : 0 < (2 : Int)^64)
  rw [pow_two] at floor
  norm_num at square big
  omega

private theorem lower_exponent (period decay root norm : Int) {rho pi : ℝ}
    (periodPos : 0 < period) (normNonneg : 0 ≤ norm) (decayNonneg : 0 ≤ decay)
    (rootNonneg : 0 ≤ root) (rootFloor : root^2 ≤ norm * (2 : Int)^64)
    (decayLo : value decay ≤ rho * pi) :
    value (min (weightArgument period decay root) (8 * scale)) ≤
      rho * (2 * pi * √(norm : ℝ) / (period : ℝ)) := by
  have ppos : 0 < (period : ℝ) := by exact_mod_cast periodPos
  have gridPos : 0 < (scale32 : ℝ) := by norm_num
  have scalePos : 0 < (scale : ℝ) := by norm_num
  have rootReal : 0 ≤ (root : ℝ) := by exact_mod_cast rootNonneg
  have rootRatioNonneg : 0 ≤ (root : ℝ) / (scale32 : ℝ) := div_nonneg rootReal gridPos.le
  have rootRatio : (root : ℝ) / (scale32 : ℝ) ≤ √(norm : ℝ) := by
    apply (Real.le_sqrt rootRatioNonneg (by exact_mod_cast normNonneg)).2
    rw [div_pow, div_le_iff₀ (pow_pos gridPos 2)]
    rw [show (2 : Int)^64 = scale32^2 by decide] at rootFloor
    exact_mod_cast rootFloor
  have valueNonneg : 0 ≤ value decay := by
    exact div_nonneg (by exact_mod_cast decayNonneg) scalePos.le
  have rhoPiNonneg := valueNonneg.trans decayLo
  let n := 2 * decay * root
  let d := period * scale32
  have dpos : 0 < d := by dsimp [d]; positivity
  have qmul : (n / d) * d ≤ n := Int.ediv_mul_le n dpos.ne'
  have floor_le : ((n / d : Int) : ℝ) ≤ (n : ℝ) / (d : ℝ) :=
    (le_div_iff₀ (by exact_mod_cast dpos)).2 (by exact_mod_cast qmul)
  calc
    _ ≤ value (weightArgument period decay root) :=
      div_le_div_of_nonneg_right (by exact_mod_cast min_le_left (weightArgument period decay root) (8 * scale))
        scalePos.le
    _ ≤ ((n : ℝ) / (d : ℝ)) / (scale : ℝ) :=
      div_le_div_of_nonneg_right floor_le scalePos.le
    _ = 2 * value decay * ((root : ℝ) / (scale32 : ℝ)) / (period : ℝ) := by
      dsimp only [n, d, value]
      push_cast
      field_simp [ppos.ne', gridPos.ne', scalePos.ne']
    _ ≤ 2 * (rho * pi) * √(norm : ℝ) / (period : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left decayLo (by norm_num)) rootRatio rootRatioNonneg
          (by positivity)) ppos.le
    _ = _ := by ring

/-- The exact row weight is outward at a prepared lower Q32 root. -/
theorem weight_from_root_encloses (norm root : I128) (period decay : I64) {rho pi : ℝ}
    (normNonneg : 0 ≤ norm.val) (normCap : norm.val < 2^42)
    (rootNonneg : 0 ≤ root.val) (rootFloor : root.val^2 ≤ norm.val * (2 : Int)^64)
    (periodPos : 0 < period.val) (decayNonneg : 0 ≤ decay.val) (decayLo : value decay.val ≤ rho * pi) :
    let q := 2 * pi * √(norm.val : ℝ) / (period.val : ℝ)
    kernel.weight_from_root root period decay ⦃ out =>
      out.val = weightWord period.val decay.val root.val ∧
      0 ≤ out.val ∧ out.val ≤ scale ∧ Real.exp (-(rho * q)) ≤ value out.val ⦄ := by
  dsimp only
  apply spec_mono (weight_from_root_exact root period decay periodPos decayNonneg rootNonneg
    (root_cap norm root normCap rootFloor))
  intro out outSpec
  obtain ⟨outVal, outNonneg, outCap⟩ := outSpec
  refine ⟨outVal, outNonneg, outCap, ?_⟩
  let argument := min (weightArgument period.val decay.val root.val) (8 * scale)
  have argLo : 0 ≤ argument := by
    refine le_min ?_ (by decide)
    unfold weightArgument
    apply Int.ediv_nonneg
    · exact Int.mul_nonneg (Int.mul_nonneg (by decide) decayNonneg) rootNonneg
    · exact Int.mul_nonneg periodPos.le (by decide)
  have argLe := lower_exponent period.val decay.val root.val norm.val periodPos normNonneg
    decayNonneg rootNonneg rootFloor decayLo
  rw [outVal]
  exact (Real.exp_le_exp.mpr (neg_le_neg argLe)).trans (series_reciprocal_bounds_exp argument argLo)

/-- The emitted static entry point uses the prepared-root weight. -/
theorem weight_with_prepared_root (norm shifted root : I128) (period decay : I64) {rho pi : ℝ}
    (shiftCall : (norm <<< 64#i32) = ok shifted)
    (rootCall : kernel.root_floor shifted = ok root)
    (normNonneg : 0 ≤ norm.val) (normCap : norm.val < 2^42)
    (rootNonneg : 0 ≤ root.val) (rootFloor : root.val^2 ≤ norm.val * (2 : Int)^64)
    (periodPos : 0 < period.val) (decayNonneg : 0 ≤ decay.val) (decayLo : value decay.val ≤ rho * pi) :
    let q := 2 * pi * √(norm.val : ℝ) / (period.val : ℝ)
    kernel.weight norm period decay ⦃ out =>
      out.val = weightWord period.val decay.val root.val ∧
      0 ≤ out.val ∧ out.val ≤ scale ∧ Real.exp (-(rho * q)) ≤ value out.val ⦄ := by
  dsimp only
  rw [Navier.Stokes3RowFrequencyCapture.weight_uses_root norm shifted root period decay shiftCall rootCall]
  exact weight_from_root_encloses norm root period decay normNonneg normCap rootNonneg rootFloor
    periodPos decayNonneg decayLo

/-- No assumed root result is needed at the emitted static entry point. -/
theorem weight_exact_and_encloses (norm : I128) (period decay : I64) {rho pi : ℝ}
    (normNonneg : 0 ≤ norm.val) (normCap : norm.val < 2^42)
    (periodPos : 0 < period.val) (decayNonneg : 0 ≤ decay.val) (decayLo : value decay.val ≤ rho * pi) :
    ∃ shifted root,
      (norm <<< 64#i32) = ok shifted ∧ kernel.root_floor shifted = ok root ∧
      0 ≤ root.val ∧ root.val^2 ≤ norm.val * (2 : Int)^64 ∧
      norm.val * (2 : Int)^64 < (root.val + 1)^2 ∧
      (kernel.weight norm period decay ⦃ out =>
        out.val = weightWord period.val decay.val root.val ∧ 0 ≤ out.val ∧ out.val ≤ scale ∧
        Real.exp (-(rho * (2 * pi * √(norm.val : ℝ) / (period.val : ℝ)))) ≤ value out.val ⦄) := by
  obtain ⟨shifted, root, shiftCall, _, rootCall, rootNonneg, floor, next⟩ :=
    Navier.Stokes3RowFrequencyCapture.norm_root_returns norm normNonneg normCap
  exact ⟨shifted, root, shiftCall, rootCall, rootNonneg, floor, next,
    weight_with_prepared_root norm shifted root period decay shiftCall rootCall
      normNonneg normCap rootNonneg floor periodPos decayNonneg decayLo⟩

end NavierStokes3RowWeightProof

/-- info: 'NavierStokes3RowWeightProof.decay_fixed_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3RowWeightProof.decay_fixed_same

/-- info: 'NavierStokes3RowWeightProof.weight_from_root_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3RowWeightProof.weight_from_root_exact

/-- info: 'NavierStokes3RowWeightProof.weight_from_root_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3RowWeightProof.weight_from_root_encloses

/-- info: 'NavierStokes3RowWeightProof.weight_with_prepared_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3RowWeightProof.weight_with_prepared_root

/-- info: 'NavierStokes3RowWeightProof.weight_exact_and_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3RowWeightProof.weight_exact_and_encloses
