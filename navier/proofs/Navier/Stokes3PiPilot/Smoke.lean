import Navier.Stokes3PiPilot.Funs

open Aeneas Aeneas.Std Result NavierStokes3PiPilot
open Aeneas.Std.WP

namespace Navier.Stokes3PiPilot

set_option autoImplicit false

open cartesian.stokes3.certificate.observation.row

/-- The emitted sinc checker at zero frequency returns two exact Q48 ones. -/
theorem sinc_zero (span : cartesian.stokes3.stress.patch.TurnSpan3)
    (pi : Array Std.I128 2#usize) :
    sinc_fixed 0#i64 span pi =
      ok (.Ok (Array.make 2#usize [281474976710656#i64, 281474976710656#i64])) := by
  simp only [sinc_fixed, if_true, kernel.ONE, kernel.FRACTION]
  rfl

/-- info: 'Navier.Stokes3PiPilot.sinc_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sinc_zero

private theorem unsigned_abs_exact (n : Std.I64) :
    ∃ a : Std.U64, NavierStokes3PiPilot.core.num.I64.unsigned_abs n = ok a ∧
      a.val = n.val.natAbs := by
  have lower := n.hmin
  have upper := n.hmax
  norm_num at lower upper
  have bounded : n.val.natAbs ≤ 2 ^ 63 := by
    have absolute : |n.val| ≤ (2 ^ 63 : ℤ) := abs_le.mpr ⟨lower, by omega⟩
    rwa [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
  refine ⟨⟨BitVec.ofNat 64 n.val.natAbs⟩, rfl, ?_⟩
  change n.val.natAbs % 2 ^ 64 = n.val.natAbs
  exact Nat.mod_eq_of_lt (by omega)

private theorem span_multiple (n : Std.I64) (span : cartesian.stokes3.stress.patch.TurnSpan3)
    (size : Std.U64) (sizeValue : size.val = n.val.natAbs) :
    let p := core.convert.num.FromU64U32.from span.numerator
    let q := core.convert.num.FromU64U32.from span.denominator
    (do
      let product ← core.convert.num.FromU128U64.from size * core.convert.num.FromU128U64.from p
      core.num.U128.is_multiple_of product (core.convert.num.FromU128U64.from q)) =
      ok (decide ((n.val.natAbs * span.numerator.val) % span.denominator.val = 0)) := by
  dsimp only
  let p := core.convert.num.FromU64U32.from span.numerator
  let q := core.convert.num.FromU64U32.from span.denominator
  let left := core.convert.num.FromU128U64.from size
  let right := core.convert.num.FromU128U64.from p
  let divisor := core.convert.num.FromU128U64.from q
  have leftValue : left.val = n.val.natAbs := by
    simpa only [left, core.convert.num.FromU128U64.from_val_eq] using sizeValue
  have rightValue : right.val = span.numerator.val := by
    simp only [right, core.convert.num.FromU128U64.from_val_eq, p, core.convert.num.FromU64U32.from_val_eq]
  have divisorValue : divisor.val = span.denominator.val := by
    simp only [divisor, core.convert.num.FromU128U64.from_val_eq, q, core.convert.num.FromU64U32.from_val_eq]
  have leftBound : left.val < 2 ^ 64 := by
    rw [leftValue]
    have exactSize : size.val < 2 ^ 64 := size.bv.isLt
    exact sizeValue ▸ exactSize
  have rightBound : right.val < 2 ^ 32 := by
    rw [rightValue]
    exact span.numerator.bv.isLt
  have productBound : left.val * right.val ≤ Std.U128.max := by
    have smaller := Nat.mul_lt_mul_of_lt_of_lt leftBound rightBound
    norm_num [U128.max, U128.size, U128.numBits] at smaller ⊢
    omega
  obtain ⟨product, productCall, productValue⟩ :=
    spec_imp_exists (Std.U128.mul_spec (x := left) (y := right) productBound)
  have value : product.val = n.val.natAbs * span.numerator.val := by
    simpa only [leftValue, rightValue] using productValue
  change (do let result ← left * right; core.num.U128.is_multiple_of result divisor) = _
  simp only [productCall, bind_tc_ok, core.num.U128.is_multiple_of, UScalar.is_multiple_of,
    value, divisorValue, Bool.beq_eq_decide_eq]

/-- The emitted checker returns exact zero at every nonzero integer-span mode. -/
theorem sinc_integer_span_zero (n : Std.I64) (span : cartesian.stokes3.stress.patch.TurnSpan3)
    (pi : Array Std.I128 2#usize) (nonzero : n ≠ 0#i64) (_denominator : 0 < span.denominator.val)
    (divisible : (n.val.natAbs * span.numerator.val) % span.denominator.val = 0) :
    sinc_fixed n span pi = ok (.Ok (Array.repeat 2#usize 0#i64)) := by
  obtain ⟨size, sizeCall, sizeValue⟩ := unsigned_abs_exact n
  simp only [sinc_fixed, if_neg nonzero, sizeCall, bind_tc_ok,
    cartesian.stokes3.stress.patch.geometry.TurnSpan3.numerator,
    cartesian.stokes3.stress.patch.geometry.TurnSpan3.denominator, lift]
  rw [← bind_assoc_eq, span_multiple n span size sizeValue]
  simp only [divisible, decide_true, bind_tc_ok, if_true]

/-- info: 'Navier.Stokes3PiPilot.sinc_integer_span_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sinc_integer_span_zero

/-- Signed minimum, with a span product wider than a machine u64. -/
theorem sinc_integer_span_zero_min (pi : Array Std.I128 2#usize) :
    sinc_fixed Aeneas.Std.core.num.I64.MIN ⟨1#u32, 2#u32⟩ pi =
        ok (.Ok (Array.repeat 2#usize 0#i64)) ∧
      sinc_fixed Aeneas.Std.core.num.I64.MIN ⟨3#u32, 6#u32⟩ pi =
        ok (.Ok (Array.repeat 2#usize 0#i64)) := by
  constructor <;> apply sinc_integer_span_zero <;> decide

/-- info: 'Navier.Stokes3PiPilot.sinc_integer_span_zero_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sinc_integer_span_zero_min

private theorem i128_emod (k d : Std.I128) (positive : 0 < d.val) :
    ∃ r : Std.I128, NavierStokes3PiPilot.core.num.I128.rem_euclid k d = ok r ∧
      r.val = k.val % d.val := by
  have r_nonnegative : 0 ≤ k.val % d.val := Int.emod_nonneg _ (by omega)
  have r_small : k.val % d.val < d.val := Int.emod_lt_of_pos _ positive
  have bounds : IScalar.inBounds .I128 (k.val % d.val) := by
    have upper := d.hmax
    unfold IScalar.inBounds
    norm_num at upper ⊢
    omega
  have model := IScalar.tryMk_eq .I128 (k.val % d.val)
  have call : NavierStokes3PiPilot.core.num.I128.rem_euclid k d =
      IScalar.tryMk .I128 (k.val % d.val) := by
    have notMin : ¬ (k.val = Std.I128.min ∧ d.val = -1) := by omega
    simp only [NavierStokes3PiPilot.core.num.I128.rem_euclid, if_neg (ne_of_gt positive),
      if_neg notMin]
  rw [call]
  cases run : IScalar.tryMk .I128 (k.val % d.val) <;> simp_all

/-- The actual word is the Q64 floor of the modular turn `k*n/d`. -/
theorem word_modular_floor (k : Std.I128) (n d : Std.U64)
    (positive : 0 < d.val) :
    ∃ out : Std.U64, word k n d = ok out ∧
      out.val = (((k.val % (d.val : ℤ)).toNat * n.val) % d.val) * 2^64 / d.val := by
  let dWide := core.convert.num.FromU128U64.from d
  let divisor := UScalar.hcast .I128 dWide
  have dWideValue : dWide.val = d.val := by
    simp only [dWide, core.convert.num.FromU128U64.from_val_eq]
  have dBound : d.val < 2^64 := d.bv.isLt
  have dSignedBound : dWide.val ≤ IScalar.max .I128 := by
    rw [dWideValue]
    scalar_tac
  have divisorValue : divisor.val = (d.val : ℤ) := by
    have cast := UScalar.hcast_inBounds_spec .I128 dWide dSignedBound
    simpa only [divisor, lift, spec_ok, dWideValue] using cast
  have divisorPositive : 0 < divisor.val := by
    rw [divisorValue]
    exact_mod_cast positive
  obtain ⟨remainder, remCall, remValue⟩ := i128_emod k divisor divisorPositive
  have signedValue : remainder.val = k.val % (d.val : ℤ) := by
    rw [remValue, divisorValue]
  have remainderNonnegative : 0 ≤ remainder.val := by
    rw [remValue]
    exact Int.emod_nonneg _ (by omega)
  have remainderSmall : remainder.val < (d.val : ℤ) := by
    rw [remValue, ← divisorValue]
    exact Int.emod_lt_of_pos _ divisorPositive
  let unsigned := IScalar.hcast .U128 remainder
  have remainderBound : remainder.val ≤ UScalar.max .U128 := by scalar_tac
  have castValue : (unsigned.val : ℤ) = remainder.val := by
    have cast := IScalar.hcast_inBounds_spec .U128 remainder ⟨remainderNonnegative, remainderBound⟩
    simpa only [unsigned, lift, spec_ok] using cast
  have unsignedValue : unsigned.val = (k.val % (d.val : ℤ)).toNat := by
    rw [← signedValue, ← castValue]
    simp
  have unsignedSmall : unsigned.val < d.val := by
    rw [← castValue] at remainderSmall
    exact_mod_cast remainderSmall
  let nWide := core.convert.num.FromU128U64.from n
  have nWideValue : nWide.val = n.val := by
    simp only [nWide, core.convert.num.FromU128U64.from_val_eq]
  have nBound : n.val < 2^64 := n.bv.isLt
  have productBound : unsigned.val * nWide.val ≤ Std.U128.max := by
    have leftBound : unsigned.val < 2^64 := unsignedSmall.trans dBound
    have rightBound : nWide.val < 2^64 := nWideValue.symm ▸ nBound
    have productBound := Nat.mul_lt_mul_of_lt_of_lt leftBound rightBound
    norm_num [U128.max, U128.size, U128.numBits] at productBound ⊢
    omega
  obtain ⟨product, productCall, productValue⟩ :=
    spec_imp_exists (Std.U128.mul_spec (x := unsigned) (y := nWide) productBound)
  have dWideNonzero : dWide.val ≠ 0 := by rw [dWideValue]; omega
  obtain ⟨residue, residueCall, residueValue⟩ :=
    spec_imp_exists (Std.U128.rem_spec product (y := dWide) dWideNonzero)
  have residueExact : residue.val = ((k.val % (d.val : ℤ)).toNat * n.val) % d.val := by
    simpa only [productValue, unsignedValue, nWideValue, dWideValue] using residueValue
  have residueBound : residue.val < d.val := residueExact ▸ Nat.mod_lt _ positive
  obtain ⟨scaled, shiftCall, shiftValue, _⟩ :=
    spec_imp_exists (Std.U128.ShiftLeft_IScalar_spec residue 64#i32 (by decide) (by decide))
  have scaledValue : scaled.val = residue.val * 2^64 := by
    have fit : residue.val * 2^64 < Std.U128.size := by
      have scaledBound :=
        Nat.mul_lt_mul_of_pos_right (residueBound.trans dBound) (by decide : 0 < (2 : ℕ)^64)
      norm_num [U128.size, U128.numBits, UScalarTy.numBits] at scaledBound ⊢
      exact scaledBound
    simpa only [Nat.shiftLeft_eq, show (64#i32).toNat = 64 by decide, Nat.mod_eq_of_lt fit] using shiftValue
  obtain ⟨quotient, quotientCall, quotientValue⟩ :=
    spec_imp_exists (Std.U128.div_spec scaled (y := dWide) dWideNonzero)
  have quotientExact : quotient.val = residue.val * 2^64 / d.val := by
    simpa only [scaledValue, dWideValue] using quotientValue
  have quotientBound : quotient.val ≤ UScalar.max .U64 := by
    have small : quotient.val < 2^64 := by
      rw [quotientExact]
      exact (Nat.div_lt_iff_lt_mul positive).mpr (by
        rw [Nat.mul_comm (2^64)]
        exact Nat.mul_lt_mul_of_pos_right residueBound (by decide))
    norm_num [UScalar.max, U64.max, U64.size, U64.numBits, UScalarTy.numBits] at small ⊢
    omega
  let out := UScalar.cast .U64 quotient
  have outValue : out.val = quotient.val := by
    have cast := UScalar.cast_inBounds_spec .U64 quotient quotientBound
    simpa only [out, lift, spec_ok] using cast
  refine ⟨out, ?_, by rw [outValue, quotientExact, residueExact]⟩
  simp only [word, lift, bind_tc_ok]
  change (do
    let r ← NavierStokes3PiPilot.core.num.I128.rem_euclid k divisor
    let product ← IScalar.hcast .U128 r * nWide
    let residue ← product % dWide
    let scaled ← residue <<< 64#i32
    let quotient ← scaled / dWide
    ok (UScalar.cast .U64 quotient)) = ok out
  simp only [remCall, bind_tc_ok]
  change (do
    let product ← unsigned * nWide
    let residue ← product % dWide
    let scaled ← residue <<< 64#i32
    let quotient ← scaled / dWide
    ok (UScalar.cast .U64 quotient)) = ok out
  simp only [productCall, residueCall, shiftCall, quotientCall, bind_tc_ok, out]

/-- info: 'Navier.Stokes3PiPilot.word_modular_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms word_modular_floor

/-- The conversions and arithmetic at the noninteger sinc phase call are exact,
including for the minimum signed frequency. -/
theorem sinc_phase_word (n : Std.I64) (span : cartesian.stokes3.stress.patch.TurnSpan3)
    (positive : 0 < span.denominator.val) :
    let p := core.convert.num.FromU64U32.from span.numerator
    let q := core.convert.num.FromU64U32.from span.denominator
    let d := 2 * span.denominator.val
    let r := (n.val.natAbs * span.numerator.val) % d
    ∃ (size : Std.U64) (wideSize : Std.I128) (denominator out : Std.U64),
      NavierStokes3PiPilot.core.num.I64.unsigned_abs n = ok size ∧
      size.val = n.val.natAbs ∧ wideSize.val = (n.val.natAbs : ℤ) ∧
      I128.Insts.CoreConvertFromU64.from size = ok wideSize ∧
      2#u64 * q = ok denominator ∧ word wideSize p denominator = ok out ∧
      denominator.val = d ∧ out.val = r * 2^64 / d ∧
      out.val * d ≤ r * 2^64 ∧ r * 2^64 < (out.val + 1) * d := by
  dsimp only
  let p := core.convert.num.FromU64U32.from span.numerator
  let q := core.convert.num.FromU64U32.from span.denominator
  obtain ⟨size, sizeCall, sizeValue⟩ := unsigned_abs_exact n
  let wideSize := UScalar.hcast .I128 size
  have sizeBound : size.val ≤ IScalar.max .I128 := by scalar_tac
  have wideSizeValue : wideSize.val = (n.val.natAbs : ℤ) := by
    have cast := UScalar.hcast_inBounds_spec .I128 size sizeBound
    simpa only [wideSize, lift, spec_ok, sizeValue] using cast
  have qValue : q.val = span.denominator.val := by
    simp only [q, core.convert.num.FromU64U32.from_val_eq]
  have qBound : q.val < 2^32 := qValue ▸ span.denominator.bv.isLt
  have productBound : (2#u64).val * q.val ≤ Std.U64.max := by
    norm_num [U64.max, U64.size, U64.numBits] at qBound ⊢
    omega
  obtain ⟨denominator, denominatorCall, value⟩ :=
    spec_imp_exists (Std.U64.mul_spec (x := 2#u64) (y := q) productBound)
  have dValue : denominator.val = 2 * span.denominator.val := by
    simpa only [show (2#u64).val = 2 by decide, qValue] using value
  have dPositive : 0 < denominator.val := by omega
  obtain ⟨out, outCall, outValue⟩ := word_modular_floor wideSize p denominator dPositive
  have residue : ((wideSize.val % (denominator.val : ℤ)).toNat * p.val) % denominator.val =
      (n.val.natAbs * span.numerator.val) % (2 * span.denominator.val) := by
    rw [wideSizeValue, Int.toNat_emod (Int.natCast_nonneg _) (Int.natCast_nonneg _)]
    simp only [Int.toNat_natCast, Nat.mod_mul_mod, dValue, p,
      core.convert.num.FromU64U32.from_val_eq]
  rw [residue, dValue] at outValue
  refine ⟨size, wideSize, denominator, out, sizeCall, sizeValue, wideSizeValue, rfl,
    denominatorCall, outCall, dValue, outValue, ?_, ?_⟩
  · rw [outValue]
    exact Nat.div_mul_le_self _ _
  · apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * span.denominator.val)).mp
    rw [← outValue]
    omega

/-- info: 'Navier.Stokes3PiPilot.sinc_phase_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sinc_phase_word


/-- The remaining arithmetic of the emitted noninteger branch, parameterized
by the returned phase array. -/
noncomputable def sinc_tail (wideSize : Std.I128) (p q : Std.U64)
    (pi : Array Std.I128 2#usize) (phase : Array (Array Std.I128 2#usize) 2#usize) :
    Result (core.result.Result (Array Std.I64 2#usize)
      cartesian.stokes3.certificate.CertificateRefusal) := do
  let sine ← Array.index_usize phase 1#usize
  let i8 ← Array.index_usize pi 0#usize
  let r ←
    sinc_fixed.closure_1.Insts.CoreOpsFunctionFnPairI128I128ResultI128CertificateRefusal.call
      () (i8, wideSize)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i9 ← Array.index_usize pi 1#usize
    let r1 ←
      sinc_fixed.closure_1.Insts.CoreOpsFunctionFnPairI128I128ResultI128CertificateRefusal.call
        () (i9, wideSize)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i10 ← Array.index_usize sine 0#usize
      let i11 ← kernel.ONE
      let r2 ←
        sinc_fixed.closure_1.Insts.CoreOpsFunctionFnPairI128I128ResultI128CertificateRefusal.call
          () (i10, i11)
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let i12 ← Array.index_usize sine 1#usize
        let r3 ←
          sinc_fixed.closure_1.Insts.CoreOpsFunctionFnPairI128I128ResultI128CertificateRefusal.call
            () (i12, i11)
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let t ←
            over
              (Array.make 2#usize [ val2, val3 ])
              (Array.make 2#usize [ val, val1 ])
          let q1 ← I128.Insts.CoreConvertFromU64.from q
          let p1 ← I128.Insts.CoreConvertFromU64.from p
          let i13 ← Array.index_usize t 0#usize
          let r4 ←
            sinc_fixed.closure_1.Insts.CoreOpsFunctionFnPairI128I128ResultI128CertificateRefusal.call
              () (i13, q1)
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let i14 ← Array.index_usize t 1#usize
            let r5 ←
              sinc_fixed.closure_1.Insts.CoreOpsFunctionFnPairI128I128ResultI128CertificateRefusal.call
                () (i14, q1)
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let s ←
                over
                  (Array.make 2#usize [ val4, val5 ])
                  (Array.make 2#usize [ p1, p1 ])
              let i15 ← Array.index_usize s 0#usize
              let i16 ← -. i11
              let i17 ← core.cmp.Ord.max.default core.cmp.OrdI128 i15 i16
              let i18 ← Array.index_usize s 1#usize
              let i19 ←
                core.cmp.Ord.min.trait_default core.cmp.OrdI128 i18 i11
              narrow
                (Array.make 2#usize [ i17, i19 ])
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (Array Std.I64 2#usize) (core.convert.FromSame
                cartesian.stokes3.certificate.CertificateRefusal) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Array Std.I64 2#usize) (core.convert.FromSame
              cartesian.stokes3.certificate.CertificateRefusal) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Array Std.I64 2#usize) (core.convert.FromSame
            cartesian.stokes3.certificate.CertificateRefusal) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array Std.I64 2#usize) (core.convert.FromSame
          cartesian.stokes3.certificate.CertificateRefusal) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array Std.I64 2#usize) (core.convert.FromSame
        cartesian.stokes3.certificate.CertificateRefusal) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array Std.I64 2#usize) (core.convert.FromSame
      cartesian.stokes3.certificate.CertificateRefusal) residual

/-- Every noninteger branch calls the actual phase evaluator at the exact Q64
floor of the turn, then runs the emitted quotient arithmetic. -/
theorem sinc_fixed_noninteger_word (n : Std.I64) (span : cartesian.stokes3.stress.patch.TurnSpan3)
    (pi : Array Std.I128 2#usize) (nonzero : n ≠ 0#i64) (positive : 0 < span.denominator.val)
    (noninteger : (n.val.natAbs * span.numerator.val) % span.denominator.val ≠ 0) :
    let p := core.convert.num.FromU64U32.from span.numerator
    let q := core.convert.num.FromU64U32.from span.denominator
    let d := 2 * span.denominator.val
    let r := (n.val.natAbs * span.numerator.val) % d
    ∃ (wideSize : Std.I128) (w : Std.U64),
      wideSize.val = (n.val.natAbs : ℤ) ∧ w.val = r * 2^64 / d ∧
      sinc_fixed n span pi = (do let phase ← phase_of w; sinc_tail wideSize p q pi phase) := by
  dsimp only
  obtain ⟨size, wideSize, d, w, sizeCall, sizeValue, wideSizeValue, wideSizeCall,
    denominatorCall, wordCall, _, wordValue, _, _⟩ := sinc_phase_word n span positive
  refine ⟨wideSize, w, wideSizeValue, wordValue, ?_⟩
  simp only [sinc_fixed, if_neg nonzero, sizeCall, bind_tc_ok,
    cartesian.stokes3.stress.patch.geometry.TurnSpan3.numerator,
    cartesian.stokes3.stress.patch.geometry.TurnSpan3.denominator, lift]
  rw [← bind_assoc_eq, span_multiple n span size sizeValue]
  simp only [noninteger, decide_false, Bool.false_eq_true, if_false, bind_tc_ok, wideSizeCall,
    denominatorCall, wordCall]
  rfl

/-- info: 'Navier.Stokes3PiPilot.sinc_fixed_noninteger_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sinc_fixed_noninteger_word

end Navier.Stokes3PiPilot
