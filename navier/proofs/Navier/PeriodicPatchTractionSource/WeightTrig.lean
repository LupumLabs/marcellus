import Navier.PeriodicPatchTractionSource.RatioDyadic
import Navier.PeriodicPatchTractionSource.WeightQuotient
import Navier.Grid3.XPatchWeightClamps
import Navier.Semantics.FreeSurfacePhaseEnclosure

/-! Exact retained quadrant and phase branches of the native patch weight. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace NavierPeriodicPatchTractionSource

/-- The pinned Rust default compares right against left and retains right on ties. -/
private def core.cmp.Ord.max.default {T : Type} (ord : Aeneas.Std.core.cmp.Ord T)
    (left right : T) : Result T := do
  let lower ← ord.partialOrdInst.lt right left
  ok (if lower then left else right)

/-- The pinned Rust default compares right against left and retains left on ties. -/
private def core.cmp.Ord.min.trait_default {T : Type} (ord : Aeneas.Std.core.cmp.Ord T)
    (left right : T) : Result T := do
  let lower ← ord.partialOrdInst.lt right left
  ok (if lower then right else left)

/-- [navier::cartesian::stokes3::stress::patch::weights::SCALE]
    Source: 'src/cartesian/stokes3/stress/patch/weights.rs', lines 4:0-4:44 -/
@[global_simps, irreducible]
def cartesian.stokes3.stress.patch.weights.SCALE : Result Std.I128 :=
  1#i128 <<< 48#i32

/-- [navier::cartesian::stokes3::stress::patch::weights::ROOT_LO]
    Source: 'src/cartesian/stokes3/stress/patch/weights.rs', lines 5:0-5:42 -/
@[global_simps, irreducible]
def cartesian.stokes3.stress.patch.weights.ROOT_LO : Std.I128 :=
  398065729532860#i128

/-- [navier::cartesian::stokes3::stress::patch::weights::plain]:
    Source: 'src/cartesian/stokes3/stress/patch/weights.rs', lines 62:0-71:1 -/
def cartesian.stokes3.stress.patch.weights.plain
  (lower : Std.I64) (upper : Std.I64) :
  Result cartesian.stokes3.stress.patch.weights.PatchWeight3
  := do
  let i ← lift (core.convert.num.FromI128I64.from lower)
  let i1 ← cartesian.stokes3.stress.patch.weights.SCALE
  let i2 ← i * i1
  let i3 ← cartesian.stokes3.stress.patch.weights.ROOT_LO + 1#i128
  let i4 ←
    cartesian.stokes3.stress.patch.weights.quotient i2
      cartesian.stokes3.stress.patch.weights.ROOT_LO i3 false
  let lower1 ← i4 - 1#i128
  let i5 ← lift (core.convert.num.FromI128I64.from upper)
  let i6 ← i5 * i1
  let i7 ←
    cartesian.stokes3.stress.patch.weights.quotient i6
      cartesian.stokes3.stress.patch.weights.ROOT_LO i3 true
  let upper1 ← i7 + 1#i128
  let i8 ← -. i1
  let i9 ← core.cmp.Ord.max.default core.cmp.OrdI128 lower1 i8
  let i10 ← lift (IScalar.cast .I64 i9)
  let i11 ← core.cmp.Ord.min.trait_default core.cmp.OrdI128 upper1 i1
  let i12 ← lift (IScalar.cast .I64 i11)
  ok { lower := i10, upper := i12 }

/-- [navier::free_surface::phase::RADIUS]
    Source: 'src/free_surface/phase.rs', lines 15:0-15:23 -/
@[global_simps, irreducible] def free_surface.phase.RADIUS : Std.I64 := 64#i64

/-- [navier::free_surface::phase::interval]:
    Source: 'src/free_surface/phase.rs', lines 134:0-139:1 -/
def free_surface.phase.interval
  (center : Std.I64) : Result free_surface.phase.Q48Interval := do
  let i ← center - free_surface.phase.RADIUS
  let i1 ← center + free_surface.phase.RADIUS
  ok { lower := i, upper := i1 }

/-- [navier::free_surface::phase::SQRT_TWO_Q48]
    Source: 'src/free_surface/phase.rs', lines 14:0-14:47 -/
@[global_simps, irreducible]
def free_surface.phase.SQRT_TWO_Q48 : Std.U128 := 398065729532860#u128

/-- [navier::free_surface::phase::SCALE]
    Source: 'src/free_surface/phase.rs', lines 12:0-12:40 -/
@[global_simps, irreducible]
def free_surface.phase.SCALE : Std.U128 := 281474976710656#u128

/-- [navier::free_surface::phase::normalize]:
    Source: 'src/free_surface/phase.rs', lines 124:0-132:1 -/
def free_surface.phase.normalize (value : Std.I64) : Result Std.I64 := do
  let magnitude ←
    if value < 0#i64
    then do
         let i ← -. value
         ok (IScalar.hcast .U128 i)
    else ok (IScalar.hcast .U128 value)
  let i ← free_surface.phase.SQRT_TWO_Q48 * magnitude
  let i1 ← i / free_surface.phase.SCALE
  let scaled ← lift (UScalar.hcast .I64 i1)
  if value < 0#i64
  then -. scaled
  else ok scaled

/-- [navier::free_surface::phase::next_term]:
    Source: 'src/free_surface/phase.rs', lines 90:0-92:1 -/
def free_surface.phase.next_term
  (term : Std.U128) (square : Std.U128) (denominator : Std.U128) :
  Result Std.U128
  := do
  let i ← term * square
  i / denominator

/-- [navier::free_surface::phase::octant_series]:
    Source: 'src/free_surface/phase.rs', lines 95:0-121:1 -/
def free_surface.phase.octant_series
  (angle : Std.U128) (square : Std.U128) : Result (Array Std.I64 2#usize) := do
  let i ← 2#u128 * free_surface.phase.SCALE
  let c1 ← free_surface.phase.next_term free_surface.phase.SCALE square i
  let i1 ← 12#u128 * free_surface.phase.SCALE
  let c2 ← free_surface.phase.next_term c1 square i1
  let i2 ← 30#u128 * free_surface.phase.SCALE
  let c3 ← free_surface.phase.next_term c2 square i2
  let i3 ← 56#u128 * free_surface.phase.SCALE
  let c4 ← free_surface.phase.next_term c3 square i3
  let i4 ← 90#u128 * free_surface.phase.SCALE
  let c5 ← free_surface.phase.next_term c4 square i4
  let i5 ← 132#u128 * free_surface.phase.SCALE
  let c6 ← free_surface.phase.next_term c5 square i5
  let i6 ← 182#u128 * free_surface.phase.SCALE
  let c7 ← free_surface.phase.next_term c6 square i6
  let i7 ← 240#u128 * free_surface.phase.SCALE
  let c8 ← free_surface.phase.next_term c7 square i7
  let i8 ← 6#u128 * free_surface.phase.SCALE
  let s1 ← free_surface.phase.next_term angle square i8
  let i9 ← 20#u128 * free_surface.phase.SCALE
  let s2 ← free_surface.phase.next_term s1 square i9
  let i10 ← 42#u128 * free_surface.phase.SCALE
  let s3 ← free_surface.phase.next_term s2 square i10
  let i11 ← 72#u128 * free_surface.phase.SCALE
  let s4 ← free_surface.phase.next_term s3 square i11
  let i12 ← 110#u128 * free_surface.phase.SCALE
  let s5 ← free_surface.phase.next_term s4 square i12
  let i13 ← 156#u128 * free_surface.phase.SCALE
  let s6 ← free_surface.phase.next_term s5 square i13
  let i14 ← 210#u128 * free_surface.phase.SCALE
  let s7 ← free_surface.phase.next_term s6 square i14
  let i15 ← 272#u128 * free_surface.phase.SCALE
  let s8 ← free_surface.phase.next_term s7 square i15
  let i16 ← lift (UScalar.hcast .I64 free_surface.phase.SCALE)
  let i17 ← lift (UScalar.hcast .I64 c1)
  let i18 ← i16 - i17
  let i19 ← lift (UScalar.hcast .I64 c2)
  let i20 ← i18 + i19
  let i21 ← lift (UScalar.hcast .I64 c3)
  let i22 ← i20 - i21
  let i23 ← lift (UScalar.hcast .I64 c4)
  let i24 ← i22 + i23
  let i25 ← lift (UScalar.hcast .I64 c5)
  let i26 ← i24 - i25
  let i27 ← lift (UScalar.hcast .I64 c6)
  let i28 ← i26 + i27
  let i29 ← lift (UScalar.hcast .I64 c7)
  let i30 ← i28 - i29
  let i31 ← lift (UScalar.hcast .I64 c8)
  let cosine ← i30 + i31
  let i32 ← lift (UScalar.hcast .I64 angle)
  let i33 ← lift (UScalar.hcast .I64 s1)
  let i34 ← i32 - i33
  let i35 ← lift (UScalar.hcast .I64 s2)
  let i36 ← i34 + i35
  let i37 ← lift (UScalar.hcast .I64 s3)
  let i38 ← i36 - i37
  let i39 ← lift (UScalar.hcast .I64 s4)
  let i40 ← i38 + i39
  let i41 ← lift (UScalar.hcast .I64 s5)
  let i42 ← i40 - i41
  let i43 ← lift (UScalar.hcast .I64 s6)
  let i44 ← i42 + i43
  let i45 ← lift (UScalar.hcast .I64 s7)
  let i46 ← i44 - i45
  let i47 ← lift (UScalar.hcast .I64 s8)
  let sine ← i46 + i47
  ok (Array.make 2#usize [ cosine, sine ])

/-- [navier::free_surface::phase::PERIOD]
    Source: 'src/free_surface/phase.rs', lines 8:0-8:48 -/
@[global_simps, irreducible]
def free_surface.phase.PERIOD : Std.U128 := 18446744073709551616#u128

/-- [navier::free_surface::phase::modular_product]:
    Source: 'src/free_surface/phase.rs', lines 68:0-81:1 -/
def free_surface.phase.modular_product
  (mode : Std.I32) (coordinate : Std.U64) : Result Std.U128 := do
  let widened ← lift (core.convert.num.FromI64I32.from mode)
  let magnitude ←
    if widened < 0#i64
    then do
         let i ← -. widened
         ok (IScalar.hcast .U128 i)
    else ok (IScalar.hcast .U128 widened)
  let i ← lift (core.convert.num.FromU128U64.from coordinate)
  let i1 ← magnitude * i
  let remainder ← i1 % free_surface.phase.PERIOD
  if widened < 0#i64
  then
    if remainder != 0#u128
    then free_surface.phase.PERIOD - remainder
    else ok remainder
  else ok remainder

/-- [navier::free_surface::phase::reduced_phase]:
    Source: 'src/free_surface/phase.rs', lines 83:0-87:1 -/
def free_surface.phase.reduced_phase
  (mode : Array Std.I32 2#usize)
  (coordinates : Array free_surface.phase.TurnCoordinate 2#usize) :
  Result Std.U128
  := do
  let i ← Array.index_usize mode 0#usize
  let tc ← Array.index_usize coordinates 0#usize
  let first ← free_surface.phase.modular_product i tc.word
  let i1 ← Array.index_usize mode 1#usize
  let tc1 ← Array.index_usize coordinates 1#usize
  let second ← free_surface.phase.modular_product i1 tc1.word
  let i2 ← first + second
  i2 % free_surface.phase.PERIOD

/-- [navier::free_surface::phase::PI_Q48]
    Source: 'src/free_surface/phase.rs', lines 13:0-13:41 -/
@[global_simps, irreducible]
def free_surface.phase.PI_Q48 : Std.U128 := 884279719003555#u128

/-- [navier::free_surface::phase::HALF]
    Source: 'src/free_surface/phase.rs', lines 11:0-11:45 -/
@[global_simps, irreducible]
def free_surface.phase.HALF : Std.U128 := 9223372036854775808#u128

/-- [navier::free_surface::phase::EIGHTH]
    Source: 'src/free_surface/phase.rs', lines 10:0-10:47 -/
@[global_simps, irreducible]
def free_surface.phase.EIGHTH : Std.U128 := 2305843009213693952#u128

/-- [navier::free_surface::phase::QUARTER]
    Source: 'src/free_surface/phase.rs', lines 9:0-9:48 -/
@[global_simps, irreducible]
def free_surface.phase.QUARTER : Std.U128 := 4611686018427387904#u128

/-- [navier::free_surface::phase::evaluate]:
    Source: 'src/free_surface/phase.rs', lines 146:0-172:1
    Visibility: public -/
def free_surface.phase.evaluate
  (mode : Array Std.I32 2#usize)
  (coordinates : Array free_surface.phase.TurnCoordinate 2#usize) :
  Result free_surface.phase.PhaseEnclosure
  := do
  let phase ← free_surface.phase.reduced_phase mode coordinates
  let quadrant ← phase / free_surface.phase.QUARTER
  let within ← phase % free_surface.phase.QUARTER
  let (swapped, folded) ←
    if within > free_surface.phase.EIGHTH
    then
      do
      let folded1 ← free_surface.phase.QUARTER - within
      ok (true, folded1)
    else ok (false, within)
  let i ← free_surface.phase.PI_Q48 * folded
  let angle ← i / free_surface.phase.HALF
  let i1 ← angle * angle
  let square ← i1 / free_surface.phase.SCALE
  let series ← free_surface.phase.octant_series angle square
  let i2 ← Array.index_usize series 0#usize
  let first ← free_surface.phase.normalize i2
  let i3 ← Array.index_usize series 1#usize
  let second ← free_surface.phase.normalize i3
  let cosine ← if swapped
               then ok second
               else ok first
  let sine ← if swapped
             then ok first
             else ok second
  let pair ←
    if quadrant = 0#u128
    then ok (Array.make 2#usize [ cosine, sine ] : Array Std.I64 2#usize)
    else
      if quadrant = 1#u128
      then
        do
        let i4 ← -. sine
        ok (Array.make 2#usize [ i4, cosine ] : Array Std.I64 2#usize)
      else
        if quadrant = 2#u128
        then
          do
          let i4 ← -. cosine
          let i5 ← -. sine
          ok (Array.make 2#usize [ i4, i5 ] : Array Std.I64 2#usize)
        else
          do
          let i4 ← -. cosine
          ok (Array.make 2#usize [ sine, i4 ] : Array Std.I64 2#usize)
  let i4 ← Array.index_usize pair 0#usize
  let qi ← free_surface.phase.interval i4
  let i5 ← Array.index_usize pair 1#usize
  let qi1 ← free_surface.phase.interval i5
  ok { cosine := qi, sine := qi1 }

/-- [navier::free_surface::phase::{navier::free_surface::phase::PhaseEnclosure}::sine]:
    Source: 'src/free_surface/phase.rs', lines 62:4-64:5
    Visibility: public -/
def free_surface.phase.PhaseEnclosure.impl.sine
  (self : free_surface.phase.PhaseEnclosure) :
  Result free_surface.phase.Q48Interval
  := do
  ok self.sine

/-- [navier::free_surface::phase::{navier::free_surface::phase::PhaseEnclosure}::cosine]:
    Source: 'src/free_surface/phase.rs', lines 58:4-60:5
    Visibility: public -/
def free_surface.phase.PhaseEnclosure.impl.cosine
  (self : free_surface.phase.PhaseEnclosure) :
  Result free_surface.phase.Q48Interval
  := do
  ok self.cosine

/-- [navier::free_surface::phase::{navier::free_surface::phase::Q48Interval}::upper_q48]:
    Source: 'src/free_surface/phase.rs', lines 45:4-47:5
    Visibility: public -/
def free_surface.phase.Q48Interval.upper_q48
  (self : free_surface.phase.Q48Interval) : Result Std.I64 := do
  ok self.upper

/-- [navier::free_surface::phase::{navier::free_surface::phase::Q48Interval}::lower_q48]:
    Source: 'src/free_surface/phase.rs', lines 41:4-43:5
    Visibility: public -/
def free_surface.phase.Q48Interval.lower_q48
  (self : free_surface.phase.Q48Interval) : Result Std.I64 := do
  ok self.lower

/-- [navier::free_surface::phase::{navier::free_surface::phase::TurnCoordinate}::from_word]:
    Source: 'src/free_surface/phase.rs', lines 24:4-26:5
    Visibility: public -/
def free_surface.phase.TurnCoordinate.from_word
  (word : Std.U64) : Result free_surface.phase.TurnCoordinate := do
  ok { word }

/-- [navier::cartesian::stokes3::stress::patch::weights::trig]:
    Source: 'src/cartesian/stokes3/stress/patch/weights.rs', lines 72:0-106:1 -/
def cartesian.stokes3.stress.patch.weights.trig
  (phase : cartesian.stokes3.stress.patch.geometry.Ratio) :
  Result (core.result.Result (Array
    cartesian.stokes3.stress.patch.weights.PatchWeight3 2#usize)
    cartesian.stokes3.stress.patch.PatchTraction3Error)
  := do
  let o ← lift (U128.checked_mul phase.n 4#u128)
  let r ←
    core.option.Option.ok_or o
      cartesian.stokes3.stress.patch.PatchTraction3Error.Capacity
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← core.num.U128.is_multiple_of val phase.d
    if b
    then
      let i ← val / phase.d
      let a ←
        match i with
        | 0#uscalar =>
          do
          let i1 ← cartesian.stokes3.stress.patch.weights.SCALE
          ok (Array.make 2#usize [ i1, 0#i128 ] : Array Std.I128 2#usize)
        | 1#uscalar =>
          do
          let i1 ← cartesian.stokes3.stress.patch.weights.SCALE
          ok (Array.make 2#usize [ 0#i128, i1 ] : Array Std.I128 2#usize)
        | 2#uscalar =>
          do
          let i1 ← cartesian.stokes3.stress.patch.weights.SCALE
          let i2 ← -. i1
          ok (Array.make 2#usize [ i2, 0#i128 ] : Array Std.I128 2#usize)
        | _ =>
          do
          let i1 ← cartesian.stokes3.stress.patch.weights.SCALE
          let i2 ← -. i1
          ok (Array.make 2#usize [ 0#i128, i2 ] : Array Std.I128 2#usize)
      let c ← Array.index_usize a 0#usize
      let s ← Array.index_usize a 1#usize
      let i1 ← lift (IScalar.cast .I64 c)
      let i2 ← lift (IScalar.cast .I64 c)
      let i3 ← lift (IScalar.cast .I64 s)
      let i4 ← lift (IScalar.cast .I64 s)
      ok (core.result.Result.Ok
        (Array.make 2#usize [
          { lower := i1, upper := i2 }, { lower := i3, upper := i4 }
          ]))
    else
      let r1 ← cartesian.stokes3.stress.patch.geometry.Ratio.dyadic phase
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let tc ← free_surface.phase.TurnCoordinate.from_word val1
        let tc1 ← free_surface.phase.TurnCoordinate.from_word 0#u64
        let returned ←
          free_surface.phase.evaluate (Array.make 2#usize [ 1#i32, 0#i32 ])
            (Array.make 2#usize [ tc, tc1 ])
        let qi ← free_surface.phase.PhaseEnclosure.impl.cosine returned
        let i ← free_surface.phase.Q48Interval.lower_q48 qi
        let i1 ← free_surface.phase.Q48Interval.upper_q48 qi
        let pw ← cartesian.stokes3.stress.patch.weights.plain i i1
        let qi1 ← free_surface.phase.PhaseEnclosure.impl.sine returned
        let i2 ← free_surface.phase.Q48Interval.lower_q48 qi1
        let i3 ← free_surface.phase.Q48Interval.upper_q48 qi1
        let pw1 ← cartesian.stokes3.stress.patch.weights.plain i2 i3
        ok (core.result.Result.Ok (Array.make 2#usize [ pw, pw1 ]))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array cartesian.stokes3.stress.patch.weights.PatchWeight3 2#usize)
          (core.convert.FromSame
          cartesian.stokes3.stress.patch.PatchTraction3Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array cartesian.stokes3.stress.patch.weights.PatchWeight3 2#usize)
      (core.convert.FromSame
      cartesian.stokes3.stress.patch.PatchTraction3Error) residual

end NavierPeriodicPatchTractionSource

namespace Navier.PeriodicPatchTractionSource.WeightTrig

open NavierPeriodicPatchTractionSource
open cartesian.stokes3.stress.patch.geometry (Ratio)
open cartesian.stokes3.stress.patch.weights (PatchWeight3 trig plain)
open Navier.FreeSurface PhaseModel
open Navier.Semantics FreeSurfacePhaseEnclosure

set_option autoImplicit false

private theorem evaluate_call (mode : Array I32 2#usize)
    (coordinates : Array free_surface.phase.TurnCoordinate 2#usize) :
    free_surface.phase.evaluate mode coordinates =
      NavierFreeSurfacePhaseSource.free_surface.phase.evaluate mode coordinates := by
  with_unfolding_all rfl

private theorem scale_call : cartesian.stokes3.stress.patch.weights.SCALE = ok 281474976710656#i128 := by
  with_unfolding_all rfl

private theorem negative_scale_call : (-. (281474976710656#i128)) = ok (-281474976710656)#i128 :=
  rfl

private theorem max_call (a b : I128) :
    NavierPeriodicPatchTractionSource.core.cmp.Ord.max.default core.cmp.OrdI128 a b =
      ok (if b.val < a.val then a else b) := by
  change (do let lower ← ok (decide (b.val < a.val)); ok (if lower then a else b)) = _
  by_cases lower : b.val < a.val <;> simp [lower]

private theorem min_call (a b : I128) :
    NavierPeriodicPatchTractionSource.core.cmp.Ord.min.trait_default core.cmp.OrdI128 a b =
      ok (if b.val < a.val then b else a) := by
  change (do let lower ← ok (decide (b.val < a.val)); ok (if lower then b else a)) = _
  by_cases lower : b.val < a.val <;> simp [lower]

private theorem four_returns (phase : Ratio) (reduced : phase.n.val < phase.d.val)
    (bounded : phase.d.val ≤ 2 ^ 118) :
    ∃ output, U128.checked_mul phase.n 4#u128 = some output ∧ output.val = phase.n.val * 4 := by
  have spec := U128.checked_mul_bv_spec phase.n 4#u128
  cases called : U128.checked_mul phase.n 4#u128 with
  | none =>
    rw [called] at spec
    change U128.max < phase.n.val * 4 at spec
    have capacity : 2 ^ 120 ≤ U128.max := by norm_num [U128.max, U128.numBits]
    omega
  | some output =>
    rw [called] at spec
    exact ⟨output, rfl, spec.2.1⟩

/-- At integer quarter turns the native path returns exact degenerate intervals. -/
theorem trig_quadrant_returns (phase : Ratio) (reduced : phase.n.val < phase.d.val)
    (bounded : phase.d.val ≤ 2 ^ 118) (quadrant : (phase.n.val * 4) % phase.d.val = 0) :
    ∃ cosine sine : I64, trig phase = ok (.Ok (Array.make 2#usize [⟨cosine,cosine⟩,⟨sine,sine⟩])) ∧
      (cosine.val : ℝ) / 2 ^ 48 = Real.cos (2 * Real.pi * ((phase.n.val : ℝ) / phase.d.val)) ∧
      (sine.val : ℝ) / 2 ^ 48 = Real.sin (2 * Real.pi * ((phase.n.val : ℝ) / phase.d.val)) := by
  obtain ⟨four, fourCall, fourValue⟩ := four_returns phase reduced bounded
  obtain ⟨check, flagCall, flagValue⟩ := spec_imp_exists (core.num.U128.is_multiple_of.spec four phase.d)
  have exactFlag : check = true := by simp [flagValue, fourValue, quadrant]
  have positive := Nat.zero_lt_of_lt reduced
  obtain ⟨which, divideCall, divideValue⟩ := spec_imp_exists (U128.div_spec four (y := phase.d) positive.ne')
  have range : which.val < 4 := by
    rw [divideValue]
    apply (Nat.div_lt_iff_lt_mul positive).2
    rw [fourValue, Nat.mul_comm 4]
    exact Nat.mul_lt_mul_of_pos_right reduced (by decide)
  have meaning : phase.n.val * 4 = which.val * phase.d.val := by
    have modZero : four.val % phase.d.val = 0 := by rwa [fourValue]
    rw [← fourValue]
    simpa only [← divideValue, modZero, Nat.add_zero] using
      (Nat.div_add_mod' four.val phase.d.val).symm
  have positiveR : (0 : ℝ) < (phase.d.val : ℝ) := by exact_mod_cast positive
  have phaseValue : (phase.n.val : ℝ) / (phase.d.val : ℝ) = (which.val : ℝ) / 4 :=
    (div_eq_div_iff positiveR.ne' (by norm_num)).2 (by exact_mod_cast meaning)
  have angle : 2 * Real.pi * ((phase.n.val : ℝ) / phase.d.val) = (which.val : ℝ) * (Real.pi / 2) := by
    rw [phaseValue]
    ring
  have three : 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
  have cases : which.val = 0 ∨ which.val = 1 ∨ which.val = 2 ∨ which.val = 3 := by omega
  rw [angle]
  have baseCall : trig phase = (do
      let pair ← match which with
        | 0#uscalar => do
          let scale ← cartesian.stokes3.stress.patch.weights.SCALE
          ok (Array.make 2#usize [scale, 0#i128] : Array I128 2#usize)
        | 1#uscalar => do
          let scale ← cartesian.stokes3.stress.patch.weights.SCALE
          ok (Array.make 2#usize [0#i128, scale] : Array I128 2#usize)
        | 2#uscalar => do
          let scale ← cartesian.stokes3.stress.patch.weights.SCALE
          let negative ← -. scale
          ok (Array.make 2#usize [negative, 0#i128] : Array I128 2#usize)
        | _ => do
          let scale ← cartesian.stokes3.stress.patch.weights.SCALE
          let negative ← -. scale
          ok (Array.make 2#usize [0#i128, negative] : Array I128 2#usize)
      let c ← Array.index_usize pair 0#usize
      let s ← Array.index_usize pair 1#usize
      ok (.Ok (Array.make 2#usize [⟨IScalar.cast .I64 c, IScalar.cast .I64 c⟩,
        ⟨IScalar.cast .I64 s, IScalar.cast .I64 s⟩]))) := by
    simp only [trig, fourCall, lift, bind_tc_ok, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, flagCall, exactFlag, if_true, divideCall]
  rcases cases with h | h | h | h
  · have word : which = 0#u128 := UScalar.eq_of_val_eq h
    refine ⟨281474976710656#i64, 0#i64, ?_, ?_, ?_⟩
    · rw [baseCall, word]
      simp only [scale_call, bind_tc_ok]
      rfl
    · norm_num [h]
    · norm_num [h]
  · have word : which = 1#u128 := UScalar.eq_of_val_eq h
    refine ⟨0#i64, 281474976710656#i64, ?_, ?_, ?_⟩
    · rw [baseCall, word]
      simp only [scale_call, bind_tc_ok]
      rfl
    · norm_num [h, Real.cos_pi_div_two]
    · norm_num [h, Real.sin_pi_div_two]
  · have word : which = 2#u128 := UScalar.eq_of_val_eq h
    have twice : 2 * (Real.pi / 2) = Real.pi := by ring
    refine ⟨(-281474976710656)#i64, 0#i64, ?_, ?_, ?_⟩
    · rw [baseCall, word]
      simp only [scale_call, bind_tc_ok, negative_scale_call]
      rfl
    · norm_num [h, twice]
    · norm_num [h, twice]
  · have word : which = 3#u128 := UScalar.eq_of_val_eq h
    refine ⟨0#i64, (-281474976710656)#i64, ?_, ?_, ?_⟩
    · rw [baseCall, word]
      simp only [scale_call, bind_tc_ok, negative_scale_call]
      rfl
    · norm_num [h, three, Real.cos_add_pi]
    · norm_num [h, three, Real.sin_add_pi]

local notation "Q" => (2 : ℝ) ^ 48
local notation "scaleWord" => 281474976710656#i128
local notation "negativeScale" => (-281474976710656)#i128
local notation "rootLow" => cartesian.stokes3.stress.patch.weights.ROOT_LO
local notation "rootHigh" => 398065729532861#i128

private theorem phase_scale : (PhaseModel.scale : ℝ) = Q := by norm_num [PhaseModel.scale]

private theorem root_step : rootLow + 1#i128 = ok rootHigh := by
  with_unfolding_all rfl

private theorem signed_value (value : ℤ) (lower : -(2 ^ 98) ≤ value) (upper : value ≤ 2 ^ 98) :
    ∃ output, IScalar.tryMk .I128 value = ok output ∧ output.val = value := by
  have fit : IScalar.inBounds .I128 value := by unfold IScalar.inBounds; scalar_tac
  have spec := IScalar.tryMk_eq .I128 value
  cases actual : IScalar.tryMk .I128 value with
  | ok output =>
    rw [actual] at spec
    exact ⟨output, rfl, spec.1⟩
  | fail error =>
    rw [actual] at spec
    exact False.elim (spec fit)
  | div =>
    rw [actual] at spec
    exact False.elim spec

private theorem negate_small (value : I128) (lower : -(2 ^ 98) ≤ value.val) (upper : value.val ≤ 2 ^ 98) :
    ∃ output, (-. value) = ok output ∧ output.val = - value.val :=
  signed_value (-value.val) (by omega) (by omega)

private theorem divide_small (n d : I128) (lower : -(2 ^ 98) ≤ n.val) (upper : n.val ≤ 2 ^ 98)
    (large : 2 ^ 48 ≤ d.val) :
    ∃ output, core.num.I128.div_euclid n d = ok output ∧
      -(2 ^ 50) ≤ output.val ∧ output.val ≤ 2 ^ 50 := by
  have positive : 0 < d.val := by omega
  have scale : (2 : ℤ) ^ 98 ≤ (2 ^ 50) * d.val := by
    have := mul_le_mul_of_nonneg_left large (by norm_num : (0 : ℤ) ≤ 2 ^ 50)
    norm_num at this ⊢
    exact this
  have lowerQ : -(2 ^ 50) ≤ n.val / d.val := (Int.le_ediv_iff_mul_le positive).2 (by
    rw [neg_mul]
    omega)
  have upperQ : n.val / d.val ≤ 2 ^ 50 := by
    have exactBound : n.val < (2 ^ 50 + 1) * d.val := by
      rw [add_mul, one_mul]
      omega
    have strict := (Int.ediv_lt_iff_lt_mul positive).2 exactBound
    omega
  obtain ⟨output, actual, value⟩ := signed_value (n.val / d.val) (by omega) (by omega)
  refine ⟨output, by simp only [core.num.I128.div_euclid, if_neg positive.ne', actual], ?_⟩
  exact value.symm ▸ ⟨lowerQ, upperQ⟩

private theorem quotient_small (n : I128) (upper : Bool)
    (lo : -(2 ^ 98) ≤ n.val) (hi : n.val ≤ 2 ^ 98) :
    ∃ output, cartesian.stokes3.stress.patch.weights.quotient n rootLow rootHigh upper = ok output ∧
      -(2 ^ 50) ≤ output.val ∧ output.val ≤ 2 ^ 50 := by
  let d := if (n ≥ 0#i128) = (upper = true) then rootLow else rootHigh
  have large : 2 ^ 48 ≤ d.val := by
    unfold d
    split <;> norm_num [cartesian.stokes3.stress.patch.weights.ROOT_LO]
  have selection : cartesian.stokes3.stress.patch.weights.quotient n rootLow rootHigh upper =
      if upper then cartesian.stokes3.stress.patch.weights.ceil n d
      else core.num.I128.div_euclid n d := by
    by_cases sign : (n ≥ 0#i128) = (upper = true)
    · simp only [cartesian.stokes3.stress.patch.weights.quotient, d, if_pos sign, bind_tc_ok]
    · simp only [cartesian.stokes3.stress.patch.weights.quotient, d, if_neg sign, bind_tc_ok]
  rw [selection]
  cases upper
  · exact divide_small n d lo hi large
  · obtain ⟨negative, negated, negValue⟩ := negate_small n lo hi
    obtain ⟨floor, divided, floorLow, floorHigh⟩ :=
      divide_small negative d (by rw [negValue]; omega) (by rw [negValue]; omega) large
    obtain ⟨output, flipped, outValue⟩ := negate_small floor (by omega) (by omega)
    refine ⟨output, ?_, by rw [outValue]; omega, by rw [outValue]; omega⟩
    simp only [if_true, cartesian.stokes3.stress.patch.weights.ceil, negated,
      bind_tc_ok, divided, flipped]

private theorem phase_cap (interval : free_surface.phase.Q48Interval) (approximate : ℝ)
    (contains : FreeSurfacePhaseEnclosure.Contains interval (Real.sqrt 2 * approximate))
    (width : interval.upper.val - interval.lower.val = 128)
    (unit : |approximate| ≤ 1) :
    (-(2 ^ 50) ≤ interval.lower.val ∧ interval.lower.val ≤ 2 ^ 50) ∧
      (-(2 ^ 50) ≤ interval.upper.val ∧ interval.upper.val ≤ 2 ^ 50) := by
  have rootNonnegative := Real.sqrt_nonneg (2 : ℝ)
  have rootBound : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have approxBound := abs_le.mp unit
  have lowerTarget : -2 ≤ Real.sqrt 2 * approximate := by
    have bound := mul_le_mul_of_nonneg_left approxBound.1 rootNonnegative
    linarith only [bound, rootBound]
  have upperTarget : Real.sqrt 2 * approximate ≤ 2 := by
    have bound := mul_le_mul_of_nonneg_left approxBound.2 rootNonnegative
    linarith only [bound, rootBound]
  have Qpos : 0 < Q := by positivity
  have phaseLow : (interval.lower.val : ℝ) / Q ≤ Real.sqrt 2 * approximate := by
    simpa only [phase_scale] using contains.1
  have phaseHigh : Real.sqrt 2 * approximate ≤ (interval.upper.val : ℝ) / Q := by
    simpa only [phase_scale] using contains.2
  have upperL := (div_le_iff₀ Qpos).1 (phaseLow.trans upperTarget)
  have lowerU := (le_div_iff₀ Qpos).1 (lowerTarget.trans phaseHigh)
  have widthR : (interval.upper.val : ℝ) - (interval.lower.val : ℝ) = 128 := by exact_mod_cast width
  have lowL : -(2 : ℝ)^50 ≤ (interval.lower.val : ℝ) := by linarith only [lowerU,widthR]
  have highL : (interval.lower.val : ℝ) ≤ (2 : ℝ)^50 := by linarith only [upperL]
  have lowU : -(2 : ℝ)^50 ≤ (interval.upper.val : ℝ) := by linarith only [lowerU]
  have highU : (interval.upper.val : ℝ) ≤ (2 : ℝ)^50 := by linarith only [upperL,widthR]
  exact ⟨⟨by exact_mod_cast lowL, by exact_mod_cast highL⟩,
    ⟨by exact_mod_cast lowU, by exact_mod_cast highU⟩⟩

private theorem product_q48 (input : I64) (lower : -(2 ^ 50) ≤ input.val) (upper : input.val ≤ 2 ^ 50) :
    ∃ output, core.convert.num.FromI128I64.from input * scaleWord = ok output ∧
      output.val = input.val * 2 ^ 48 ∧ -(2 ^ 98) ≤ output.val ∧ output.val ≤ 2 ^ 98 := by
  have scaledLower : -(2 ^ 98) ≤ input.val * 2 ^ 48 := by linarith only [lower]
  have scaledUpper : input.val * 2 ^ 48 ≤ 2 ^ 98 := by linarith only [upper]
  have widen := core.convert.num.FromI128I64.from_val_eq input
  have scaleVal : (scaleWord).val = 2 ^ 48 := by decide
  obtain ⟨output, called, value⟩ := spec_imp_exists
    (I128.mul_spec (x := core.convert.num.FromI128I64.from input) (y := scaleWord)
      (by rw [widen,scaleVal]; scalar_tac)
      (by rw [widen,scaleVal]; scalar_tac))
  rw [widen,scaleVal] at value
  exact ⟨output, called, value, value.symm ▸ scaledLower, value.symm ▸ scaledUpper⟩

/-- The ordinary phase return carries a normalized sqrt(2) bracket.
The native division, pad and clamp give an outward bracket for the exact phase. -/
theorem plain_returns (interval : free_surface.phase.Q48Interval) (approximate target : ℝ)
    (contains : FreeSurfacePhaseEnclosure.Contains interval (Real.sqrt 2 * approximate))
    (width : interval.upper.val - interval.lower.val = 128)
    (approxUnit : |approximate| ≤ 1) (exactUnit : |target| ≤ 1)
    (pad : |target - approximate| ≤ 1 / Q) :
    ∃ output, plain interval.lower interval.upper = ok output ∧
      (output.lower.val : ℝ) / Q ≤ target ∧ target ≤ (output.upper.val : ℝ) / Q := by
  obtain ⟨⟨lowLower,lowUpper⟩,⟨highLower,highUpper⟩⟩ := phase_cap interval approximate contains width approxUnit
  obtain ⟨loN, loProduct, loValue, loFitMin, loFitMax⟩ := product_q48 interval.lower lowLower lowUpper
  obtain ⟨hiN, hiProduct, hiValue, hiFitMin, hiFitMax⟩ := product_q48 interval.upper highLower highUpper
  obtain ⟨lo, loCall, loMin, loMax⟩ := quotient_small loN false loFitMin loFitMax
  obtain ⟨hi, hiCall, hiMin, hiMax⟩ := quotient_small hiN true hiFitMin hiFitMax
  obtain ⟨lowPad, lowPadCall, lowPadValue⟩ := spec_imp_exists
    (I128.sub_spec (x := lo) (y := 1#i128) (by scalar_tac) (by scalar_tac))
  obtain ⟨highPad, highPadCall, highPadValue⟩ := spec_imp_exists
    (I128.add_spec (x := hi) (y := 1#i128) (by scalar_tac) (by scalar_tac))
  let clampedLo := if (negativeScale).val < lowPad.val then lowPad else negativeScale
  let clampedHi := if (scaleWord).val < highPad.val then scaleWord else highPad
  have lowClamp := max_call lowPad negativeScale
  have highClamp := min_call highPad scaleWord
  have lowFit : IScalar.min .I64 ≤ clampedLo.val ∧ clampedLo.val ≤ IScalar.max .I64 := by
    unfold clampedLo
    split <;> scalar_tac
  have highFit : IScalar.min .I64 ≤ clampedHi.val ∧ clampedHi.val ≤ IScalar.max .I64 := by
    unfold clampedHi
    split <;> scalar_tac
  have lowCast : (IScalar.cast .I64 clampedLo).val = clampedLo.val := by
    simpa only [lift, spec_ok] using IScalar.cast_inBounds_spec .I64 clampedLo lowFit
  have highCast : (IScalar.cast .I64 clampedHi).val = clampedHi.val := by
    simpa only [lift, spec_ok] using IScalar.cast_inBounds_spec .I64 clampedHi highFit
  refine ⟨⟨IScalar.cast .I64 clampedLo, IScalar.cast .I64 clampedHi⟩, ?_, ?_⟩
  · have clampLoCall : NavierPeriodicPatchTractionSource.core.cmp.Ord.max.default core.cmp.OrdI128
        lowPad negativeScale = ok clampedLo := lowClamp
    have clampHiCall : NavierPeriodicPatchTractionSource.core.cmp.Ord.min.trait_default core.cmp.OrdI128
        highPad scaleWord = ok clampedHi := highClamp
    simp only [plain, lift, bind_tc_ok, scale_call, root_step, loProduct, hiProduct,
      loCall, hiCall, lowPadCall, highPadCall, negative_scale_call, clampLoCall, clampHiCall]
  · change ((IScalar.cast .I64 clampedLo).val : ℝ) / Q ≤ target ∧
      target ≤ ((IScalar.cast .I64 clampedHi).val : ℝ) / Q
    rw [lowCast, highCast]
    have Qpos : 0 < Q := by positivity
    have rootPos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    have brackets := Navier.Grid3.XPatchWeightClamps.trig_denominator_bounds
    have rootPositive : 0 < (rootLow).val := by norm_num [cartesian.stokes3.stress.patch.weights.ROOT_LO]
    have rootLower : ((rootLow).val : ℝ) ≤ Real.sqrt 2 * Q := by
      rw [cartesian.stokes3.stress.patch.weights.ROOT_LO]
      exact brackets.1.le
    have rootUpper : Real.sqrt 2 * Q ≤ ((rootHigh).val : ℝ) := brackets.2.le
    have lowQuot := WeightQuotient.quotient_successful loN rootLow rootHigh lo false
      (Real.sqrt 2 * Q) rootPositive rootLower rootUpper loCall
    have highQuot := WeightQuotient.quotient_successful hiN rootLow rootHigh hi true
      (Real.sqrt 2 * Q) rootPositive rootLower rootUpper hiCall
    have lowScaled : (loN.val : ℝ) = (interval.lower.val : ℝ) * Q := by exact_mod_cast loValue
    have highScaled : (hiN.val : ℝ) = (interval.upper.val : ℝ) * Q := by exact_mod_cast hiValue
    simp only [lowScaled, mul_div_mul_right _ _ Qpos.ne'] at lowQuot
    simp only [if_true, highScaled, mul_div_mul_right _ _ Qpos.ne'] at highQuot
    have phaseLow : (interval.lower.val : ℝ) / Q ≤ Real.sqrt 2 * approximate := by
      simpa only [phase_scale] using contains.1
    have phaseHigh : Real.sqrt 2 * approximate ≤ (interval.upper.val : ℝ) / Q := by
      simpa only [phase_scale] using contains.2
    have approxLow : (lo.val : ℝ) / Q ≤ approximate := calc
      _ ≤ ((interval.lower.val : ℝ) / Real.sqrt 2) / Q := div_le_div_of_nonneg_right lowQuot Qpos.le
      _ = ((interval.lower.val : ℝ) / Q) / Real.sqrt 2 := by simp only [div_div, mul_comm]
      _ ≤ approximate := (div_le_iff₀ rootPos).2 (by simpa only [mul_comm] using phaseLow)
    have approxHigh : approximate ≤ (hi.val : ℝ) / Q := calc
      _ ≤ ((interval.upper.val : ℝ) / Q) / Real.sqrt 2 := (le_div_iff₀ rootPos).2
        (by simpa only [mul_comm] using phaseHigh)
      _ = ((interval.upper.val : ℝ) / Real.sqrt 2) / Q := by simp only [div_div, mul_comm]
      _ ≤ _ := div_le_div_of_nonneg_right highQuot Qpos.le
    obtain ⟨padLow,padHigh⟩ := abs_le.mp pad
    have plainLow : (lowPad.val : ℝ) / Q ≤ target := by
      rw [lowPadValue, Int.cast_sub, show ((1#i128).val : ℝ) = 1 by norm_num, sub_div]
      linarith only [approxLow,padLow]
    have plainHigh : target ≤ (highPad.val : ℝ) / Q := by
      rw [highPadValue, Int.cast_add, show ((1#i128).val : ℝ) = 1 by norm_num, add_div]
      linarith only [approxHigh,padHigh]
    constructor
    · unfold clampedLo
      split
      · exact plainLow
      · norm_num
        exact (abs_le.mp exactUnit).1
    · unfold clampedHi
      split
      · norm_num
        exact (abs_le.mp exactUnit).2
      · exact plainHigh

/-- The actual emitted two weights enclose the ordinary cosine and sine at the
original reduced rational phase. Output order is cosine, then sine. -/
theorem trig_returns (phase : Ratio) (reduced : phase.n.val < phase.d.val)
    (bounded : phase.d.val ≤ 2 ^ 118) :
    let angle := 2 * Real.pi * ((phase.n.val : ℝ) / phase.d.val)
    ∃ cosine sine : PatchWeight3, trig phase = ok (.Ok (Array.make 2#usize [cosine,sine])) ∧
      ((cosine.lower.val : ℝ) / Q ≤ Real.cos angle ∧ Real.cos angle ≤ (cosine.upper.val : ℝ) / Q) ∧
      ((sine.lower.val : ℝ) / Q ≤ Real.sin angle ∧ Real.sin angle ≤ (sine.upper.val : ℝ) / Q) := by
  let angle := 2 * Real.pi * ((phase.n.val : ℝ) / phase.d.val)
  change ∃ cosine sine : PatchWeight3, trig phase = ok (.Ok (Array.make 2#usize [cosine,sine])) ∧
    ((cosine.lower.val : ℝ) / Q ≤ Real.cos angle ∧ Real.cos angle ≤ (cosine.upper.val : ℝ) / Q) ∧
    ((sine.lower.val : ℝ) / Q ≤ Real.sin angle ∧ Real.sin angle ≤ (sine.upper.val : ℝ) / Q)
  by_cases quadrant : (phase.n.val * 4) % phase.d.val = 0
  · obtain ⟨cosine,sine,called,cosineValue,sineValue⟩ :=
      trig_quadrant_returns phase reduced bounded quadrant
    exact ⟨⟨cosine,cosine⟩,⟨sine,sine⟩,called,⟨cosineValue.le,cosineValue.ge⟩,
      ⟨sineValue.le,sineValue.ge⟩⟩
  · obtain ⟨four,fourCall,fourValue⟩ := four_returns phase reduced bounded
    obtain ⟨flag,flagCall,flagValue⟩ := spec_imp_exists (core.num.U128.is_multiple_of.spec four phase.d)
    have notQuadrant : flag = false := by
      cases branch : flag with
      | false => rfl
      | true =>
        exfalso
        apply quadrant
        simpa [branch, fourValue] using flagValue
    obtain ⟨word,dyadicCall,_,_,error⟩ :=
      RatioDyadic.dyadic_returns phase (Nat.zero_lt_of_lt reduced) bounded reduced
    let approximateAngle := 2 * Real.pi * ((word.val : ℝ) / 2 ^ 64)
    let mode : Array I32 2#usize := Array.make 2#usize [1#i32,0#i32]
    let coordinates : Array free_surface.phase.TurnCoordinate 2#usize :=
      Array.make 2#usize [⟨word⟩,⟨0#u64⟩]
    obtain ⟨returned,provedEvaluate,phaseBounds⟩ :=
      FreeSurfacePhaseEnclosure.evaluate_encloses mode coordinates
    have m0 : PhaseSource.arrayWord mode 0 = 1#i32 := rfl
    have m1 : PhaseSource.arrayWord mode 1 = 0#i32 := rfl
    have t0 : (PhaseSource.arrayWord coordinates 0).word = word := rfl
    have t1 : (PhaseSource.arrayWord coordinates 1).word = 0#u64 := rfl
    have angleValue : FreeSurfacePhaseEnclosure.inputAngle mode coordinates = approximateAngle := by
      rw [FreeSurfacePhaseEnclosure.inputAngle, FreeSurfacePhaseGeometry.dotAngle, m0, m1, t0, t1]
      unfold approximateAngle
      norm_num [PhaseModel.period]
      ring
    have cosineBounds := phaseBounds.cosine
    have sineBounds := phaseBounds.sine
    rw [angleValue] at cosineBounds sineBounds
    have ⟨cosinePad,sinePad⟩ := Navier.Grid3.XPatchWeightClamps.trig_q64_pad error.le
    obtain ⟨cosine,cosineCall,cosineEnclosure⟩ := plain_returns returned.cosine
      (Real.cos approximateAngle) (Real.cos angle) cosineBounds phaseBounds.cosine_width
      (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) cosinePad.le
    obtain ⟨sine,sineCall,sineEnclosure⟩ := plain_returns returned.sine
      (Real.sin approximateAngle) (Real.sin angle) sineBounds phaseBounds.sine_width
      (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) sinePad.le
    have actualEvaluate := (evaluate_call mode coordinates).trans provedEvaluate
    dsimp only [mode,coordinates] at actualEvaluate
    refine ⟨cosine,sine,?_,cosineEnclosure,sineEnclosure⟩
    simp only [trig, fourCall, lift, bind_tc_ok, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, flagCall, notQuadrant,
      Bool.false_eq_true, if_false, dyadicCall, free_surface.phase.TurnCoordinate.from_word,
      actualEvaluate, free_surface.phase.PhaseEnclosure.impl.cosine,
      free_surface.phase.PhaseEnclosure.impl.sine, free_surface.phase.Q48Interval.lower_q48,
      free_surface.phase.Q48Interval.upper_q48, cosineCall, sineCall]

end Navier.PeriodicPatchTractionSource.WeightTrig

/-- info: 'Navier.PeriodicPatchTractionSource.WeightTrig.trig_quadrant_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PeriodicPatchTractionSource.WeightTrig.trig_quadrant_returns

/-- info: 'Navier.PeriodicPatchTractionSource.WeightTrig.plain_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PeriodicPatchTractionSource.WeightTrig.plain_returns

/-- info: 'Navier.PeriodicPatchTractionSource.WeightTrig.trig_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PeriodicPatchTractionSource.WeightTrig.trig_returns
