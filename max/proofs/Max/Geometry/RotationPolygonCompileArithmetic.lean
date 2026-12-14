import Max.Geometry.RotationPolygonCompileArithmeticWide
import Max.BackwardEuler.AttenuatedGridRow

/-! Native preconditions, transport, and determinants for shared-grid row compilation. -/

namespace Max.RotationPolygonCompileArithmetic

open Aeneas Aeneas.Std Result WP
open MaxRotationPolygonSource.rotation_polygon (Damping)
open MaxRotationPolygonSource.rotation_polygon.compiler
open AttenuatedGridRow (Point delta det factor transport triangle)

set_option autoImplicit false

def gridPoint (v : GridVertex) : Point := (v.x.val, v.y.val)

def targetPoint (t : GridTarget) : Point := (t.x.val, t.y.val)

def targetScale (t : GridTarget) : ℤ := t.denominator.val

/-- The physical disk together with a native unsigned grid denominator gives this guard. -/
def VertexFits (v : GridVertex) : Prop := |v.x.val| < 2 ^ 62 ∧ |v.y.val| < 2 ^ 62

/-- Transporting a guarded vertex at precision at most 32 gives these bounds. -/
def TargetFits (t : GridTarget) : Prop :=
  t.denominator.val ≤ 5 * 2 ^ 32 ∧ |t.x.val| ≤ 2 ^ 97 ∧ |t.y.val| ≤ 2 ^ 97

private theorem abs_sub (x y : ℤ) : |x - y| ≤ |x| + |y| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)

private theorem mul128 (a b : I128) {m n : ℤ} (ha : |a.val| ≤ m) (hb : |b.val| ≤ n)
    (fits : m * n ≤ 2 ^ 127 - 1) :
    ∃ out, a * b = ok out ∧ out.val = a.val * b.val ∧ |out.val| ≤ m * n := by
  have bound : |a.val * b.val| ≤ m * n := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h := fit128 (bound.trans fits)
  obtain ⟨out, run, val⟩ := spec_imp_exists (I128.mul_spec h.1 h.2)
  exact ⟨out, run, val, val.symm ▸ bound⟩

private theorem add128 (a b : I128) {m n : ℤ} (ha : |a.val| ≤ m) (hb : |b.val| ≤ n)
    (fits : m + n ≤ 2 ^ 127 - 1) :
    ∃ out, a + b = ok out ∧ out.val = a.val + b.val ∧ |out.val| ≤ m + n := by
  have bound := (abs_add_le a.val b.val).trans (add_le_add ha hb)
  have h := fit128 (bound.trans fits)
  obtain ⟨out, run, val⟩ := spec_imp_exists (I128.add_spec h.1 h.2)
  exact ⟨out, run, val, val.symm ▸ bound⟩

private theorem sub128 (a b : I128) {m n : ℤ} (ha : |a.val| ≤ m) (hb : |b.val| ≤ n)
    (fits : m + n ≤ 2 ^ 127 - 1) :
    ∃ out, a - b = ok out ∧ out.val = a.val - b.val ∧ |out.val| ≤ m + n := by
  have bound := (abs_sub a.val b.val).trans (add_le_add ha hb)
  have h := fit128 (bound.trans fits)
  obtain ⟨out, run, val⟩ := spec_imp_exists (I128.sub_spec h.1 h.2)
  exact ⟨out, run, val, val.symm ▸ bound⟩

private theorem neg128 (x : I128) {m : ℤ} (h : |x.val| ≤ m) (fit : m ≤ 2 ^ 127 - 1) :
    ∃ out, -. x = ok out ∧ out.val = -x.val ∧ |out.val| ≤ m := by
  obtain ⟨out, run, val⟩ := spec_imp_exists (HNeg.hNeg.step x (by
    rw [IScalar.min_IScalarTy_I128_eq, I128.min_eq]
    obtain ⟨lower, _⟩ := abs_le.1 (h.trans fit)
    omega))
  exact ⟨out, run, val, by rw [val, abs_neg]; exact h⟩

private theorem grid_edge (a b : I64) (ha : |a.val| < 2 ^ 62) (hb : |b.val| < 2 ^ 62) :
    ∃ out, b - a = ok out ∧ out.val = b.val - a.val := by
  have h : |b.val - a.val| < 2 ^ 63 := (abs_sub _ _).trans_lt (by omega)
  have fits := abs_lt.1 h
  exact spec_imp_exists (I64.sub_spec
    (by rw [I64.min_eq]; exact fits.1.le)
    (by rw [I64.max_eq]; exact Int.le_sub_one_of_lt fits.2))

/-- The captured transport executes in signed 128-bit arithmetic and implements the pure grid map. -/
theorem target_transport_spec (source : GridVertex) (damping : Damping) (b : ℕ)
    (bmax : b ≤ 32) (hs : VertexFits source)
    (hn : damping.numerator.val = 2 ^ b - 1)
    (hd : damping.rotation_denominator.val = 5 * 2 ^ b) :
    ∃ t, GridTarget.transport source damping = ok t ∧ TargetFits t ∧
      targetPoint t = transport b (gridPoint source) ∧ targetScale t = factor b := by
  obtain ⟨x, xRun, xValue⟩ := spec_imp_exists (cast_i64 source.x)
  obtain ⟨y, yRun, yValue⟩ := spec_imp_exists (cast_i64 source.y)
  obtain ⟨f, fRun, fValue⟩ := spec_imp_exists (cast_u64 damping.numerator)
  have powBound : (2 : ℕ) ^ b ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) bmax
  have fNat : damping.numerator.val ≤ 2 ^ 32 := by omega
  have fBound : |f.val| ≤ (2 : ℤ) ^ 32 := by
    rw [fValue, abs_of_nonneg (by positivity)]
    exact_mod_cast fNat
  have xBound : |x.val| ≤ 2 ^ 62 := xValue.symm ▸ hs.1.le
  have yBound : |y.val| ≤ 2 ^ 62 := yValue.symm ▸ hs.2.le
  obtain ⟨threeX, x3Run, x3Value, x3Bound⟩ := mul128 3#i128 x
    (by decide : |(3#i128 : I128).val| ≤ 3) xBound (by decide)
  obtain ⟨fourY, y4Run, y4Value, y4Bound⟩ := mul128 4#i128 y
    (by decide : |(4#i128 : I128).val| ≤ 4) yBound (by decide)
  obtain ⟨mixX, mxRun, mxValue, mxBound⟩ := add128 threeX fourY x3Bound y4Bound (by decide)
  obtain ⟨outX, oxRun, oxValue, oxBound⟩ := mul128 f mixX fBound mxBound (by decide)
  obtain ⟨fourX, x4Run, x4Value, x4Bound⟩ := mul128 (-4)#i128 x
    (by decide : |((-4)#i128 : I128).val| ≤ 4) xBound (by decide)
  obtain ⟨threeY, y3Run, y3Value, y3Bound⟩ := mul128 3#i128 y
    (by decide : |(3#i128 : I128).val| ≤ 3) yBound (by decide)
  obtain ⟨mixY, myRun, myValue, myBound⟩ := add128 fourX threeY x4Bound y3Bound (by decide)
  obtain ⟨outY, oyRun, oyValue, oyBound⟩ := mul128 f mixY fBound myBound (by decide)
  refine ⟨⟨outX, outY, damping.rotation_denominator⟩, ?_, ?_, ?_, ?_⟩
  · simp [GridTarget.transport, xRun, yRun, fRun, x3Run, y4Run, mxRun, oxRun,
      x4Run, y3Run, myRun, oyRun]
  · refine ⟨?_, oxBound.trans (by decide), oyBound.trans (by decide)⟩
    change damping.rotation_denominator.val ≤ 5 * 2 ^ 32
    rw [hd]
    exact Nat.mul_le_mul_left 5 powBound
  · have fInt : f.val = (2 : ℤ) ^ b - 1 := by
      rw [fValue, hn, Nat.cast_sub (Nat.one_le_pow b 2 (by decide))]
      push_cast
      rfl
    simp only [targetPoint, gridPoint, transport, oxValue, oyValue, mxValue, myValue, x3Value,
      x4Value, y3Value, y4Value, xValue, yValue, fInt]
    rfl
  · change (damping.rotation_denominator.val : ℤ) = _
    rw [hd]
    push_cast
    rfl

private theorem scaled_coordinate (scale : I128) (value : I64)
    (hs : |scale.val| ≤ 5 * 2 ^ 32) (hv : |value.val| ≤ 2 ^ 63) :
    ∃ wide out, lift (IScalar.cast .I128 value) = ok wide ∧ scale * wide = ok out ∧
      out.val = scale.val * value.val ∧ |out.val| ≤ 5 * 2 ^ 32 * 2 ^ 63 := by
  obtain ⟨wide, wideRun, wideValue⟩ := spec_imp_exists (cast_i64 value)
  obtain ⟨out, outRun, outValue, outBound⟩ := mul128 scale wide hs (wideValue.symm ▸ hv) (by decide)
  exact ⟨wide, out, wideRun, outRun, by rw [outValue, wideValue], outBound⟩

private theorem scale_cast (t : GridTarget) (h : TargetFits t) :
    ∃ scale, lift (UScalar.hcast .I128 t.denominator) = ok scale ∧
      scale.val = targetScale t ∧ |scale.val| ≤ 5 * 2 ^ 32 := by
  obtain ⟨scale, run, val⟩ := spec_imp_exists (cast_u64 t.denominator)
  refine ⟨scale, run, val, ?_⟩
  rw [val, abs_of_nonneg (by positivity)]
  exact_mod_cast h.1

private theorem target_offset_spec (t : GridTarget) (a : GridVertex)
    (ht : TargetFits t) (ha : VertexFits a) :
    ∃ x y, GridTarget.offset t a = ok (x, y) ∧
      (x.val, y.val) = AttenuatedGridRow.residual (targetScale t) (targetPoint t) (gridPoint a) ∧
      |x.val| ≤ 2 ^ 98 ∧ |y.val| ≤ 2 ^ 98 := by
  obtain ⟨scale, scaleRun, scaleVal, scaleBound⟩ := scale_cast t ht
  obtain ⟨x, xRun, xVal⟩ := spec_imp_exists (cast_i64 a.x)
  obtain ⟨y, yRun, yVal⟩ := spec_imp_exists (cast_i64 a.y)
  have hx : |x.val| ≤ 2 ^ 62 := xVal.symm ▸ ha.1.le
  have hy : |y.val| ≤ 2 ^ 62 := yVal.symm ▸ ha.2.le
  obtain ⟨sx, sxRun, sxVal, sxBound⟩ := mul128 scale x scaleBound hx (by decide)
  obtain ⟨sy, syRun, syVal, syBound⟩ := mul128 scale y scaleBound hy (by decide)
  obtain ⟨ox, oxRun, oxVal, oxBound⟩ := sub128 t.x sx ht.2.1 sxBound (by decide)
  obtain ⟨oy, oyRun, oyVal, oyBound⟩ := sub128 t.y sy ht.2.2 syBound (by decide)
  refine ⟨ox, oy, by simp [GridTarget.offset, scaleRun, xRun, yRun, sxRun, syRun, oxRun, oyRun],
    ?_, oxBound.trans (by decide), oyBound.trans (by decide)⟩
  simp only [AttenuatedGridRow.residual, targetPoint, gridPoint, oxVal, oyVal, sxVal, syVal, scaleVal, xVal, yVal]

/-- The native determinant executes exactly for the offsets used by the compiler. -/
theorem determinant_spec (ux uy : I64) (vx vy : I128)
    (hx : |vx.val| ≤ 2 ^ 98) (hy : |vy.val| ≤ 2 ^ 98) :
    ∃ out, determinant ux uy vx vy = ok out ∧
      gridWideValue out = det (ux.val, uy.val) (vx.val, vy.val) ∧
      |gridWideValue out| ≤ 2 ^ 162 := by
  obtain ⟨left, leftRun, leftVal⟩ := grid_product_spec ux vy
  obtain ⟨right, rightRun, rightVal⟩ := grid_product_spec uy vx
  have lBound : |gridWideValue left| ≤ 2 ^ 161 := by
    rw [leftVal, abs_mul]
    exact (mul_le_mul (abs64 ux) hy (abs_nonneg _) (by decide)).trans (by decide)
  have rBound : |gridWideValue right| ≤ 2 ^ 161 := by
    rw [rightVal, abs_mul]
    exact (mul_le_mul (abs64 uy) hx (abs_nonneg _) (by decide)).trans (by decide)
  obtain ⟨out, outRun, outVal⟩ := grid_subtract_spec left right
    (lBound.trans (by decide)) (rBound.trans (by decide))
  refine ⟨out, by simp [determinant, leftRun, rightRun, outRun], by rw [outVal, leftVal, rightVal]; rfl, ?_⟩
  rw [outVal]
  exact ((abs_sub _ _).trans (add_le_add lBound rBound)).trans (by decide)

theorem orientation_spec (t : GridTarget) (a b : GridVertex) (ht : TargetFits t)
    (ha : VertexFits a) (hb : VertexFits b) :
    ∃ out, orientation a b t = ok out ∧ gridWideValue out =
      det (delta (gridPoint b) (gridPoint a)) (AttenuatedGridRow.residual (targetScale t) (targetPoint t) (gridPoint a)) := by
  obtain ⟨x, y, offsetRun, offsetVal, hx, hy⟩ := target_offset_spec t a ht ha
  obtain ⟨ux, uxRun, uxVal⟩ := grid_edge a.x b.x ha.1 hb.1
  obtain ⟨uy, uyRun, uyVal⟩ := grid_edge a.y b.y ha.2 hb.2
  obtain ⟨out, outRun, outVal, _⟩ := determinant_spec ux uy x y hx hy
  refine ⟨out, by simp [orientation, offsetRun, uxRun, uyRun, outRun], ?_⟩
  rw [outVal, offsetVal]
  simp only [delta, gridPoint, uxVal, uyVal]

/-- Decode the unreduced Cramer weights before the compiler removes zero terms. -/
def gridWeightsValue (w : GridWeights) : AttenuatedGridRow.Weights :=
  ⟨gridWideValue w.den, gridWideValue w.n0, gridWideValue w.n1, gridWideValue w.n2⟩

-- Compose captured binds in execution order so kernel checking does not unfold
-- the scalar operations inside the remaining continuation.
private theorem continued {α β : Type} {r : Result α} {a : α}
    {f : α → Result β} {out : β} (run : r = ok a) (next : f a = ok out) :
    (r >>= f) = ok out := by
  rw [run, bind_tc_ok, next]

private theorem continuedPair {α β γ : Type} {r : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} {out : γ} (run : r = ok (a, b)) (next : f a b = ok out) :
    (r >>= uncurry f) = ok out := by
  rw [run, bind_tc_ok, uncurry_apply_pair, next]

theorem triangle_weights_spec (t : GridTarget) (a b c : GridVertex) (ht : TargetFits t)
    (ha : VertexFits a) (hb : VertexFits b) (hc : VertexFits c) :
    ∃ out, triangle_weights t a b c = ok out ∧
      gridWeightsValue out = triangle (targetScale t) (targetPoint t) (gridPoint a) (gridPoint b) (gridPoint c) := by
  obtain ⟨ux, uxRun, uxVal⟩ := grid_edge a.x b.x ha.1 hb.1
  obtain ⟨uy, uyRun, uyVal⟩ := grid_edge a.y b.y ha.2 hb.2
  obtain ⟨vx, vxRun, vxVal⟩ := grid_edge a.x c.x ha.1 hc.1
  obtain ⟨vy, vyRun, vyVal⟩ := grid_edge a.y c.y ha.2 hc.2
  obtain ⟨scale, scaleRun, scaleVal, scaleBound⟩ := scale_cast t ht
  obtain ⟨qx, qy, qRun, qVal, qxBound, qyBound⟩ := target_offset_spec t a ht ha
  obtain ⟨_, sx, vxCast, sxRun, sxVal, sxBound⟩ := scaled_coordinate scale vx scaleBound (abs64 vx)
  obtain ⟨_, sy, vyCast, syRun, syVal, syBound⟩ := scaled_coordinate scale vy scaleBound (abs64 vy)
  obtain ⟨den, denRun, denVal, denBound⟩ := determinant_spec ux uy sx sy
    (sxBound.trans (by decide)) (syBound.trans (by decide))
  obtain ⟨rx, rxRun, rxVal, rxBound⟩ := neg128 qx qxBound (by decide)
  obtain ⟨ry, ryRun, ryVal, ryBound⟩ := neg128 qy qyBound (by decide)
  obtain ⟨n1, n1Run, n1Val, n1Bound⟩ := determinant_spec vx vy rx ry rxBound ryBound
  obtain ⟨n2, n2Run, n2Val, n2Bound⟩ := determinant_spec ux uy qx qy qxBound qyBound
  obtain ⟨rest, restRun, restVal⟩ := grid_subtract_spec den n1
    (denBound.trans (by decide)) (n1Bound.trans (by decide))
  have restBound : |gridWideValue rest| ≤ 2 ^ 163 := by
    rw [restVal]
    exact ((abs_sub _ _).trans (add_le_add denBound n1Bound)).trans (by decide)
  obtain ⟨n0, n0Run, n0Val⟩ := grid_subtract_spec rest n2
    (restBound.trans (by decide)) (n2Bound.trans (by decide))
  refine ⟨⟨den, n0, n1, n2⟩, ?_, ?_⟩
  · unfold triangle_weights
    refine continued uxRun ?_
    refine continued uyRun ?_
    refine continued vxRun ?_
    refine continued vyRun ?_
    refine continued scaleRun ?_
    refine continuedPair qRun ?_
    refine continued vxCast ?_
    refine continued sxRun ?_
    refine continued vyCast ?_
    refine continued syRun ?_
    refine continued denRun ?_
    refine continued rxRun ?_
    refine continued ryRun ?_
    refine continued n1Run ?_
    refine continued n2Run ?_
    refine continued restRun ?_
    exact continued n0Run rfl
  · have qxVal := congrArg Prod.fst qVal
    have qyVal := congrArg Prod.snd qVal
    dsimp only at qxVal qyVal
    simp only [gridWeightsValue, n0Val, restVal, denVal, n1Val, n2Val, sxVal, syVal,
      rxVal, ryVal, uxVal, uyVal, vxVal, vyVal, scaleVal, qxVal, qyVal]
    simp only [triangle, det, delta, gridPoint, AttenuatedGridRow.residual, targetPoint]
    congr 1 <;> ring

private theorem normalize_segment (d n : I128) (hd : |d.val| ≤ 2 ^ 98) (hn : |n.val| ≤ 2 ^ 98) :
    ∃ den num, (if d < 0#i128 then do
        let den' ← -. d
        let num' ← -. n
        ok (den', num')
      else ok (d, n)) = ok (den, num) ∧
      den.val = |d.val| ∧ num.val = if d.val < 0 then -n.val else n.val := by
  by_cases neg : d.val < 0
  · have cond : d < 0#i128 := neg
    obtain ⟨den, dRun, dVal, _⟩ := neg128 d hd (by decide)
    obtain ⟨num, nRun, nVal, _⟩ := neg128 n hn (by decide)
    exact ⟨den, num, by simp [cond, dRun, nRun], by rw [dVal, abs_of_neg neg],
      by rw [nVal, if_pos neg]⟩
  · have cond : ¬ d < 0#i128 := neg
    exact ⟨d, n, by simp [cond], (abs_of_nonneg (le_of_not_gt neg)).symm, by rw [if_neg neg]⟩

private theorem normalize_segment_semantics {L k n : ℤ} (hL : 0 < L) :
    |L * k| = L * |k| ∧
      (if L * k < 0 then -n else n) = (if k < 0 then -n else n) := by
  constructor
  · rw [abs_mul, abs_of_pos hL]
  · simp [mul_neg_iff, hL, hL.not_gt]

/-- The native segment weights use the same axis and sign convention as the pure segment. -/
theorem segment_weights_spec (t : GridTarget) (a b : GridVertex) (ht : TargetFits t)
    (ha : VertexFits a) (hb : VertexFits b) (hL : 0 < targetScale t) :
    ∃ den num, segment_weights t a b = ok (den, num) ∧
      den.val = (AttenuatedGridRow.segment (targetScale t) (targetPoint t) (gridPoint a) (gridPoint b)).den ∧
      num.val = (AttenuatedGridRow.segment (targetScale t) (targetPoint t) (gridPoint a) (gridPoint b)).n1 := by
  obtain ⟨scale, scaleRun, scaleVal, scaleBound⟩ := scale_cast t ht
  obtain ⟨qx, qy, offsetRun, offsetVal, qxBound, qyBound⟩ := target_offset_spec t a ht ha
  by_cases same : a.x = b.x
  · obtain ⟨dy, dyRun, dyVal⟩ := grid_edge a.y b.y ha.2 hb.2
    obtain ⟨_, raw, dyCast, rawRun, rawVal, rawBound⟩ := scaled_coordinate scale dy scaleBound (abs64 dy)
    obtain ⟨den, num, run, denVal, numVal⟩ := normalize_segment raw qy (rawBound.trans (by decide)) qyBound
    have qyVal := congrArg Prod.snd offsetVal
    have dxZero : b.x.val - a.x.val = 0 := by rw [same, sub_self]
    rw [rawVal, scaleVal, dyVal] at denVal numVal
    have norm := normalize_segment_semantics (k := b.y.val - a.y.val) (n := qy.val) hL
    refine ⟨den, num, ?_, ?_, ?_⟩
    · simpa only [segment_weights, scaleRun, offsetRun, same, dyRun, dyCast, rawRun,
        bind_tc_ok, uncurry_apply_pair, bne_self_eq_false, Bool.false_eq_true, if_false] using run
    · simpa [AttenuatedGridRow.segment, AttenuatedGridRow.axis, delta, gridPoint, dxZero] using denVal.trans norm.1
    · rw [numVal, norm.2]
      change qy.val = _ at qyVal
      rw [qyVal]
      simp [AttenuatedGridRow.segment, AttenuatedGridRow.axis, delta, gridPoint, dxZero]
  · obtain ⟨dx, dxRun, dxVal⟩ := grid_edge a.x b.x ha.1 hb.1
    obtain ⟨_, raw, dxCast, rawRun, rawVal, rawBound⟩ := scaled_coordinate scale dx scaleBound (abs64 dx)
    obtain ⟨den, num, run, denVal, numVal⟩ := normalize_segment raw qx (rawBound.trans (by decide)) qxBound
    have qxVal := congrArg Prod.fst offsetVal
    have dxNonzero : b.x.val - a.x.val ≠ 0 := by
      intro h
      exact same (IScalar.eq_of_val_eq (sub_eq_zero.mp h).symm)
    rw [rawVal, scaleVal, dxVal] at denVal numVal
    have norm := normalize_segment_semantics (k := b.x.val - a.x.val) (n := qx.val) hL
    refine ⟨den, num, ?_, ?_, ?_⟩
    · simpa only [segment_weights, scaleRun, offsetRun, same, dxRun, dxCast, rawRun,
        bind_tc_ok, uncurry_apply_pair, bne_iff_ne, if_pos same] using run
    · simpa [AttenuatedGridRow.segment, AttenuatedGridRow.axis, delta, gridPoint, dxNonzero] using denVal.trans norm.1
    · rw [numVal, norm.2]
      change qx.val = _ at qxVal
      rw [qxVal]
      simp [AttenuatedGridRow.segment, AttenuatedGridRow.axis, delta, gridPoint, dxNonzero]

end Max.RotationPolygonCompileArithmetic

/-- info: 'Max.RotationPolygonCompileArithmetic.target_transport_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonCompileArithmetic.target_transport_spec

/-- info: 'Max.RotationPolygonCompileArithmetic.orientation_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonCompileArithmetic.orientation_spec

/-- info: 'Max.RotationPolygonCompileArithmetic.triangle_weights_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonCompileArithmetic.triangle_weights_spec

/-- info: 'Max.RotationPolygonCompileArithmetic.segment_weights_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonCompileArithmetic.segment_weights_spec
