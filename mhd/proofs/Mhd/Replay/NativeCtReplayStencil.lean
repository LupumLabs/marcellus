import Mhd.Replay.NativeCtReplayRows

/-! The extracted CT stencil realizes the oriented native operators. -/

namespace Mhd.NativeCtReplay

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.NativeCt.native_ct_replay.kernel
open Mhd.HallReplayRows (Row component)
open Mhd.NativeCt (Triple)
open scoped BigOperators

def squared (a : Triple) : Triple := (a.1 ^ 2, a.2.1 ^ 2, a.2.2 ^ 2)
def motionLeft (h g : Triple) : Triple := (h.1 * g.2.2, h.2.1 * g.1, h.2.2 * g.2.1)
def motionRight (h g : Triple) : Triple := (h.1 * g.2.1, h.2.1 * g.2.2, h.2.2 * g.1)

structure EncodedWeights (w : Weights) (h g : Triple) : Prop where
  hodgeVal : decode64 w.hodge = squared h
  areaVal : decode64 w.area = NativeCt.faceArea h
  viscousVal : decode64 w.viscous = squared (NativeCt.faceArea h)
  leftVal : decode64 w.motion_left = motionLeft h g
  rightVal : decode64 w.motion_right = motionRight h g
  hodgeBound : WordBound (2 ^ 16) w.hodge
  areaBound : WordBound (2 ^ 16) w.area
  viscousBound : WordBound (2 ^ 32) w.viscous
  leftBound : WordBound (2 ^ 23) w.motion_left
  rightBound : WordBound (2 ^ 23) w.motion_right

private theorem height_value (x : U8) : (UScalar.hcast .I64 x).val = (x.val : ℤ) := by
  have hx : x.val ≤ 255 := by scalar_tac
  simpa only [lift, spec_ok] using UScalar.hcast_inBounds_spec .I64 x
    (by rw [IScalar.max_IScalarTy_I64_eq, I64.max_eq]; omega)

private theorem height_bound (x : U8) : |(UScalar.hcast .I64 x).val| ≤ 2 ^ 8 := by
  have hx : x.val ≤ 255 := by scalar_tac
  rw [height_value, abs_le]
  omega

private theorem make_wordRow {α : Type} (x y z : α) :
    Array.make 3#usize [x, y, z] (by rfl) = wordRow x y z := rfl

theorem weights_spec (heights : Row U8) (guide : Row I16) :
    ∃ w, weights heights guide = ok w ∧ EncodedWeights w (decode8 heights) (decode16 guide) := by
  let x := UScalar.hcast .I64 (component heights 0)
  let y := UScalar.hcast .I64 (component heights 1)
  let z := UScalar.hcast .I64 (component heights 2)
  let nw := widenRow guide
  have hx : |x.val| ≤ 2 ^ 8 := height_bound _
  have hy : |y.val| ≤ 2 ^ 8 := height_bound _
  have hz : |z.val| ≤ 2 ^ 8 := height_bound _
  have gn := widen_bound guide
  obtain ⟨ax, axr, axv, axb⟩ := mul_word y z hy hz
  obtain ⟨ay, ayr, ayv, ayb⟩ := mul_word z x hz hx
  obtain ⟨az, azr, azv, azb⟩ := mul_word x y hx hy
  obtain ⟨xx, xxr, xxv, xxb⟩ := mul_word x x hx hx
  obtain ⟨yy, yyr, yyv, yyb⟩ := mul_word y y hy hy
  obtain ⟨zz, zzr, zzv, zzb⟩ := mul_word z z hz hz
  obtain ⟨vx, vxr, vxv, vxb⟩ := mul_word ax ax axb axb
  obtain ⟨vy, vyr, vyv, vyb⟩ := mul_word ay ay ayb ayb
  obtain ⟨vz, vzr, vzv, vzb⟩ := mul_word az az azb azb
  obtain ⟨lx, lxr, lxv, lxb⟩ := mul_word x (component nw 2) hx (gn 2)
  obtain ⟨ly, lyr, lyv, lyb⟩ := mul_word y (component nw 0) hy (gn 0)
  obtain ⟨lz, lzr, lzv, lzb⟩ := mul_word z (component nw 1) hz (gn 1)
  obtain ⟨rx, rxr, rxv, rxb⟩ := mul_word x (component nw 1) hx (gn 1)
  obtain ⟨ry, ryr, ryv, ryb⟩ := mul_word y (component nw 2) hy (gn 2)
  obtain ⟨rz, rzr, rzv, rzb⟩ := mul_word z (component nw 0) hz (gn 0)
  refine ⟨⟨wordRow xx yy zz, wordRow ax ay az, wordRow vx vy vz, wordRow lx ly lz,
    wordRow rx ry rz⟩, ?_, ?_⟩
  · simp only [x, y, z, nw] at axr ayr azr xxr yyr zzr lxr lyr lzr rxr ryr rzr
    simp only [weights, make_wordRow, read_x, read_y, read_z, wordRow_x, wordRow_y, wordRow_z,
      lift, bind_tc_ok, widen_run, axr, ayr, azr, xxr, yyr, zzr,
      vxr, vyr, vzr, lxr, lyr, lzr, rxr, ryr, rzr]
  · refine ⟨?_, ?_, ?_, ?_, ?_, wordRow_bound xxb yyb zzb, wordRow_bound axb ayb azb,
      wordRow_bound vxb vyb vzb, wordRow_bound lxb lyb lzb, wordRow_bound rxb ryb rzb⟩
    all_goals
      simp only [decode8, decode64, decode16, squared, NativeCt.faceArea, motionLeft, motionRight,
        wordRow_x, wordRow_y, wordRow_z, xxv, yyv, zzv, vxv, vyv, vzv, axv, ayv, azv,
        lxv, lyv, lzv, rxv, ryv, rzv, x, y, z, nw, height_value, widenRow, widen16, pow_two]

private def curlTriple (c x y z : Triple) : Triple :=
  ((y.2.2 - c.2.2) - (z.2.1 - c.2.1),
   (z.1 - c.1) - (x.2.2 - c.2.2),
   (x.2.1 - c.2.1) - (y.1 - c.1))

private theorem curl_spec (c x y z : Row I64) {a : ℤ}
    (hc : WordBound a c) (hx : WordBound a x) (hy : WordBound a y) (hz : WordBound a z)
    (fit : a ≤ 2 ^ 60 := by norm_num) :
    ∃ out, curl c x y z = ok out ∧
      decode64 out = curlTriple (decode64 c) (decode64 x) (decode64 y) (decode64 z) ∧
      WordBound (4 * a) out := by
  have K := HallReplayArithmetic.curl_component_spec
  obtain ⟨ox, xr, xv, xb⟩ := K _ _ _ _ fit (hy 2) (hc 2) (hz 1) (hc 1)
  obtain ⟨oy, yr, yv, yb⟩ := K _ _ _ _ fit (hz 0) (hc 0) (hx 2) (hc 2)
  obtain ⟨oz, zr, zv, zb⟩ := K _ _ _ _ fit (hx 1) (hc 1) (hy 0) (hc 0)
  change curl_component _ _ _ _ = ok ox at xr
  change curl_component _ _ _ _ = ok oy at yr
  change curl_component _ _ _ _ = ok oz at zr
  exact ⟨wordRow ox oy oz, by simp only [curl, read_x, read_y, read_z, xr, yr, zr, bind_tc_ok, wordRow],
    by simp only [decode64, wordRow_x, wordRow_y, wordRow_z, curlTriple, xv, yv, zv],
    wordRow_bound xb yb zb⟩

private theorem motion_component_spec (wl cL nL wr cR nR : I64) {weight value : ℤ}
    (wlB : |wl.val| ≤ weight) (wrB : |wr.val| ≤ weight)
    (clB : |cL.val| ≤ value) (nlB : |nL.val| ≤ value)
    (crB : |cR.val| ≤ value) (nrB : |nR.val| ≤ value)
    (valueFits : value + value ≤ 2 ^ 62 := by norm_num)
    (fits : weight * (value + value) + weight * (value + value) ≤ 2 ^ 62 := by norm_num) :
    ∃ out, motion_component wl cL nL wr cR nR = ok out ∧
      out.val = wl.val * (cL.val + nL.val) - wr.val * (cR.val + nR.val) ∧
      |out.val| ≤ 4 * (weight * value) := by
  have nonneg : 0 ≤ weight * (value + value) :=
    mul_nonneg ((abs_nonneg _).trans wlB)
      (add_nonneg ((abs_nonneg _).trans clB) ((abs_nonneg _).trans nlB))
  obtain ⟨sl, slr, slv, slb⟩ := add_word _ _ clB nlB valueFits
  obtain ⟨sr, srr, srv, srb⟩ := add_word _ _ crB nrB valueFits
  obtain ⟨l, lr, lv, lb⟩ := mul_word _ _ wlB slb (by omega)
  obtain ⟨r, rr, rv, rb⟩ := mul_word _ _ wrB srb (by omega)
  obtain ⟨out, run, result, bound⟩ := sub_word _ _ lb rb fits
  refine ⟨out, by simp only [motion_component, slr, srr, lr, rr, run, bind_tc_ok],
    by simp only [result, lv, rv, slv, srv], bound.trans ?_⟩
  ring_nf
  exact le_rfl

private theorem hodge_word {S : Type*} (f : NativeCt.Field S) (s : S)
    (w : Weights) {h g : Triple} (ws : EncodedWeights w h g) (r : Row I64) {a : ℤ}
    (rb : WordBound a r) (value : decode64 r = f s)
    (fits : 2 ^ 16 * a ≤ 2 ^ 62 := by norm_num) :
    ∃ out, scale r w.hodge = ok out ∧ decode64 out = NativeCt.hodge h f s ∧
      WordBound (2 ^ 16 * a) out := by
  obtain ⟨out, run, scaled, bound⟩ := scale_spec r w.hodge rb ws.hodgeBound fits
  refine ⟨out, run, ?_, bound⟩
  rw [scaled, ws.hodgeVal, value]
  rfl

private theorem forward_curl {layout : Layout} (q : Site layout) (e : NativeCt.Field (Site layout)) :
    curlTriple (e q) (e (forward q 0)) (e (forward q 1)) (e (forward q 2)) =
      NativeCt.curl (wraps layout) e q := rfl

private theorem backward_curl {layout : Layout} (q : Site layout) (b : NativeCt.Field (Site layout)) :
    -curlTriple (b q) (b (backward q 0)) (b (backward q 1)) (b (backward q 2)) =
      NativeCt.curlT (wraps layout) b q := by
  simp only [curlTriple, Prod.neg_mk, neg_sub, NativeCt.curlT, NativeCt.dT, NativeCt.d,
    NativeCt.Field.ofComponents, NativeCt.Field.x, NativeCt.Field.y, NativeCt.Field.z, Pi.sub_apply]
  rfl

/-- The weighted backward stencil evaluates the transpose of face curl. -/
theorem current_row_spec {layout : Layout} {flux : Slice (Row I16)}
    {b : NativeCt.Field (Site layout)}
    (rows : RowsAt flux decode16 (fun _ => True) b)
    (w : Weights) {h g : Triple} (ws : EncodedWeights w h g)
    {q : Site layout} {i : Usize} (hi : i.val = (index layout q).val)
    (minus : Row Usize) (ids : ∀ j, (component minus j).val = (index layout (backward q j)).val) :
    ∃ out, current_row flux w.hodge i minus = ok out ∧
      decode64 out = NativeCt.current (wraps layout) h b q ∧ WordBound (2 ^ 33) out := by
  obtain ⟨c, n, cr, nr, cv, nv, _, _⟩ := rows.neighborhood hi (backward q) minus ids
  have encode (r : Row I16) (s : Site layout) (value : decode16 r = b s) :=
    hodge_word b s w ws (widenRow r) (widen_bound r) ((widen_decode r).trans value)
  obtain ⟨hc, hcr, hcv, hcb⟩ := encode c q cv
  obtain ⟨hx, hxr, hxv, hxb⟩ := encode (n 0) (backward q 0) (nv 0)
  obtain ⟨hy, hyr, hyv, hyb⟩ := encode (n 1) (backward q 1) (nv 1)
  obtain ⟨hz, hzr, hzv, hzb⟩ := encode (n 2) (backward q 2) (nv 2)
  obtain ⟨v, vr, vv, vb⟩ := curl_spec hc hx hy hz hcb hxb hyb hzb
  obtain ⟨out, run, value, bound⟩ := negate_spec v vb
  refine ⟨out, ?_, ?_, bound⟩
  · simp only [current_row, read_x, read_y, read_z, cr, nr 0, nr 1, nr 2, widen_run,
      hcr, hxr, hyr, hzr, vr, run, bind_tc_ok]
  · rw [value, vv, hcv, hxv, hyv, hzv]
    exact backward_curl q (NativeCt.hodge h b)

/-- The forward edge curl gives the ideal face-flux rate. -/
theorem ideal_row_spec {layout : Layout} {voltage : Slice (Row I64)}
    {m : NativeCt.Field (Site layout)}
    (rows : RowsAt voltage decode64 (WordBound (2 ^ 40)) m)
    {q : Site layout} {i : Usize} (hi : i.val = (index layout q).val)
    (plus : Row Usize) (ids : ∀ j, (component plus j).val = (index layout (forward q j)).val) :
    ∃ out, ideal_rate_row voltage i plus = ok out ∧
      decode64 out = NativeCt.curl (wraps layout) m q ∧ WordBound (2 ^ 42) out := by
  obtain ⟨c, n, cr, nr, cv, nv, cb, nb⟩ := rows.neighborhood hi (forward q) plus ids
  obtain ⟨out, run, value, bound⟩ := curl_spec c (n 0) (n 1) (n 2) cb (nb 0) (nb 1) (nb 2)
  refine ⟨out, ?_, ?_, bound⟩
  · simp only [ideal_rate_row, read_x, read_y, read_z, cr, nr 0, nr 1, nr 2, run, bind_tc_ok]
  · rw [value, cv, nv 0, nv 1, nv 2]
    exact forward_curl q m

/-- The resistive contribution is the negative curl of the weighted edge current. -/
theorem resistive_row_spec {layout : Layout} {current : Slice (Row I64)}
    {j : NativeCt.Field (Site layout)}
    (rows : RowsAt current decode64 (WordBound (2 ^ 33)) j)
    (w : Weights) {h g : Triple} (ws : EncodedWeights w h g)
    {q : Site layout} {i : Usize} (hi : i.val = (index layout q).val)
    (plus : Row Usize) (ids : ∀ k, (component plus k).val = (index layout (forward q k)).val) :
    ∃ out, resistive_rate_row current w.hodge i plus = ok out ∧
      decode64 out = NativeCt.resistiveRate (wraps layout) h j q ∧ WordBound (2 ^ 51) out := by
  obtain ⟨c, n, cr, nr, cv, nv, cb, nb⟩ := rows.neighborhood hi (forward q) plus ids
  obtain ⟨hc, hcr, hcv, hcb⟩ := hodge_word j q w ws c cb cv
  obtain ⟨hx, hxr, hxv, hxb⟩ := hodge_word j (forward q 0) w ws (n 0) (nb 0) (nv 0)
  obtain ⟨hy, hyr, hyv, hyb⟩ := hodge_word j (forward q 1) w ws (n 1) (nb 1) (nv 1)
  obtain ⟨hz, hzr, hzv, hzb⟩ := hodge_word j (forward q 2) w ws (n 2) (nb 2) (nv 2)
  obtain ⟨v, vr, vv, vb⟩ := curl_spec hc hx hy hz hcb hxb hyb hzb
  obtain ⟨out, run, value, bound⟩ := negate_spec v vb
  refine ⟨out, ?_, ?_, bound⟩
  · simp only [resistive_rate_row, read_x, read_y, read_z, cr, nr 0, nr 1, nr 2,
      hcr, hxr, hyr, hzr, vr, run, bind_tc_ok]
  · rw [value, vv, hcv, hxv, hyv, hzv, forward_curl]
    rfl

private theorem decode_wordRow (a b c : I64) : decode64 (wordRow a b c) = (a.val, b.val, c.val) := rfl
private theorem decode_x (r : Row I64) : (component r 0).val = (decode64 r).1 := rfl
private theorem decode_y (r : Row I64) : (component r 1).val = (decode64 r).2.1 := rfl
private theorem decode_z (r : Row I64) : (component r 2).val = (decode64 r).2.2 := rfl

/-- Backward velocity pairs at edges realize twice the motional voltage. -/
theorem motion_row_spec {layout : Layout} {velocity : Slice (Row I16)}
    {u : NativeCt.Field (Site layout)}
    (rows : RowsAt velocity decode16 (fun _ => True) u)
    (w : Weights) {h g : Triple} (ws : EncodedWeights w h g)
    {q : Site layout} {i : Usize} (hi : i.val = (index layout q).val)
    (minus : Row Usize) (ids : ∀ j, (component minus j).val = (index layout (backward q j)).val) :
    ∃ out, motional_voltage_row velocity w i minus = ok out ∧
      decode64 out = NativeCt.motion (wraps layout) h g u q ∧ WordBound (2 ^ 40) out := by
  obtain ⟨c, n, cr, nr, cv, nv, _, _⟩ := rows.neighborhood hi (backward q) minus ids
  have cb := widen_bound c
  have nb (k : Fin 3) := widen_bound (n k)
  obtain ⟨ox, xr, xv, xb⟩ := motion_component_spec _ _ _ _ _ _
    (ws.leftBound 0) (ws.rightBound 0) (cb 1) (nb 2 1) (cb 2) (nb 1 2)
  obtain ⟨oy, yr, yv, yb⟩ := motion_component_spec _ _ _ _ _ _
    (ws.leftBound 1) (ws.rightBound 1) (cb 2) (nb 0 2) (cb 0) (nb 2 0)
  obtain ⟨oz, zr, zv, zb⟩ := motion_component_spec _ _ _ _ _ _
    (ws.leftBound 2) (ws.rightBound 2) (cb 0) (nb 1 0) (cb 1) (nb 0 1)
  refine ⟨wordRow ox oy oz, ?_, ?_, wordRow_bound xb yb zb⟩
  · simp only [motional_voltage_row, read_x, read_y, read_z, cr, nr 0, nr 1, nr 2,
      widen_run, xr, yr, zr, bind_tc_ok, wordRow]
  · simp only [decode_wordRow, xv, yv, zv, decode_x, decode_y, decode_z, widen_decode, cv,
      nv 0, nv 1, nv 2, ws.leftVal, ws.rightVal, motionLeft, motionRight,
      NativeCt.motion, NativeCt.motionComponent, NativeCt.scale, NativeCt.sumBackward,
      NativeCt.Field.ofComponents, NativeCt.Field.x, NativeCt.Field.y, NativeCt.Field.z,
      Pi.sub_apply, mul_sub, mul_assoc]
    rfl

/-- Forward current pairs return the negative transpose on native velocity faces. -/
theorem lorentz_row_spec {layout : Layout} {current : Slice (Row I64)}
    {j : NativeCt.Field (Site layout)}
    (rows : RowsAt current decode64 (WordBound (2 ^ 33)) j)
    (w : Weights) {h g : Triple} (ws : EncodedWeights w h g)
    {q : Site layout} {i : Usize} (hi : i.val = (index layout q).val)
    (plus : Row Usize) (ids : ∀ k, (component plus k).val = (index layout (forward q k)).val) :
    ∃ out, lorentz_row current w i plus = ok out ∧
      decode64 out = NativeCt.lorentz (wraps layout) h g j q ∧ WordBound (2 ^ 58) out := by
  obtain ⟨c, n, cr, nr, cv, nv, cb, nb⟩ := rows.neighborhood hi (forward q) plus ids
  obtain ⟨ox, xr, xv, xb⟩ := motion_component_spec _ _ _ _ _ _
    (ws.rightBound 1) (ws.leftBound 2) (cb 1) (nb 2 1) (cb 2) (nb 1 2)
  obtain ⟨oy, yr, yv, yb⟩ := motion_component_spec _ _ _ _ _ _
    (ws.rightBound 2) (ws.leftBound 0) (cb 2) (nb 0 2) (cb 0) (nb 2 0)
  obtain ⟨oz, zr, zv, zb⟩ := motion_component_spec _ _ _ _ _ _
    (ws.rightBound 0) (ws.leftBound 1) (cb 0) (nb 1 0) (cb 1) (nb 0 1)
  refine ⟨wordRow ox oy oz, ?_, ?_, wordRow_bound xb yb zb⟩
  · simp only [lorentz_row, read_x, read_y, read_z, cr, nr 0, nr 1, nr 2,
      xr, yr, zr, bind_tc_ok, wordRow]
  · simp only [decode_wordRow, xv, yv, zv, decode_x, decode_y, decode_z, cv,
      nv 0, nv 1, nv 2, ws.leftVal, ws.rightVal, motionLeft, motionRight, NativeCt.lorentz,
      NativeCt.lorentzComponent, NativeCt.scale, NativeCt.sumForward, NativeCt.Field.ofComponents,
      NativeCt.Field.x, NativeCt.Field.y, NativeCt.Field.z, Pi.sub_apply]
    rfl

end Mhd.NativeCtReplay
