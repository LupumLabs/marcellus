import Mhd.Generated.BatteryReplay
import Mhd.NativeCt.NativeBattery
import Mhd.Replay.NativeCtReplayRows

/-!
# Soundness of the extracted pressure battery arithmetic

Scalar executions cover all 16-bit coordinate words. Receipt assembly assumes
that Rust validates positivity and traverses the supplied arrays in x-fastest
order, pairing each site with its three forward neighbors and storing rows in
x, y, z order. The row hypotheses record the resulting extracted edge and curl
executions.
-/

namespace Mhd.BatteryReplay

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.Battery.battery.kernel (edge_quarters on_segment)
open Mhd.NativeBattery
open Mhd.HallAdjoint.Periodic (Wraps)
open Mhd.HallReplayRows (Row component)
open Mhd.NativeCtReplay (WordBound add_word sub_word mul_word decode64
  read_x read_y read_z wordRow wordRow_x wordRow_y wordRow_z wordRow_bound)

private theorem widen (x : U16) : (UScalar.hcast .I64 x).val = (x.val : ℤ) := by
  have upper : x.val < 2 ^ 16 := x.bv.isLt
  simpa only [lift, spec_ok] using UScalar.hcast_inBounds_spec .I64 x
    (by rw [IScalar.max_IScalarTy_I64_eq, I64.max_eq]; omega)

private theorem widen_bound (x : U16) : |(UScalar.hcast .I64 x).val| ≤ 2 ^ 16 := by
  have upper : x.val < 2 ^ 16 := x.bv.isLt
  rw [widen, abs_le]
  omega

private theorem difference_word (a b : U16) :
    ∃ out : I64, UScalar.hcast .I64 a - UScalar.hcast .I64 b = ok out ∧
      out.val = (a.val : ℤ) - b.val ∧ |out.val| ≤ 2 ^ 16 := by
  obtain ⟨out, run, value, _⟩ := sub_word _ _ (widen_bound a) (widen_bound b)
  rw [widen, widen] at value
  have ha : a.val < 2 ^ 16 := a.bv.isLt
  have hb : b.val < 2 ^ 16 := b.bv.isLt
  exact ⟨out, run, value, by rw [value, abs_le]; omega⟩

/-- Both terms and their sum fit in a signed 64-bit word for every input. -/
theorem edge_quarters_spec (ax as₀ bx bs : U16) :
    ∃ out, edge_quarters ax as₀ bx bs = ok out ∧
      out.val = edgeQuarters ax.val as₀.val bx.val bs.val ∧ |out.val| ≤ 7 * 2 ^ 33 := by
  have five : (5#i64 : I64).val = 5 := rfl
  have two : (2#i64 : I64).val = 2 := rfl
  have fiveBound : |(5#i64 : I64).val| ≤ 5 := by rw [five]; norm_num
  have twoBound : |(2#i64 : I64).val| ≤ 2 := by rw [two]; norm_num
  obtain ⟨sumS, sumSr, sumSv, sumSb⟩ := add_word _ _ (widen_bound as₀) (widen_bound bs)
  obtain ⟨scaledS, scaledSr, scaledSv, scaledSb⟩ := mul_word _ _ fiveBound sumSb
  obtain ⟨diffX, diffXr, diffXv, diffXb⟩ := difference_word bx ax
  obtain ⟨xTerm, xTermr, xTermv, xTermb⟩ := mul_word _ _ scaledSb diffXb
  obtain ⟨sumX, sumXr, sumXv, sumXb⟩ := add_word _ _ (widen_bound ax) (widen_bound bx)
  obtain ⟨scaledX, scaledXr, scaledXv, scaledXb⟩ := mul_word _ _ twoBound sumXb
  obtain ⟨diffS, diffSr, diffSv, diffSb⟩ := difference_word bs as₀
  obtain ⟨sTerm, sTermr, sTermv, sTermb⟩ := mul_word _ _ scaledXb diffSb
  obtain ⟨out, run, value, bound⟩ := add_word _ _ xTermb sTermb
  refine ⟨out, ?_, ?_, bound.trans (by norm_num)⟩
  · simp only [edge_quarters, lift, bind_tc_ok, sumSr, scaledSr, diffXr, xTermr,
      sumXr, scaledXr, diffSr, sTermr, run]
  · simp only [value, xTermv, sTermv, scaledSv, scaledXv, sumSv, sumXv, diffXv, diffSv,
      five, two, widen, edgeQuarters]

abbrev segmentCondition (ax as₀ mx ms bx bs : ℤ) : Prop :=
  (mx - ax) * (bs - as₀) = (ms - as₀) * (bx - ax) ∧
    (mx - ax) * (mx - bx) ≤ 0 ∧ (ms - as₀) * (ms - bs) ≤ 0

/-- The signed determinant and both range products execute exactly, including
the short-circuit branches, for every 16-bit input. -/
theorem on_segment_spec (ax as₀ mx ms bx bs : U16) :
    on_segment ax as₀ mx ms bx bs =
      ok (decide (segmentCondition ax.val as₀.val mx.val ms.val bx.val bs.val)) := by
  obtain ⟨dx, dxr, dxv, dxb⟩ := difference_word mx ax
  obtain ⟨ds, dsr, dsv, dsb⟩ := difference_word ms as₀
  obtain ⟨endS, endSr, endSv, endSb⟩ := difference_word bs as₀
  obtain ⟨left, leftr, leftv, leftb⟩ := mul_word _ _ dxb endSb
  obtain ⟨endX, endXr, endXv, endXb⟩ := difference_word bx ax
  obtain ⟨right, rightr, rightv, rightb⟩ := mul_word _ _ dsb endXb
  obtain ⟨det, detr, detv, _⟩ := sub_word _ _ leftb rightb
  obtain ⟨farX, farXr, farXv, farXb⟩ := difference_word mx bx
  obtain ⟨rangeX, rangeXr, rangeXv, _⟩ := mul_word _ _ dxb farXb
  obtain ⟨farS, farSr, farSv, farSb⟩ := difference_word ms bs
  obtain ⟨rangeS, rangeSr, rangeSv, _⟩ := mul_word _ _ dsb farSb
  have zero : (0#i64 : I64).val = 0 := rfl
  simp only [on_segment, lift, bind_tc_ok, dxr, dsr, endSr, leftr, endXr, rightr, detr,
    farXr, rangeXr, farSr, rangeSr, IScalar.eq_equiv, IScalar.le_equiv, zero, detv,
    leftv, rightv, dxv, dsv, endSv, endXv, rangeXv, rangeSv, farXv, farSv, sub_eq_zero,
    segmentCondition]
  split
  · next line =>
    split <;> simp_all
  · next offLine => simp [offLine]

structure WordState where
  x : U16
  entropy : U16

def WordState.decode (a : WordState) : State := ⟨a.x.val, a.entropy.val⟩

def edgeWord (a b : WordState) : Result I64 :=
  edge_quarters a.x a.entropy b.x b.entropy

private theorem edgeWord_value (a b : WordState) (out : I64) (run : edgeWord a b = ok out) :
    out.val = edgeQuarters a.x.val a.entropy.val b.x.val b.entropy.val ∧
      |out.val| ≤ 7 * 2 ^ 33 := by
  obtain ⟨value, returns, eq, bound⟩ := edge_quarters_spec a.x a.entropy b.x b.entropy
  have same : value = out := Result.ok.inj (returns.symm.trans run)
  exact same ▸ ⟨eq, bound⟩

/-- Decode the signed numerator in quarters of the two common coordinate units. -/
theorem edgeWord_units (a b : WordState) (out : I64) (run : edgeWord a b = ok out)
    (xUnit sUnit : ℚ) :
    (out.val : ℚ) * (xUnit * sUnit / 4) =
      edge ⟨xUnit * a.decode.x, sUnit * a.decode.s⟩ ⟨xUnit * b.decode.x, sUnit * b.decode.s⟩ := by
  have value := (edgeWord_value a b out run).1
  have quarters : (out.val : ℚ) = 4 * edge a.decode b.decode := by
    rw [value, edgeQuarters_value]
    simp [WordState.decode]
  rw [quarters, edge_scale]
  ring

/-- A successful membership check supplies an exact parameter on the closed
segment in the decoded thermodynamic coordinates. -/
theorem accepted_segment (a m b : WordState)
    (run : on_segment a.x a.entropy m.x m.entropy b.x b.entropy = ok true) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ m.decode = along a.decode b.decode t := by
  rw [on_segment_spec, Result.ok.injEq, decide_eq_true_eq] at run
  obtain ⟨det, rangeX, rangeS⟩ := run
  apply exists_segment_parameter
  · simp only [WordState.decode]
    have equality :
        ((m.x.val : ℚ) - a.x.val) * ((b.entropy.val : ℚ) - a.entropy.val) =
        ((m.entropy.val : ℚ) - a.entropy.val) * ((b.x.val : ℚ) - a.x.val) := by exact_mod_cast det
    simpa only [mul_comm ((m.entropy.val : ℚ) - a.entropy.val)] using equality
  · simpa only [WordState.decode] using
      (show ((m.x.val : ℚ) - a.x.val) * ((m.x.val : ℚ) - b.x.val) ≤ 0 by exact_mod_cast rangeX)
  · simpa only [WordState.decode] using
      (show ((m.entropy.val : ℚ) - a.entropy.val) * ((m.entropy.val : ℚ) - b.entropy.val) ≤ 0 by
        exact_mod_cast rangeS)

/-- The signed values returned for the two admitted legs add to the exact
signed value returned for the original chord. -/
theorem accepted_subdivision (a m b : WordState) (first second whole : I64)
    (onSegment : on_segment a.x a.entropy m.x m.entropy b.x b.entropy = ok true)
    (am : edgeWord a m = ok first) (mb : edgeWord m b = ok second) (ab : edgeWord a b = ok whole) :
    first.val + second.val = whole.val := by
  obtain ⟨t, _, _, point⟩ := accepted_segment a m b onSegment
  have split : edge a.decode m.decode + edge m.decode b.decode = edge a.decode b.decode := by
    rw [point]
    exact straight_subdivision a.decode b.decode t
  have h₁ := edgeWord_units a m first am 1 1
  have h₂ := edgeWord_units m b second mb 1 1
  have h₃ := edgeWord_units a b whole ab 1 1
  simp only [one_mul] at h₁ h₂ h₃
  have sum : (first.val : ℚ) + second.val = whole.val := by linarith only [h₁, h₂, h₃, split]
  exact_mod_cast sum

open Mhd.Generated.NativeCt.native_ct_replay.kernel in
private theorem curl_row_spec {Site : Type*} (w : Wraps Site) (rows : Site → Row I64) (v : Site)
    (bounded : ∀ u, WordBound (7 * 2 ^ 33) (rows u)) :
    ∃ out, curl (rows v) (rows (w.x v)) (rows (w.y v)) (rows (w.z v)) = ok out ∧
      decode64 out = NativeCt.curl w (fun u ↦ decode64 (rows u)) v ∧
      WordBound (28 * 2 ^ 33) out := by
  have h := HallReplayArithmetic.curl_component_spec (bound := 7 * 2 ^ 33) (h := by norm_num)
  obtain ⟨ox, xr, xv, xb⟩ := h _ _ _ _ (bounded (w.y v) 2) (bounded v 2) (bounded (w.z v) 1) (bounded v 1)
  obtain ⟨oy, yr, yv, yb⟩ := h _ _ _ _ (bounded (w.z v) 0) (bounded v 0) (bounded (w.x v) 2) (bounded v 2)
  obtain ⟨oz, zr, zv, zb⟩ := h _ _ _ _ (bounded (w.x v) 1) (bounded v 1) (bounded (w.y v) 0) (bounded v 0)
  change curl_component _ _ _ _ = ok ox at xr
  change curl_component _ _ _ _ = ok oy at yr
  change curl_component _ _ _ _ = ok oz at zr
  refine ⟨wordRow ox oy oz, ?_, ?_, wordRow_bound xb yb zb⟩
  · simp only [curl, read_x, read_y, read_z, bind_tc_ok, xr, yr, zr, wordRow]
  · simp only [decode64, wordRow_x, wordRow_y, wordRow_z, xv, yv, zv, NativeCt.curl,
      NativeCt.Field.ofComponents, NativeCt.Field.z, NativeCt.Field.y, NativeCt.Field.x,
      NativeCt.d, Pi.sub_apply]

variable {Site : Type*}

/-- The complete evidence from the positive state inputs and oriented row
comparisons at the Rust verifier's array traversal boundary. -/
structure ReceiptChecks (w : Wraps Site) (states : Site → WordState)
    (edges faces : Site → Row I64) : Prop where
  positive : ∀ v, 0 < (states v).x.val ∧ 0 < (states v).entropy.val
  edge_runs : ∀ v, edgeWord (states v) (states (w.x v)) = ok (component (edges v) 0) ∧
    edgeWord (states v) (states (w.y v)) = ok (component (edges v) 1) ∧
    edgeWord (states v) (states (w.z v)) = ok (component (edges v) 2)
  curl_runs : ∀ v, Mhd.Generated.NativeCt.native_ct_replay.kernel.curl
    (edges v) (edges (w.x v)) (edges (w.y v)) (edges (w.z v)) = ok (faces v)

theorem ReceiptChecks.edge_field {w : Wraps Site} {states : Site → WordState}
    {edges faces : Site → Row I64} (checks : ReceiptChecks w states edges faces) :
    (fun v ↦ decode64 (edges v)) =
      edgeField w (fun v ↦ (states v).x.val) (fun v ↦ (states v).entropy.val) := by
  funext v
  obtain ⟨x, y, z⟩ := checks.edge_runs v
  dsimp only [decode64, edgeField, NativeCt.Field.ofComponents]
  rw [(edgeWord_value _ _ _ x).1, (edgeWord_value _ _ _ y).1, (edgeWord_value _ _ _ z).1]

theorem ReceiptChecks.face_field {w : Wraps Site} {states : Site → WordState}
    {edges faces : Site → Row I64} (checks : ReceiptChecks w states edges faces) :
    (fun v ↦ decode64 (faces v)) =
      NativeCt.curl w (edgeField w (fun v ↦ (states v).x.val) (fun v ↦ (states v).entropy.val)) := by
  rw [← checks.edge_field]
  have bounded (v : Site) : WordBound (7 * 2 ^ 33) (edges v) := by
    obtain ⟨x, y, z⟩ := checks.edge_runs v
    intro d
    fin_cases d
    · exact (edgeWord_value _ _ _ x).2
    · exact (edgeWord_value _ _ _ y).2
    · exact (edgeWord_value _ _ _ z).2
  funext v
  obtain ⟨out, returns, value, _⟩ := curl_row_spec w edges v bounded
  have same : out = faces v := Result.ok.inj (returns.symm.trans (checks.curl_runs v))
  exact same ▸ value

theorem ReceiptChecks.solenoidal {w : Wraps Site} {states : Site → WordState}
    {edges faces : Site → Row I64} (checks : ReceiptChecks w states edges faces) :
    NativeCt.div w (fun v ↦ decode64 (faces v)) = 0 := by
  rw [checks.face_field, source_divergence_zero]

theorem ReceiptChecks.constant_entropy_zero {w : Wraps Site} {states : Site → WordState}
    {edges faces : Site → Row I64} (checks : ReceiptChecks w states edges faces) (s : ℤ)
    (entropy : ∀ v, ((states v).entropy.val : ℤ) = s) :
    (fun v ↦ decode64 (faces v)) = 0 := by
  have same : (fun v ↦ ((states v).entropy.val : ℤ)) = fun _ ↦ s := funext entropy
  rw [checks.face_field, same, Mhd.NativeBattery.constant_entropy_zero]

/-- The signed rectangle test uses the lower face anchor and the native
positive z orientation. -/
theorem accepted_rectangle {states : Cube → WordState} {edges faces : Cube → Row I64}
    (checks : ReceiptChecks cube states edges faces)
    (xValues : ∀ v, ((states v).x.val : ℤ) = rectangleX v)
    (sValues : ∀ v, ((states v).entropy.val : ℤ) = rectangleS v) :
    NativeCt.Field.z (fun v ↦ decode64 (faces v)) (0, 0, 0) = -18 := by
  rw [checks.face_field, funext xValues, funext sValues]
  exact native_rectangle

/-- info: 'Mhd.BatteryReplay.edge_quarters_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edge_quarters_spec

/-- info: 'Mhd.BatteryReplay.on_segment_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms on_segment_spec

/-- info: 'Mhd.BatteryReplay.edgeWord_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edgeWord_units

/-- info: 'Mhd.BatteryReplay.accepted_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_segment

/-- info: 'Mhd.BatteryReplay.accepted_subdivision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_subdivision

/-- info: 'Mhd.BatteryReplay.ReceiptChecks.edge_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReceiptChecks.edge_field

/-- info: 'Mhd.BatteryReplay.ReceiptChecks.face_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReceiptChecks.face_field

/-- info: 'Mhd.BatteryReplay.ReceiptChecks.solenoidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReceiptChecks.solenoidal

/-- info: 'Mhd.BatteryReplay.ReceiptChecks.constant_entropy_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReceiptChecks.constant_entropy_zero

/-- info: 'Mhd.BatteryReplay.accepted_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_rectangle

end Mhd.BatteryReplay
