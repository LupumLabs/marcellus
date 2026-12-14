import Mhd.Replay.NativeCtReplayRows

/-!
# Exact replay of the pressure and viscous stencils

The generated kernel samples the neighboring velocity and pressure at their native
anchors. The scalar and vector results below include the bounds on each returned word.
-/

namespace Mhd.NativeCtReplay

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.NativeCt.native_ct_replay.kernel
open Mhd.HallReplayRows (Row component)
open Mhd.NativeCt (Triple)

private theorem decode_mk (a b c : I64) : decode64 (wordRow a b c) = (a.val, b.val, c.val) := rfl

private theorem x16 (r : Row I16) : (component r 0).val = (decode16 r).1 := rfl
private theorem y16 (r : Row I16) : (component r 1).val = (decode16 r).2.1 := rfl
private theorem z16 (r : Row I16) : (component r 2).val = (decode16 r).2.2 := rfl
private theorem x64 (r : Row I64) : (component r 0).val = (decode64 r).1 := rfl
private theorem y64 (r : Row I64) : (component r 1).val = (decode64 r).2.1 := rfl
private theorem z64 (r : Row I64) : (component r 2).val = (decode64 r).2.2 := rfl

private theorem input_difference (left right : I16) :
    ∃ a : I64, IScalar.cast .I64 left - IScalar.cast .I64 right = ok a ∧
      a.val = left.val - right.val ∧ |a.val| ≤ 2 ^ 16 := by
  have bound (i : I16) : |(IScalar.cast .I64 i).val| ≤ 2 ^ 15 := by
    rw [widen16]
    exact HallReplayArithmetic.input_bound i
  obtain ⟨a, run, val, size⟩ := sub_word _ _ (bound left) (bound right)
  exact ⟨a, run, by rwa [widen16, widen16] at val, size⟩

/-- The three signed products in the kernel's scalar pressure and viscosity rows. -/
private def weightedSum (w : Row I64) (x y z : I64) : Result I64 := do
  let u ← component w 0 * x
  let v ← component w 1 * y
  let uv ← u + v
  let t ← component w 2 * z
  uv + t

private theorem weightedSum_spec (w : Row I64) (x y z : I64) {a b : ℤ} (hw : WordBound a w)
    (hx : |x.val| ≤ b) (hy : |y.val| ≤ b) (hz : |z.val| ≤ b)
    (fits : 3 * (a * b) ≤ 2 ^ 62 := by norm_num) :
    ∃ out, weightedSum w x y z = ok out ∧
      out.val = (decode64 w).1 * x.val + (decode64 w).2.1 * y.val + (decode64 w).2.2 * z.val ∧
      |out.val| ≤ 3 * (a * b) := by
  have nonneg : 0 ≤ a * b := mul_nonneg ((abs_nonneg _).trans (hw 0)) ((abs_nonneg _).trans hx)
  obtain ⟨u, ur, uv, ub⟩ := mul_word _ _ (hw 0) hx (by omega)
  obtain ⟨v, vr, vv, vb⟩ := mul_word _ _ (hw 1) hy (by omega)
  obtain ⟨uv', uvr, uvv, uvb⟩ := add_word _ _ ub vb (by omega)
  obtain ⟨t, tr, tv, tb⟩ := mul_word _ _ (hw 2) hz (by omega)
  obtain ⟨out, run, value, bound⟩ := add_word _ _ uvb tb (by omega)
  exact ⟨out, by simp only [weightedSum, ur, vr, uvr, tr, run, bind_tc_ok],
    by rw [value, uvv, uv, vv, tv]; rfl, bound.trans (by omega)⟩

section Rows

variable {layout : Layout} {q : Site layout} {site : Usize} {h : Triple}
  {plus minus : Row Usize} {area viscous : Row I64}
  {velocity : Slice (Row I16)} {ub : Row I16 → Prop} {u : NativeCt.Field (Site layout)}
  {pressure : Slice I16} {pb : I16 → Prop} {p : Site layout → ℤ}

/-- The positive area divergence uses the forward neighbor of each normal component. -/
theorem pressure_divergence_spec (hu : RowsAt velocity decode16 ub u)
    (ha : decode64 area = NativeCt.faceArea h) (hb : WordBound (2 ^ 16) area)
    (hi : site.val = (index layout q).val)
    (hp : ∀ j, (component plus j).val = (index layout (forward q j)).val) :
    ∃ out, pressure_divergence velocity area site plus = ok out ∧
      out.val = NativeCt.velocityDivergence (wraps layout) h u q ∧ |out.val| ≤ 2 ^ 34 := by
  obtain ⟨c, n, cr, nr, cv, nv, _, _⟩ := hu.neighborhood hi (forward q) plus hp
  obtain ⟨x, xr, xv, xb⟩ := input_difference (component (n 0) 0) (component c 0)
  obtain ⟨y, yr, yv, yb⟩ := input_difference (component (n 1) 1) (component c 1)
  obtain ⟨z, zr, zv, zb⟩ := input_difference (component (n 2) 2) (component c 2)
  obtain ⟨out, run, value, bound⟩ := weightedSum_spec area x y z hb xb yb zb
  refine ⟨out, ?_, ?_, bound.trans (by norm_num)⟩
  · simp only [pressure_divergence, read_x, read_y, read_z, cr, nr, widen_run, widenRow,
      wordRow_x, wordRow_y, wordRow_z, lift, bind_tc_ok, xr, yr, zr]
    exact run
  · rw [value, xv, yv, zv, x16, x16, y16, y16, z16, z16, ha, cv, nv, nv, nv]
    change _ = (NativeCt.faceArea h).1 * (u (forward q 0)).1 - (NativeCt.faceArea h).1 * (u q).1 +
      ((NativeCt.faceArea h).2.1 * (u (forward q 1)).2.1 - (NativeCt.faceArea h).2.1 * (u q).2.1) +
      ((NativeCt.faceArea h).2.2 * (u (forward q 2)).2.2 - (NativeCt.faceArea h).2.2 * (u q).2.2)
    ring

/-- The pressure load uses the same face areas and the backward pressure difference. -/
theorem pressure_force_spec (hp : RowsAt pressure (fun i : I16 ↦ i.val) pb p)
    (ha : decode64 area = NativeCt.faceArea h) (hb : WordBound (2 ^ 16) area)
    (hi : site.val = (index layout q).val)
    (hm : ∀ j, (component minus j).val = (index layout (backward q j)).val) :
    ∃ out, pressure_force pressure area site minus = ok out ∧
      decode64 out = NativeCt.pressureForce (wraps layout) h p q ∧ WordBound (2 ^ 32) out := by
  obtain ⟨c, n, cr, nr, cv, nv, _, _⟩ := hp.neighborhood hi (backward q) minus hm
  obtain ⟨x, xr, xv, xb⟩ := input_difference (n 0) c
  obtain ⟨y, yr, yv, yb⟩ := input_difference (n 1) c
  obtain ⟨z, zr, zv, zb⟩ := input_difference (n 2) c
  obtain ⟨out, run, value, bound⟩ := scale_spec (wordRow x y z) area (wordRow_bound xb yb zb) hb
  refine ⟨out, ?_, ?_, bound⟩
  · simpa only [pressure_force, read_x, read_y, read_z, cr, nr, lift, bind_tc_ok, xr, yr, zr,
      wordRow] using run
  · rw [value]
    simp only [decode_mk, ha, xv, yv, zv, cv, nv]
    rfl

private theorem difference_spec (l r : Row I64) {a b : ℤ} (hl : WordBound a l) (hr : WordBound b r)
    (fits : a + b ≤ 2 ^ 62 := by norm_num) :
    ∃ out, difference l r = ok out ∧ decode64 out = decode64 l - decode64 r ∧
      WordBound (a + b) out := by
  obtain ⟨x, xr, xv, xb⟩ := sub_word _ _ (hl 0) (hr 0) fits
  obtain ⟨y, yr, yv, yb⟩ := sub_word _ _ (hl 1) (hr 1) fits
  obtain ⟨z, zr, zv, zb⟩ := sub_word _ _ (hl 2) (hr 2) fits
  exact ⟨wordRow x y z, by simp only [difference, read_x, read_y, read_z, xr, yr, zr, bind_tc_ok,
    wordRow], by rw [decode_mk, xv, yv, zv]; rfl, wordRow_bound xb yb zb⟩

private theorem second_difference_spec (m c p : Row I16) :
    ∃ out, second_difference (widenRow m) (widenRow c) (widenRow p) = ok out ∧
      decode64 out = (decode16 p - decode16 c) - (decode16 c - decode16 m) ∧
      WordBound (2 ^ 17) out := by
  obtain ⟨a, ar, av, ab⟩ := difference_spec _ _ (widen_bound p) (widen_bound c)
  obtain ⟨b, br, bv, bb⟩ := difference_spec _ _ (widen_bound c) (widen_bound m)
  obtain ⟨out, run, value, bound⟩ := difference_spec _ _ ab bb
  exact ⟨out, by simp only [second_difference, ar, br, run, bind_tc_ok],
    by rwa [av, bv, widen_decode, widen_decode, widen_decode] at value, bound⟩

private theorem forward_x (q : Site layout) : forward q 0 = (wraps layout).x q := rfl
private theorem forward_y (q : Site layout) : forward q 1 = (wraps layout).y q := rfl
private theorem forward_z (q : Site layout) : forward q 2 = (wraps layout).z q := rfl
private theorem backward_x (q : Site layout) : backward q 0 = (wraps layout).x.symm q := rfl
private theorem backward_y (q : Site layout) : backward q 1 = (wraps layout).y.symm q := rfl
private theorem backward_z (q : Site layout) : backward q 2 = (wraps layout).z.symm q := rfl

/-- The kernel's centered second difference equals the negative normal operator in each direction. -/
theorem viscous_force_spec (hu : RowsAt velocity decode16 ub u)
    (hw : decode64 viscous = ((NativeCt.faceArea h).1 ^ 2, (NativeCt.faceArea h).2.1 ^ 2,
      (NativeCt.faceArea h).2.2 ^ 2)) (hb : WordBound (2 ^ 32) viscous)
    (hi : site.val = (index layout q).val)
    (hm : ∀ j, (component minus j).val = (index layout (backward q j)).val)
    (hp : ∀ j, (component plus j).val = (index layout (forward q j)).val) :
    ∃ out, viscous_force velocity viscous site minus plus = ok out ∧
      decode64 out = NativeCt.viscousForce (wraps layout) h u q ∧ WordBound (2 ^ 51) out := by
  obtain ⟨c, n, cr, nr, cv, nv, _, _⟩ := hu.neighborhood hi (forward q) plus hp
  choose m mr mv mb using fun j ↦ hu.read (hm j)
  choose dx dr dv db using fun j ↦ second_difference_spec (m j) c (n j)
  have delta (j : Fin 3) : decode64 (dx j) = (u (forward q j) - u q) - (u q - u (backward q j)) :=
    by rw [dv, cv, nv, mv]
  choose f fr fv fb using fun j : Fin 3 ↦ weightedSum_spec viscous
    (component (dx 0) j) (component (dx 1) j) (component (dx 2) j) hb (db 0 j) (db 1 j) (db 2 j)
  refine ⟨wordRow (f 0) (f 1) (f 2), ?_, ?_, wordRow_bound ((fb 0).trans (by norm_num))
    ((fb 1).trans (by norm_num)) ((fb 2).trans (by norm_num))⟩
  · simp only [viscous_force, read_x, read_y, read_z, cr, nr, mr, widen_run, dr, bind_tc_ok]
    have assembled : (do
        let x ← weightedSum viscous (component (dx 0) 0) (component (dx 1) 0) (component (dx 2) 0)
        let y ← weightedSum viscous (component (dx 0) 1) (component (dx 1) 1) (component (dx 2) 1)
        let z ← weightedSum viscous (component (dx 0) 2) (component (dx 1) 2) (component (dx 2) 2)
        ok (wordRow x y z)) = ok (wordRow (f 0) (f 1) (f 2)) := by simp only [fr, bind_tc_ok]
    simpa only [weightedSum, bind_assoc_eq, wordRow] using assembled
  · simp only [decode_mk, fv, hw, x64, y64, z64, delta, Prod.fst_sub, Prod.snd_sub,
      forward_x, forward_y, forward_z, backward_x, backward_y, backward_z,
      NativeCt.viscousForce, NativeCt.viscousComponent, NativeCt.Field.ofComponents,
      NativeCt.Field.x, NativeCt.Field.y, NativeCt.Field.z, NativeCt.scale, NativeCt.dT,
      NativeCt.d, Pi.add_apply, Pi.neg_apply, Equiv.apply_symm_apply]
    ext <;> ring

private theorem weighted_square (w : I64) (r : Row I64) (hw : |w.val| ≤ 2 ^ 32)
    (hr : WordBound (2 ^ 16) r) :
    ∃ n term : I128, dot r r = ok n ∧ IScalar.cast .I128 w * n = ok term ∧
      term.val = w.val * NativeCt.dot (decode64 r) (decode64 r) ∧ |term.val| ≤ 3 * 2 ^ 64 := by
  obtain ⟨n, nr, nv, nb⟩ := dot_spec r r hr hr
  have wb : |(IScalar.cast .I128 w).val| ≤ 2 ^ 32 := by rwa [widen128]
  have pb := product_bound wb nb
  have range := i128_fits (pb.trans (by norm_num))
  obtain ⟨term, tr, tv⟩ := spec_imp_exists (I128.mul_spec range.1 range.2)
  refine ⟨n, term, nr, tr, ?_, ?_⟩
  · rw [tv, widen128, nv]
    rfl
  · rw [tv]
    exact pb

/-- The positive loss is formed independently from the three forward velocity differences. -/
theorem viscous_loss_spec (hu : RowsAt velocity decode16 ub u)
    (hw : decode64 viscous = ((NativeCt.faceArea h).1 ^ 2, (NativeCt.faceArea h).2.1 ^ 2,
      (NativeCt.faceArea h).2.2 ^ 2)) (hb : WordBound (2 ^ 32) viscous)
    (hi : site.val = (index layout q).val)
    (hp : ∀ j, (component plus j).val = (index layout (forward q j)).val) :
    ∃ out, viscous_loss velocity viscous site plus = ok out ∧
      out.val = NativeCt.viscousLossAt (wraps layout) h u q ∧ |out.val| ≤ 2 ^ 68 := by
  obtain ⟨c, n, cr, nr, cv, nv, _, _⟩ := hu.neighborhood hi (forward q) plus hp
  choose dx dr dv db using fun j ↦ difference_spec _ _ (widen_bound (n j)) (widen_bound c)
  choose norm term normRun termRun termVal termBound using
    fun j ↦ weighted_square (component viscous j) (dx j) (hb j) (db j)
  obtain ⟨xy, xyr, xyv, xyb⟩ := add_wide _ _ (termBound 0) (termBound 1)
  obtain ⟨out, run, value, bound⟩ := add_wide _ _ xyb (termBound 2)
  refine ⟨out, ?_, ?_, bound.trans (by norm_num)⟩
  · simp only [viscous_loss, read_x, read_y, read_z, cr, nr, widen_run, dr, lift, normRun,
      termRun, xyr, run, bind_tc_ok]
  · simp only [value, xyv, termVal, x64, y64, z64, hw, dv, widen_decode, cv, nv]
    rfl

end Rows

end Mhd.NativeCtReplay
