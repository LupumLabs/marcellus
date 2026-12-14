import Mhd.Generated.HallCorrection
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A closed correction ball and two strict margins on a common rational grid. -/

namespace Mhd.HallCorrection

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.HallCorrection

private theorem product_spec (a b c : U32) :
    ∃ p, product a b c = ok p ∧ p.val = a.val * b.val * c.val ∧ p.val < 2 ^ 96 := by
  have ab := Nat.mul_lt_mul_of_lt_of_lt a.hmax b.hmax
  have abc := Nat.mul_lt_mul_of_lt_of_lt ab c.hmax
  change a.val * b.val < 2 ^ 64 at ab
  change a.val * b.val * c.val < 2 ^ 96 at abc
  obtain ⟨t, ht, vt⟩ := spec_imp_exists (U128.mul_spec
    (x := core.convert.num.FromU128U32.from a) (y := core.convert.num.FromU128U32.from b)
    (by simp [U128.max_eq]; omega))
  simp at vt
  obtain ⟨p, hp, vp⟩ := spec_imp_exists (U128.mul_spec
    (x := t) (y := core.convert.num.FromU128U32.from c)
    (by simp [U128.max_eq, vt]; omega))
  simp [vt] at vp
  exact ⟨p, by simp [product, lift, ht, hp], vp, vp.symm ▸ abc⟩

/-- The unbounded integer decision includes the first failing premise. -/
def decision (w : Bounds) : core.result.Result Unit Rejection :=
  let s := w.scale.val
  let r := w.radius.val
  if s = 0 ∨ r = 0 then .Err .Domain
  else if s ≤ w.defect.val then .Err .Inverse
  else if r * s * s <
    w.residual.val * s * s + w.defect.val * r * s + w.quadratic.val * r * r then .Err .Enclosure
  else if w.margin.val * s ≤ w.loss.val * r then .Err .Margin
  else .Ok ()

theorem check_exact (w : Bounds) : check w = ok (decision w) := by
  obtain ⟨a, ea, va, ha⟩ := product_spec w.residual w.scale w.scale
  obtain ⟨b, eb, vb, hb⟩ := product_spec w.defect w.radius w.scale
  obtain ⟨c, ec, vc, hc⟩ := product_spec w.quadratic w.radius w.radius
  obtain ⟨ab, eab, vab⟩ := spec_imp_exists
    (U128.add_spec (x := a) (y := b) (by rw [U128.max_eq]; omega))
  obtain ⟨abc, eabc, vabc⟩ := spec_imp_exists
    (U128.add_spec (x := ab) (y := c) (by rw [U128.max_eq]; omega))
  obtain ⟨d, ed, vd, _⟩ := product_spec w.radius w.scale w.scale
  obtain ⟨l, el, vl, _⟩ := product_spec w.loss w.radius 1#u32
  obtain ⟨m, em, vm, _⟩ := product_spec w.margin w.scale 1#u32
  simp [check, decision, ea, eb, eab, ec, eabc, ed, el, em, vabc, vab, va, vb, vc, vd, vl, vm,
    UScalar.eq_equiv]
  split_ifs <;> simp_all

noncomputable def value (w : Bounds) (x : U32) : ℝ := x.val / (w.scale.val : ℝ)

theorem accepted {w : Bounds} (h : check w = ok (.Ok ())) :
    0 < w.scale.val ∧ 0 < value w w.radius ∧ value w w.defect < 1 ∧
    value w w.residual + value w w.defect * value w w.radius +
      value w w.quadratic * value w w.radius ^ 2 ≤ value w w.radius ∧
    value w w.loss * value w w.radius < value w w.margin := by
  rw [check_exact] at h
  simp only [decision, ok.injEq] at h
  split_ifs at h
  rename_i hd hi he hm
  have hs : 0 < (w.scale.val : ℝ) := by exact_mod_cast (by omega : 0 < w.scale.val)
  have hr : 0 < (w.radius.val : ℝ) := by exact_mod_cast (by omega : 0 < w.radius.val)
  unfold value
  refine ⟨by omega, div_pos hr hs, (div_lt_one hs).mpr ?_, ?_, ?_⟩
  · exact_mod_cast lt_of_not_ge hi
  · have h' : (w.residual.val : ℝ) * w.scale.val * w.scale.val +
        w.defect.val * w.radius.val * (w.scale.val : ℝ) +
        w.quadratic.val * w.radius.val * (w.radius.val : ℝ) ≤
        w.radius.val * w.scale.val * (w.scale.val : ℝ) := by exact_mod_cast le_of_not_gt he
    field_simp
    linarith only [h']
  · have h' : (w.loss.val : ℝ) * w.radius.val < w.margin.val * (w.scale.val : ℝ) := by
      exact_mod_cast lt_of_not_ge hm
    field_simp
    linarith only [h']

end Mhd.HallCorrection
