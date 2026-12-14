import Mhd.Generated.HallOmission
import Mathlib.Tactic.Ring

/-! Exact comparison of a radical budget without forming a 130-bit square. -/

namespace Mhd.HallReversal.Omission

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.HallOmission

private theorem mul {x y : U128} {a b : ℕ}
    (hx : x.val < a) (hy : y.val < b) (h : a * b ≤ 2 ^ 128) :
    ∃ p, x * y = ok p ∧ p.val = x.val * y.val ∧ p.val < a * b := by
  have hp := Nat.mul_lt_mul_of_lt_of_lt hx hy
  obtain ⟨p, ep, vp⟩ := spec_imp_exists (U128.mul_spec (x := x) (y := y)
    (by rw [U128.max_eq]; omega))
  exact ⟨p, ep, vp, vp.symm ▸ hp⟩

private theorem widen (x : U32) : (UScalar.cast .U128 x).val < 2 ^ 32 := by
  rw [U32.cast_U128_val_eq]
  exact x.hmax

theorem quarter_square_spec (x : U128) (hx : x.val < 2 ^ 65) :
    ∃ p, quarter_square x = ok p ∧ p.val = x.val ^ 2 / 16 := by
  obtain ⟨q, eq, vq⟩ := spec_imp_exists (U128.div_spec x (y := 4#u128) (by decide))
  obtain ⟨r, er, vr⟩ := spec_imp_exists (U128.rem_spec x (y := 4#u128) (by decide))
  change q.val = x.val / 4 at vq
  change r.val = x.val % 4 at vr
  have hq : q.val < 2 ^ 63 := by omega
  have hr : r.val < 4 := by omega
  obtain ⟨a, ea, va, ha⟩ := mul hq hq (by decide)
  obtain ⟨b, eb, vb, hb⟩ := mul (show (8#u128).val < 9 by decide) hq (by decide)
  obtain ⟨c, ec, vc, hc⟩ := mul hb hr (by decide)
  obtain ⟨d, ed, vd, hd⟩ := mul hr hr (by decide)
  obtain ⟨e, ee, ve⟩ := spec_imp_exists (U128.add_spec (x := c) (y := d)
    (by rw [U128.max_eq]; omega))
  obtain ⟨f, ef, vf⟩ := spec_imp_exists (U128.div_spec e (y := 16#u128) (by decide))
  change f.val = e.val / 16 at vf
  obtain ⟨p, ep, vp⟩ := spec_imp_exists (U128.add_spec (x := a) (y := f)
    (by rw [U128.max_eq]; omega))
  refine ⟨p, by simp only [quarter_square, eq, er, ea, eb, ec, ed, ee, ef, ep, bind_tc_ok], ?_⟩
  have h : x.val = r.val + 4 * q.val := by omega
  rw [vp, va, vf, ve, vc, vb, vd, show (8#u128).val = 8 by rfl, h,
    show (r.val + 4 * q.val) ^ 2 =
      8 * q.val * r.val + r.val * r.val + 16 * (q.val * q.val) by ring,
    Nat.add_mul_div_left _ _ (by decide), Nat.add_comm]

def base (m : MassRecord) (b : SurvivalBounds) : ℕ :=
  2 * b.model_error.val * m.retained.val + b.tail_survival.val * (m.total.val - m.retained.val)

def limit (m : MassRecord) (t : U32) : ℕ := 2 * m.scale.val * t.val

def mixed (m : MassRecord) (b : SurvivalBounds) : ℕ :=
  b.coupling.val ^ 2 * m.retained.val * (m.total.val - m.retained.val)

structure Certified (m : MassRecord) (b : SurvivalBounds) (t : U32) (e : LossEstimate) : Prop where
  mass : e.record = m
  bounds : e.bounds = b
  tolerance : e.tolerance = t
  numerator : e.numerator.val =
    2 * m.scale.val * m.total.val - b.tail_survival.val * (m.total.val - m.retained.val)
  denominator : e.denominator.val = 2 * m.scale.val * m.scale.val

/-- All input words, including malformed records and the exact equality boundary. -/
theorem certify_spec (m : MassRecord) (b : SurvivalBounds) (t : U32) :
    if m.scale.val = 0 then certify m b t = ok (.Err .ZeroScale)
    else if m.scale.val < m.total.val then certify m b t = ok (.Err .TotalMass)
    else if m.total.val < m.retained.val then certify m b t = ok (.Err .RetainedMass)
    else if m.scale.val < b.tail_survival.val then certify m b t = ok (.Err .TailSurvival)
    else if limit m t < base m b then certify m b t = ok (.Err .Tolerance)
    else if (limit m t - base m b) ^ 2 < mixed m b * 16 then certify m b t = ok (.Err .Tolerance)
    else ∃ e, certify m b t = ok (.Ok e) ∧ Certified m b t e := by
  simp only [certify, UScalar.eq_equiv, show (0#u32).val = 0 by rfl, gt_iff_lt, UScalar.lt_equiv]
  by_cases h0 : m.scale.val = 0
  · simp only [if_pos h0]
  simp only [if_neg h0]
  by_cases hm : m.scale.val < m.total.val
  · simp only [if_pos hm]
  simp only [if_neg hm]
  by_cases ha : m.total.val < m.retained.val
  · simp only [if_pos ha]
  simp only [if_neg ha]
  by_cases hw : m.scale.val < b.tail_survival.val
  · simp only [if_pos hw]
  simp only [if_neg hw]
  obtain ⟨r, er, vr, _⟩ := spec_imp_exists (U128.sub_spec
    (x := UScalar.cast .U128 m.total) (y := UScalar.cast .U128 m.retained)
    (by rw [U32.cast_U128_val_eq, U32.cast_U128_val_eq]; omega))
  rw [U32.cast_U128_val_eq, U32.cast_U128_val_eq] at vr
  have hr : r.val < 2 ^ 32 := by rw [vr]; exact (Nat.sub_le _ _).trans_lt m.total.hmax
  obtain ⟨w, ew, vw, h₁⟩ := mul (widen b.tail_survival) hr (by decide)
  obtain ⟨d, ed, vd, h₂⟩ := mul (show (2#u128).val < 3 by decide) (widen b.model_error) (by decide)
  obtain ⟨p, ep, vp, h₃⟩ := mul h₂ (widen m.retained) (by decide)
  obtain ⟨a, ea, va⟩ := spec_imp_exists (U128.add_spec (x := p) (y := w)
    (by rw [U128.max_eq]; omega))
  obtain ⟨s, es, vs, hs⟩ := mul (show (2#u128).val < 3 by decide) (widen m.scale) (by decide)
  have hs' : s.val < 2 ^ 33 := by
    rw [vs, U32.cast_U128_val_eq, show (2#u128).val = 2 by rfl]
    have h : m.scale.val < 2 ^ 32 := m.scale.hmax
    omega
  obtain ⟨l, el, vl, hl⟩ := mul hs' (widen t) (by decide)
  have hv : a.val = base m b := by
    rw [va, vp, vd, vw, vr, U32.cast_U128_val_eq, U32.cast_U128_val_eq, U32.cast_U128_val_eq]
    rfl
  have hu : l.val = limit m t := by
    rw [vl, vs, U32.cast_U128_val_eq, U32.cast_U128_val_eq]
    rfl
  simp only [lift, er, ew, ed, ep, ea, es, el, bind_tc_ok, hv, hu]
  split
  · rfl
  next h =>
  obtain ⟨x, ex, vx, _⟩ := spec_imp_exists (U128.sub_spec (x := l) (y := a) (by omega))
  obtain ⟨y, ey, vy⟩ := quarter_square_spec x (by omega)
  obtain ⟨u, eu, vu, h₄⟩ := mul (widen b.coupling) (widen b.coupling) (by decide)
  obtain ⟨v, ev, vv, h₅⟩ := mul h₄ (widen m.retained) (by decide)
  obtain ⟨z, ez, vz, _⟩ := mul h₅ hr (by decide)
  have hz : z.val = mixed m b := by
    simp only [vz, vv, vu, vr, U32.cast_U128_val_eq, mixed, pow_two]
  simp only [ex, ey, eu, ev, ez, bind_tc_ok, vy, vx, hu, hv, hz,
    Nat.div_lt_iff_lt_mul (by decide : 0 < 16)]
  split
  · rfl
  obtain ⟨num, en, vn, _⟩ := mul hs (widen m.total) (by decide)
  have hn : w.val ≤ num.val := by
    rw [vw, vr, vn, vs, U32.cast_U128_val_eq, U32.cast_U128_val_eq, U32.cast_U128_val_eq,
      show (2#u128).val = 2 by rfl]
    exact Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
  obtain ⟨offset, eo, vo, _⟩ := spec_imp_exists (U128.sub_spec hn)
  obtain ⟨den, ek, vk, _⟩ := mul hs (widen m.scale) (by decide)
  refine ⟨⟨m, b, t, offset, den⟩, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [en, eo, ek, bind_tc_ok]
  · rw [vo, vn, vs, vw, vr, U32.cast_U128_val_eq, U32.cast_U128_val_eq, U32.cast_U128_val_eq]
    rfl
  · rw [vk, vs, U32.cast_U128_val_eq]
    rfl

def Valid (m : MassRecord) (b : SurvivalBounds) : Prop :=
  0 < m.scale.val ∧ m.total.val ≤ m.scale.val ∧ m.retained.val ≤ m.total.val ∧
    b.tail_survival.val ≤ m.scale.val

theorem accepts (m : MassRecord) (b : SurvivalBounds) (t : U32) :
    (∃ e, certify m b t = ok (.Ok e)) ↔
    Valid m b ∧ base m b ≤ limit m t ∧ mixed m b * 16 ≤ (limit m t - base m b) ^ 2 := by
  have h := certify_spec m b t
  unfold Valid
  split_ifs at h
  all_goals first
    | (simp only [h, Result.ok.injEq, reduceCtorEq, exists_false, false_iff]; omega)
    | (obtain ⟨e, run, _⟩ := h; exact ⟨fun _ => by omega, fun _ => ⟨e, run⟩⟩)

theorem certified {m : MassRecord} {b : SurvivalBounds} {t : U32} {e : LossEstimate}
    (run : certify m b t = ok (.Ok e)) : Certified m b t e := by
  have h := certify_spec m b t
  rw [run] at h
  split_ifs at h <;> simp at h
  exact h

end Mhd.HallReversal.Omission
