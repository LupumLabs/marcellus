import Max.Generated.MirrorSource

/-! # Totality and exact decisions for the reflected-pair checker -/

namespace Max.Hypotheses.Electrostatics.MirrorCapture

open Aeneas Aeneas.Std Result WP MaxMirrorSource.mirror
open core.convert.num.FromI128I32

set_option autoImplicit false

def radiusSq (p : MirrorPair) : ℤ := p.x.val ^ 2 + p.y.val ^ 2 + p.z.val ^ 2

def Valid (a b c : MirrorPair) : Prop :=
  0 < a.z.val ∧ 0 < b.z.val ∧ 0 < c.z.val ∧
  a.z.val + b.z.val = c.z.val ∧ radiusSq b = radiusSq a ∧ radiusSq c = radiusSq a ∧
  (b.x.val - a.x.val) * (c.y.val - a.y.val) ≠ (c.x.val - a.x.val) * (b.y.val - a.y.val)

private theorem bound (x : I32) : |x.val| ≤ 2 ^ 31 := by
  rw [abs_le]
  constructor <;> scalar_tac

private theorem product (x y : I128) (hx : |x.val| ≤ 2 ^ 32) (hy : |y.val| ≤ 2 ^ 32) :
    ∃ v : I128, x * y = ok v ∧ v.val = x.val * y.val ∧ |v.val| ≤ 2 ^ 64 := by
  have small : |x.val * y.val| ≤ (2 : ℤ) ^ 64 := by
    rw [abs_mul]
    exact (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)).trans_eq (by decide)
  have fits := abs_le.mp small
  obtain ⟨v, run, val⟩ := spec_imp_exists (I128.mul_spec (x := x) (y := y)
    (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
  exact ⟨v, run, val, val ▸ small⟩

private theorem square (x : I32) :
    ∃ v : I128, «from» x * «from» x = ok v ∧ v.val = x.val ^ 2 ∧ |v.val| ≤ 2 ^ 64 := by
  have h : |(«from» x).val| ≤ 2 ^ 32 := by rw [from_val_eq]; exact (bound x).trans (by decide)
  simpa only [from_val_eq, pow_two] using product _ _ h h

private theorem radius (p : MirrorPair) :
    ∃ v, p.radius_squared = ok v ∧ v.val = radiusSq p := by
  obtain ⟨x, rx, vx, hx⟩ := square p.x
  obtain ⟨y, ry, vy, hy⟩ := square p.y
  obtain ⟨z, rz, vz, hz⟩ := square p.z
  rw [abs_le] at hx hy hz
  obtain ⟨s, rs, vs⟩ := spec_imp_exists (I128.add_spec (x := x) (y := y)
    (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
  obtain ⟨t, rt, vt⟩ := spec_imp_exists (I128.add_spec (x := s) (y := z)
    (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
  exact ⟨t, by simp only [MirrorPair.radius_squared, lift, bind_tc_ok, rx, ry, rz, rs, rt],
    by rw [vt, vs, vx, vy, vz, radiusSq]⟩

private theorem difference (x y : I32) :
    ∃ v : I128, «from» x - «from» y = ok v ∧ v.val = x.val - y.val ∧ |v.val| ≤ 2 ^ 32 := by
  have hx := abs_le.mp (bound x)
  have hy := abs_le.mp (bound y)
  obtain ⟨v, run, val⟩ := spec_imp_exists (I128.sub_spec (x := «from» x) (y := «from» y)
    (by rw [I128.min_eq, from_val_eq, from_val_eq]; omega)
    (by rw [I128.max_eq, from_val_eq, from_val_eq]; omega))
  rw [from_val_eq, from_val_eq] at val
  exact ⟨v, run, val, by rw [abs_le]; omega⟩

/-- First failure over mathematical integers, including simultaneous faults. -/
def verdict (a b c : MirrorPair) : core.result.Result Unit MirrorError :=
  if a.z.val ≤ 0 ∨ b.z.val ≤ 0 ∨ c.z.val ≤ 0 then .Err .Height
  else if a.z.val + b.z.val ≠ c.z.val then .Err .Balance
  else if radiusSq b ≠ radiusSq a ∨ radiusSq c ≠ radiusSq a then .Err .Radius
  else if (b.x.val - a.x.val) * (c.y.val - a.y.val) =
      (c.x.val - a.x.val) * (b.y.val - a.y.val) then .Err .Span
  else .Ok ()

theorem exact_verdict (a b c : MirrorPair) :
    verify_mirror_arc a b c = ok (verdict a b c) := by
  have ha := abs_le.mp (bound a.z)
  have hb := abs_le.mp (bound b.z)
  obtain ⟨z, add, height⟩ := spec_imp_exists (I128.add_spec (x := «from» a.z) (y := «from» b.z)
    (by rw [I128.min_eq, from_val_eq, from_val_eq]; omega)
    (by rw [I128.max_eq, from_val_eq, from_val_eq]; omega))
  obtain ⟨ra, ar, av⟩ := radius a
  obtain ⟨rb, br, bv⟩ := radius b
  obtain ⟨rc, cr, cv⟩ := radius c
  obtain ⟨bx, bxr, bxv, bxb⟩ := difference b.x a.x
  obtain ⟨by', byr, byv, byb⟩ := difference b.y a.y
  obtain ⟨cx, cxr, cxv, cxb⟩ := difference c.x a.x
  obtain ⟨cy, cyr, cyv, cyb⟩ := difference c.y a.y
  obtain ⟨l, lr, lv, _⟩ := product bx cy bxb cyb
  obtain ⟨r, rr, rv, _⟩ := product cx by' cxb byb
  simp only [verify_mirror_arc, IScalar.le_equiv, show (0#i32).val = 0 from rfl,
    lift, bind_tc_ok, add, bne_iff_ne, ne_eq, IScalar.eq_equiv, height, from_val_eq,
    ar, br, cr, av, bv, cv, bxr, byr, cxr, cyr, lr, rr, lv, rv, bxv, byv, cxv, cyv]
  simp only [verdict, ite_or, ne_eq, apply_ite Result.ok]

theorem verify (a b c : MirrorPair) :
    ∃ r, verify_mirror_arc a b c = ok r ∧ (r = core.result.Result.Ok () ↔ Valid a b c) := by
  refine ⟨_, exact_verdict a b c, ?_⟩
  unfold verdict
  split_ifs <;> simp [Valid] <;> grind

end Max.Hypotheses.Electrostatics.MirrorCapture
