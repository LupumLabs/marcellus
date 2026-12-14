import Max.Generated.FacetSource
import Max.Hypotheses.Electrostatics.BalancedFacet

/-! # Exact window and clearance decisions for the extracted Rust predicate -/

namespace Max.Hypotheses.Electrostatics.Balanced.Ellipsoid

open Aeneas Aeneas.Std Result WP MaxFacetSource.facet
open core.convert.num.FromI128I32

set_option autoImplicit false

private theorem widen {ty : UScalarTy} (d : UScalar ty) (small : d.val < 2 ^ 64) :
    (UScalar.hcast .I128 d).val = (d.val : ℤ) := by
  have fits : (d.val : ℤ) ≤ IScalar.max .I128 := by
    norm_num [IScalar.max, IScalarTy.numBits, I128.max_eq]
    omega
  simpa only [Aeneas.Std.lift, WP.spec_ok] using UScalar.hcast_inBounds_spec .I128 d fits

private theorem widen32 (d : U32) : (UScalar.hcast .I128 d).val = (d.val : ℤ) :=
  widen d (by have : d.val < 2 ^ 32 := d.bv.isLt; omega)

private theorem product (x y : I128) {a b : ℤ} (hx : |x.val| ≤ a) (hy : |y.val| ≤ b)
    (fits : a * b < 2 ^ 127) :
    ∃ v : I128, x * y = ok v ∧ v.val = x.val * y.val ∧ |v.val| ≤ a * b := by
  have h : |x.val * y.val| ≤ a * b := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have small := abs_lt.mp (h.trans_lt fits)
  obtain ⟨v, run, val⟩ := spec_imp_exists (I128.mul_spec (x := x) (y := y)
    (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
  exact ⟨v, run, val, val ▸ h⟩

def Valid (l : Facet) (n d : U32) : Prop :=
  n.val ≠ 0 ∧ n.val < d.val ∧ 0 < l.offset.val ∧
  ((d.val : ℤ) + n.val) * l.radius_squared.val < (d.val : ℤ) * l.offset.val ^ 2

instance (l : Facet) (n d : U32) : Decidable (Valid l n d) := by unfold Valid; infer_instance

theorem exact_clearance (l : Facet) (n d : U32) :
    l.clears n d = ok (decide (Valid l n d)) := by
  have hd : d.val < 2 ^ 32 := d.bv.isLt
  have hn : n.val < 2 ^ 32 := n.bv.isLt
  have hr : l.radius_squared.val < 2 ^ 64 := l.radius_squared.bv.isLt
  have ho : |(«from» l.offset).val| ≤ 2 ^ 31 := by
    rw [from_val_eq, abs_le]; constructor <;> scalar_tac
  have hden : |(UScalar.hcast .I128 d).val| ≤ 2 ^ 32 := by rw [widen32, abs_le]; omega
  obtain ⟨p, rp, vp, hp⟩ := product _ _ hden ho (by decide)
  obtain ⟨q, rq, vq, _⟩ := product _ _ hp ho (by decide)
  obtain ⟨s, rs, vs⟩ := spec_imp_exists (I128.add_spec
    (x := UScalar.hcast .I128 d) (y := UScalar.hcast .I128 n)
    (by rw [I128.min_eq, widen32, widen32]; omega)
    (by rw [I128.max_eq, widen32, widen32]; omega))
  have hs : |s.val| ≤ 2 ^ 33 := by rw [vs, widen32, widen32, abs_le]; omega
  have hw := widen l.radius_squared hr
  have ht : |(UScalar.hcast .I128 l.radius_squared).val| ≤ 2 ^ 64 := by rw [hw, abs_le]; omega
  obtain ⟨t, rt, vt, _⟩ := product _ _ hs ht (by decide)
  simp only [Facet.clears, Aeneas.Std.lift, bind_tc_ok, rp, rq, rs, rt, ge_iff_le, gt_iff_lt,
    UScalar.eq_equiv, UScalar.le_equiv, IScalar.le_equiv, IScalar.lt_equiv,
    show (0#u32).val = 0 from rfl, show (0#i32).val = 0 from rfl, vq, vp, vs, vt,
    hw, widen32, from_val_eq, Valid, pow_two, mul_assoc]
  split_ifs <;> simp_all

/-- A common unit binds the signed intercept and its squared support radius. -/
def Encodes (l : Facet) (plane : Plane) (f : Form) : Prop :=
  ∃ u : ℚ, 0 < u ∧ plane.offset f = l.offset.val * u ∧
    plane.radiusSq f = l.radius_squared.val * u ^ 2

theorem clears_iff {l : Facet} {plane : Plane} {f : Form} (binds : Encodes l plane f)
    (n d : U32) :
    l.clears n d = ok true ↔ 0 < n.val ∧ n.val < d.val ∧
      plane.clears f (1 + (n.val : ℚ) / d.val) := by
  obtain ⟨u, hu, h₁, h₂⟩ := binds
  rw [exact_clearance, ok.injEq, decide_eq_true_eq, Valid, Plane.clears, decide_eq_true_eq,
    h₁, h₂, Nat.pos_iff_ne_zero]
  refine and_congr_right fun hn => and_congr_right fun hnd => ?_
  have hd : 0 < (d.val : ℚ) := by exact_mod_cast (show 0 < d.val by omega)
  rw [mul_pos_iff_of_pos_right hu, mul_pow, ← mul_assoc, mul_lt_mul_iff_left₀ (sq_pos_of_pos hu),
    ← div_self hd.ne', ← add_div, div_mul_eq_mul_div, div_lt_iff₀ hd, mul_comm _ (d.val : ℚ)]
  norm_cast

end Max.Hypotheses.Electrostatics.Balanced.Ellipsoid
