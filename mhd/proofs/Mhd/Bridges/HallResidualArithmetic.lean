import Mhd.Generated.HallResidual

/-!
# Exact arithmetic of the four residual weights

The w weight uses a lower bound on the node. All intermediate
products fit before any analytic assumptions on the enclosure.
-/

namespace Mhd.HallResidual

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.HallResidual.hall_residual

abbrev scale : ℕ := 4294967295

def numerator (b : ResidualBounds) (y : U32) :=
  (9*b.u.val + 14*b.p.val + 7*b.v.val)*scale + (14*scale - 5*y.val)*b.w.val

theorem node_bound (y : U32) : y.val ≤ scale := Nat.le_of_lt_succ y.hmax

private theorem word_bound (x : U64) : x.val ≤ 18446744073709551615 := Nat.le_of_lt_succ x.hmax

theorem numerator_bound (b : ResidualBounds) (y : U32) :
    numerator b y ≤ 44*scale*18446744073709551615 := by
  have h := Nat.mul_le_mul (Nat.sub_le (14*scale) (5*y.val)) (word_bound b.w)
  have := word_bound b.u
  have := word_bound b.p
  have := word_bound b.v
  unfold numerator scale
  unfold scale at h
  omega

theorem weighted_exact (b : ResidualBounds) (y : U32) :
    ∃ out, weighted_numerator b y = ok out ∧ out.val = numerator b y := by
  have hu := word_bound b.u
  have hp := word_bound b.p
  have hv := word_bound b.v
  have hy : y.val ≤ 4294967295 := node_bound y
  have hn := numerator_bound b y
  have hscale : NODE_SCALE.val = 4294967295 := by rw [NODE_SCALE]; rfl
  obtain ⟨u,eu,vu⟩ := spec_imp_exists (U128.mul_spec (x := 9#u128)
    (y := core.convert.num.FromU128U64.from b.u) (by simp [U128.max_eq]; omega))
  obtain ⟨p,ep,vp⟩ := spec_imp_exists (U128.mul_spec (x := 14#u128)
    (y := core.convert.num.FromU128U64.from b.p) (by simp [U128.max_eq]; omega))
  obtain ⟨v,ev,vv⟩ := spec_imp_exists (U128.mul_spec (x := 7#u128)
    (y := core.convert.num.FromU128U64.from b.v) (by simp [U128.max_eq]; omega))
  simp at vu vp vv
  obtain ⟨a,ea,va⟩ := spec_imp_exists (U128.add_spec (x := u) (y := p) (by rw [U128.max_eq]; omega))
  obtain ⟨c,ec,vc⟩ := spec_imp_exists (U128.add_spec (x := a) (y := v) (by rw [U128.max_eq]; omega))
  obtain ⟨t,et,vt⟩ := spec_imp_exists (U128.mul_spec (x := 14#u128) (y := NODE_SCALE)
    (by simp [hscale,U128.max_eq]))
  obtain ⟨s,es,vs⟩ := spec_imp_exists (U128.mul_spec (x := 5#u128)
    (y := core.convert.num.FromU128U32.from y) (by simp [U128.max_eq]; omega))
  simp [hscale] at vt vs
  obtain ⟨w,ew,vw,_⟩ := spec_imp_exists (U128.sub_spec (x := t) (y := s) (by omega))
  obtain ⟨d,ed,vd⟩ := spec_imp_exists (U128.mul_spec (x := c) (y := NODE_SCALE)
    (by rw [hscale,U128.max_eq]; omega))
  have hw := Nat.mul_le_mul (show w.val ≤ 14 * 4294967295 by omega) (word_bound b.w)
  obtain ⟨e,ee,ve⟩ := spec_imp_exists (U128.mul_spec (x := w)
    (y := core.convert.num.FromU128U64.from b.w) (by simp [U128.max_eq]; omega))
  simp at ve
  have h : d.val + e.val = numerator b y := by
    rw [vd,hscale,vc,va,vu,vp,vv,ve,vw,vt,vs]
    rfl
  obtain ⟨out,eo,vo⟩ := spec_imp_exists (U128.add_spec (x := d) (y := e)
    (by rw [h,U128.max_eq]; exact hn.trans (by decide)))
  refine ⟨out,?_,vo.trans h⟩
  simp [weighted_numerator,eu,ep,ev,ea,ec,et,es,ew,ed,ee,eo,lift]

end Mhd.HallResidual

/-- info: 'Mhd.HallResidual.numerator_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.HallResidual.numerator_bound
