import Navier.CyclicTail.Capture.Funs

/-! Exact arithmetic for the retained and outgoing residual test. -/

namespace Navier.CyclicTail

open Aeneas Aeneas.Std WP Result NavierCyclicTailCapture
open hom_poly.cyclic hom_poly.kernel

set_option autoImplicit false

private theorem widen (a : U64) : (UScalar.cast .U128 a).val = a.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  have := U64.lt_succ_max a
  change a.val < 2 ^ 128
  omega

private theorem price (x : U128) (a : U64) (hx : x.val ≤ 2 ^ 58) :
    ∃ z, x * UScalar.cast .U128 a = ok z ∧ z.val = x.val * a.val ∧ z.val ≤ 2 ^ 122 := by
  have ha := U64.lt_succ_max a
  have bound : x.val * (UScalar.cast .U128 a).val ≤ 2 ^ 122 :=
    (Nat.mul_le_mul hx (show (UScalar.cast .U128 a).val ≤ 2 ^ 64 by rw [widen]; omega)).trans
      (by decide)
  obtain ⟨z, h, hv⟩ := spec_imp_exists (U128.mul_spec
    (x := x) (y := UScalar.cast .U128 a) (bound.trans (by rw [U128.max_eq]; decide)))
  exact ⟨z, h, hv.trans (by rw [widen]), hv ▸ bound⟩

theorem check_cube20_return_iff (r : Cube20Residual) (e t : U64) :
    check_cube20_return r e t = ok HomStatus.Ok ↔
      e.val < 6400000000000000 ∧
      160000000000000000 * (r.retained.val + r.assembly.val) +
        (46743168 + 25 * e.val) * r.outgoing.val ≤ 16 * (6400000000000000 - e.val) * t.val := by
  unfold check_cube20_return
  split
  next he =>
    have h : 6400000000000000 ≤ e.val := (UScalar.le_equiv _ _).mp he
    simp [not_lt.mpr h]
  next he =>
    have h : e.val < 6400000000000000 := (UScalar.lt_equiv _ _).mp (lt_of_not_ge he)
    obtain ⟨a, ha, av⟩ := spec_imp_exists (U128.add_spec
      (x := UScalar.cast .U128 r.retained) (y := UScalar.cast .U128 r.assembly)
      (by rw [widen, widen, U128.max_eq]; scalar_tac))
    rw [widen, widen] at av
    have hb : 16#u128 * 2921448#u128 = ok 46743168#u128 := rfl
    have bv : (46743168#u128).val = 46743168 := rfl
    obtain ⟨d, hd, dv⟩ := spec_imp_exists (U128.mul_spec
      (x := 25#u128) (y := UScalar.cast .U128 e)
      (by rw [widen, U128.max_eq]; scalar_tac))
    rw [widen, show (25#u128).val = 25 from rfl] at dv
    obtain ⟨p, hp, pv⟩ := spec_imp_exists (U128.add_spec (x := 46743168#u128) (y := d)
      (by rw [bv, dv, U128.max_eq]; omega))
    rw [bv, dv] at pv
    have aa := U64.lt_succ_max r.retained
    have ab := U64.lt_succ_max r.assembly
    obtain ⟨i, hi, iv⟩ := spec_imp_exists (U128.mul_spec
      (x := 160000000000000000#u128) (y := a)
      (by rw [show (160000000000000000#u128).val = 160000000000000000 from rfl, U128.max_eq]; omega))
    rw [show (160000000000000000#u128).val = 160000000000000000 from rfl, av] at iv
    obtain ⟨o, ho, ov, ob⟩ := price p r.outgoing (by omega)
    obtain ⟨l, hl, lv⟩ := spec_imp_exists (U128.add_spec (x := i) (y := o)
      (by rw [U128.max_eq]; omega))
    obtain ⟨g, hg, gv, _⟩ := spec_imp_exists (U64.sub_spec (x := 6400000000000000#u64)
      (y := e) h.le)
    change g.val = 6400000000000000 - e.val at gv
    obtain ⟨s, hs, sv⟩ := spec_imp_exists (U128.mul_spec (x := 16#u128)
      (y := UScalar.cast .U128 g) (by rw [widen, U128.max_eq]; scalar_tac))
    rw [widen, show (16#u128).val = 16 from rfl, gv] at sv
    obtain ⟨u, hu, uv, _⟩ := price s t (by omega)
    simp only [lift, bind_tc_ok, ha, hb, hd, hp, hi, ho, hl, hg, hs, hu, UScalar.le_equiv,
      lv, iv, ov, pv, uv, sv, h, true_and]
    split <;> simp_all only [Result.ok.injEq, reduceCtorEq]

end Navier.CyclicTail

/-- info: 'Navier.CyclicTail.check_cube20_return_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.check_cube20_return_iff
