import Navier.HomPolyCapture.StreamingAndGateRefinement

/-!
# Strict unsigned products with no shift

Both full products fit in 512 bits. The extracted gate shifts the left
product by zero, so the overflow branch is impossible.
-/

namespace Navier.HomPolyCapture.Meaning

open Aeneas Aeneas.Std Aeneas.Std.WP Result NavierHomPolyCapture
open Navier.HomPolyCapture.Soundness (mag4Val)
open Navier.HomPolyCapture.ArithRefinement
open Navier.HomPolyCapture.StreamingAndGateRefinement (check_u512_product_lt_shifted_sound)

set_option autoImplicit false

theorem strict_product_iff (w x y z : Array U64 4#usize) :
    hom_poly.kernel.check_u512_product_lt_shifted w x 0#u32 y z 0#u32 true =
      Result.ok hom_poly.kernel.HomStatus.Ok ↔
    mag4Val w * mag4Val x < mag4Val y * mag4Val z := by
  constructor
  · intro ok
    simpa only [if_true, show (0#u32).val = 0 from rfl, pow_zero, mul_one] using
      check_u512_product_lt_shifted_sound _ _ _ _ _ _ true ok
  intro lt
  unfold hom_poly.kernel.check_u512_product_lt_shifted
  obtain ⟨a, ha, va⟩ := spec_imp_exists (mul_mag4_full_spec w x)
  obtain ⟨b, hb, vb⟩ := spec_imp_exists (mul_mag4_full_spec y z)
  rw [ha, bind_tc_ok, hb, bind_tc_ok, if_pos (le_refl _),
    show 0#u32 - 0#u32 = ok 0#u32 from rfl, bind_tc_ok]
  obtain ⟨o, ho, vo⟩ := spec_imp_exists (u512_shl_spec { limbs := a } 0#u32)
  rw [ho, bind_tc_ok]
  cases o with
  | none =>
    simp only [show (0#u32).val = 0 from rfl, pow_zero, mul_one] at vo
    exact False.elim ((u512Val_lt a).not_ge vo)
  | some lhs =>
    dsimp only
    simp only [show (0#u32).val = 0 from rfl, pow_zero, mul_one] at vo
    obtain ⟨ord, cmp, less, _, _⟩ := spec_imp_exists (u512_cmp_spec lhs { limbs := b })
    have neg : ord.val = -1 := less.mpr (by rw [vo, va, vb]; exact lt)
    have strict : ord < 0#i8 := (IScalar.lt_equiv _ _).mpr (by rw [neg]; decide)
    rw [cmp, bind_tc_ok, if_pos rfl, if_pos strict]

end Navier.HomPolyCapture.Meaning

/-- info: 'Navier.HomPolyCapture.Meaning.strict_product_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.strict_product_iff
