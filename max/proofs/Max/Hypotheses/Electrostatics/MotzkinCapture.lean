import Max.Generated.MotzkinSource
import Max.Hypotheses.Electrostatics.Motzkin

/-! # The extracted sextic test excludes positive measures -/

namespace Max.Hypotheses.Electrostatics.Motzkin

open Aeneas Aeneas.Std Result WP MaxMotzkinSource.motzkin
open core.convert.num.FromU128U32 MeasureTheory

set_option autoImplicit false

private theorem product_eq (a b c : U32) :
    ∃ p : U128, product a b c = ok p ∧ p.val = a.val * b.val * c.val := by
  have ha : a.val ≤ U32.max := by scalar_tac
  have hb : b.val ≤ U32.max := by scalar_tac
  have hc : c.val ≤ U32.max := by scalar_tac
  have first := Nat.mul_le_mul ha hb
  have second := Nat.mul_le_mul first hc
  obtain ⟨q, hq, vq⟩ := spec_imp_exists (U128.mul_spec (x := «from» a) (y := «from» b)
    (by rw [from_val_eq, from_val_eq]; exact first.trans (by scalar_tac)))
  obtain ⟨p, hp, vp⟩ := spec_imp_exists (U128.mul_spec (x := q) (y := «from» c)
    (by rw [vq, from_val_eq, from_val_eq, from_val_eq]; exact second.trans (by scalar_tac)))
  exact ⟨p, by simp only [product, hq, hp, lift, bind_tc_ok],
    by rw [vp, vq, from_val_eq, from_val_eq, from_val_eq]⟩

theorem exact_verdict (m : MotzkinMoments) :
    m.test = ok (if m.x4_y2.val * m.x2_y4.val * m.z6.val < m.x2_y2_z2.val ^ 3
      then MotzkinVerdict.Excluded else MotzkinVerdict.Inconclusive) := by
  obtain ⟨p, hp, vp⟩ := product_eq m.x4_y2 m.x2_y4 m.z6
  obtain ⟨q, hq, vq⟩ := product_eq m.x2_y2_z2 m.x2_y2_z2 m.x2_y2_z2
  simp only [MotzkinMoments.test, hp, hq, bind_tc_ok, UScalar.lt_equiv, vp, vq, pow_succ,
    pow_zero, one_mul, apply_ite (ok : MotzkinVerdict → _)]

/-- The unit may be any positive real. No denominator is needed in Rust. -/
theorem excludes (m : MotzkinMoments) (h : m.test = ok .Excluded)
    {u : ℝ} (hu : 0 < u) (μ : Measure TwoShell.Point) :
    ¬ Represents μ (m.x4_y2.val * u) (m.x2_y4.val * u) (m.z6.val * u) (m.x2_y2_z2.val * u) := by
  rw [exact_verdict, Result.ok.injEq] at h
  split at h
  · rename_i lt
    have lt' : (m.x4_y2.val : ℝ) * m.x2_y4.val * m.z6.val < (m.x2_y2_z2.val : ℝ) ^ 3 :=
      by exact_mod_cast lt
    intro rep
    apply (mul_lt_mul_of_pos_right lt' (pow_pos hu 3)).not_ge
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc, mul_left_comm, mul_comm] using rep.bound
  · contradiction

end Max.Hypotheses.Electrostatics.Motzkin
