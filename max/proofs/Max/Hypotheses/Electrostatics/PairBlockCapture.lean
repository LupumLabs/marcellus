import Max.Generated.PairBlockSource
import Max.Hypotheses.Electrostatics.BalancedFiber

/-! # Binding the common-unit Rust predicate to the fiber theorem -/

namespace Max.Hypotheses.Electrostatics.Balanced.Fiber

open Aeneas Aeneas.Std Result WP MaxPairBlockSource.quadratic

set_option autoImplicit false

private theorem product (x y : I64) :
    ∃ p : I128, IScalar.cast .I128 x * IScalar.cast .I128 y = ok p ∧ p.val = x.val * y.val := by
  have widen (w : I64) : (IScalar.cast .I128 w).val = w.val :=
    IScalar.val_mod_pow_greater_numBits .I128 w (by decide)
  have bound (w : I64) : |w.val| ≤ 2 ^ 63 := by rw [abs_le]; constructor <;> scalar_tac
  have fits : |x.val * y.val| ≤ 2 ^ 63 * 2 ^ 63 := by
    rw [abs_mul]
    exact mul_le_mul (bound x) (bound y) (abs_nonneg _) (by decide)
  rw [abs_le] at fits
  simpa only [widen] using spec_imp_exists (I128.mul_spec
    (x := IScalar.cast .I128 x) (y := IScalar.cast .I128 y)
    (by rw [widen, widen, I128.min_eq]; omega) (by rw [widen, widen, I128.max_eq]; omega))

theorem exact_block (a b c : I64) :
    is_pd_2x2_i64 a b c =
      ok (decide (0 < a.val ∧ 0 < c.val ∧ b.val ^ 2 < a.val * c.val)) := by
  obtain ⟨p, hp, vp⟩ := product a c
  obtain ⟨q, hq, vq⟩ := product b b
  simp only [is_pd_2x2_i64, Aeneas.Std.lift, bind_tc_ok, hp, hq, gt_iff_lt,
    IScalar.lt_equiv, show (0#i64).val = 0 from rfl, vp, vq, sq]
  split_ifs <;> simp_all

/-- One positive scale must encode all three entries, including the signed cross term. -/
theorem block_iff {a b c : I64} {M : Block} {u : ℝ}
    (hu : 0 < u) (ha : M.a = a.val * u) (hb : M.b = b.val * u) (hc : M.c = c.val * u) :
    is_pd_2x2_i64 a b c = ok true ↔ M.Positive := by
  rw [exact_block, ok.injEq, decide_eq_true_eq, Block.Positive, ha, hb, hc,
    mul_pos_iff_of_pos_right hu, mul_pos_iff_of_pos_right hu, mul_pow, mul_mul_mul_comm,
    ← sq u, mul_lt_mul_iff_left₀ (sq_pos_of_pos hu)]
  norm_cast

theorem sextactic_rejected : is_pd_2x2_i64 1#i64 (-49)#i64 1#i64 = ok false := by
  rw [exact_block, ok.injEq]
  decide

end Max.Hypotheses.Electrostatics.Balanced.Fiber
