import Max.Generated.StripSource
import Max.Hypotheses.Electrostatics.KernelJetsThreshold

/-! # Exact comparison with the quartic and sextic strip threshold -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

open Aeneas Aeneas.Std Result WP MaxStripSource.strip
open core.convert.num.FromU128U32

set_option autoImplicit false

private def clears (n d : ℕ) : Prop :=
  n*n * (10*d*d + n*(56*d - 105*n)) < d*d*d * (d - 8*n)

private theorem clears_iff {n d : ℕ} (pos : 0 < d) (small : 9*n ≤ d) :
    clears n d ↔ StripPair 3 5 ((n : ℝ) / d) := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast pos
  have hi : (n : ℝ) / d ≤ 1/9 := by
    rw [div_le_div_iff₀ hd (by norm_num)]
    linarith [show 9 * (n : ℝ) ≤ d by exact_mod_cast small]
  rw [strip_iff_transition (by positivity) hi]
  have eq : (d : ℝ)^4 * transition (n / (d : ℝ)) =
      d*d*d * ((d : ℝ) - 8*n) - n*n * (10*d*d + n*(56*(d : ℝ) - 105*n)) := by
    unfold transition
    field_simp
    ring
  rw [← mul_pos_iff_of_pos_left (pow_pos hd 4), eq, sub_pos]
  unfold clears
  have h₁ : 8*n ≤ d := by omega
  have h₂ : 105*n ≤ 56*d := by omega
  norm_cast

open scoped Classical in
/-- All word inputs terminate. On the closed unit interval the returned
verdict decides existence, including the leading sign and strict margin. -/
theorem strip_verdict (a b : U32) :
    quartic_sextic_strip a b = ok (if b.val = 0 ∨ b.val < a.val then .InvalidWidth
      else if StripPair 3 5 ((a.val : ℝ) / b.val) then .Feasible else .Excluded) := by
  simp only [quartic_sextic_strip, lift, bind_tc_ok, UScalar.eq_equiv,
    show (0#u32).val = 0 from rfl, gt_iff_lt, UScalar.lt_equiv, ite_or,
    apply_ite (ok : StripVerdict → _)]
  split
  · rfl
  split
  · rfl
  set n := «from» a
  set d := «from» b
  have vn : n.val = a.val := from_val_eq _
  have vd : d.val = b.val := from_val_eq _
  have hd : d.val ≤ 4294967295 := by rw [vd]; scalar_tac
  obtain ⟨nine, m₉, v₉⟩ := spec_imp_exists (U128.mul_spec (x := 9#u128) (y := n)
    (by rw [vn]; scalar_tac))
  change nine.val = 9*n.val at v₉
  rw [m₉, bind_tc_ok]
  rw [v₉]
  have pos : 0 < b.val := by omega
  split
  next large =>
    have no : ¬ StripPair 3 5 ((a.val : ℝ) / b.val) := by
      rw [sharp_threshold (by positivity)]
      have hi : 1/9 < (a.val : ℝ) / b.val := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
        have h : b.val < 9*a.val := by omega
        linarith [show (b.val : ℝ) < 9*a.val by exact_mod_cast h]
      linarith [threshold_bounds.2]
    simp [no]
  next small =>
    have hn : n.val ≤ 4294967295 / 9 := by omega
    have dd := Nat.mul_le_mul hd hd
    have ddd := Nat.mul_le_mul dd hd
    obtain ⟨sq, ms, vs⟩ := spec_imp_exists (U128.mul_spec (x := d) (y := d)
      (dd.trans (by scalar_tac)))
    obtain ⟨cube, mc, vc⟩ := spec_imp_exists (U128.mul_spec (x := sq) (y := d)
      (by rw [vs]; exact ddd.trans (by scalar_tac)))
    obtain ⟨eight, m₈, v₈⟩ := spec_imp_exists (U128.mul_spec (x := 8#u128) (y := n)
      (by scalar_tac))
    change eight.val = 8*n.val at v₈
    obtain ⟨gap, mg, vg, -⟩ := spec_imp_exists (U128.sub_spec (x := d) (y := eight) (by omega))
    have gapBound : gap.val ≤ 4294967295 := by omega
    obtain ⟨left, ml, vl⟩ := spec_imp_exists (U128.mul_spec (x := cube) (y := gap)
      (by rw [vc, vs]; exact (Nat.mul_le_mul ddd gapBound).trans (by scalar_tac)))
    obtain ⟨ns, mn, vns⟩ := spec_imp_exists (U128.mul_spec (x := n) (y := n)
      ((Nat.mul_le_mul hn hn).trans (by scalar_tac)))
    obtain ⟨ten, mt, vt⟩ := spec_imp_exists (U128.mul_spec (x := 10#u128) (y := d)
      (by scalar_tac))
    change ten.val = 10*d.val at vt
    have baseBound := Nat.mul_le_mul (Nat.mul_le_mul_left 10 hd) hd
    obtain ⟨base, mb, vb⟩ := spec_imp_exists (U128.mul_spec (x := ten) (y := d)
      (by rw [vt]; exact baseBound.trans (by scalar_tac)))
    obtain ⟨x, mx, vx⟩ := spec_imp_exists (U128.mul_spec (x := 56#u128) (y := d)
      (by scalar_tac))
    obtain ⟨y, my, vy⟩ := spec_imp_exists (U128.mul_spec (x := 105#u128) (y := n)
      (by scalar_tac))
    change x.val = 56*d.val at vx
    change y.val = 105*n.val at vy
    obtain ⟨z, mz, vz, -⟩ := spec_imp_exists (U128.sub_spec (x := x) (y := y) (by omega))
    have extraBound := Nat.mul_le_mul hn (show z.val ≤ 56*4294967295 by omega)
    obtain ⟨extra, me, ve⟩ := spec_imp_exists (U128.mul_spec (x := n) (y := z)
      (extraBound.trans (by scalar_tac)))
    have total := Nat.add_le_add baseBound extraBound
    obtain ⟨sum, ma, va⟩ := spec_imp_exists (U128.add_spec (x := base) (y := extra)
      (by rw [vb, vt, ve]; exact total.trans (by scalar_tac)))
    obtain ⟨right, mr, vr⟩ := spec_imp_exists (U128.mul_spec (x := ns) (y := sum)
      (by
        rw [vns, va, vb, vt, ve]
        exact (Nat.mul_le_mul (Nat.mul_le_mul hn hn) total).trans (by scalar_tac)))
    have sign : right.val < left.val ↔ StripPair 3 5 ((a.val : ℝ) / b.val) := by
      rw [← clears_iff pos (by omega), vr, vl, vns, va, vb, vt, ve, vz, vx, vy, vc, vs, vg, v₈,
        vn, vd]
      rfl
    simp only [ms, mc, m₈, mg, ml, mn, mt, mb, mx, my, mz, me, ma, mr, bind_tc_ok, sign]

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
