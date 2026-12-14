import Max.Generated.StripSource
import Max.Hypotheses.Electrostatics.KernelJetsTripleSharp

/-! # Exact three-layer decision on every pair of input words -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

open Aeneas Aeneas.Std Result WP MaxStripSource.strip
open core.convert.num.FromU128U32

set_option autoImplicit false

private theorem clears_iff {n d : ℕ} (pos : 0 < d) (small : 8*n ≤ d) :
    30*n*d ≤ 35*n*n + 3*d*d ↔ (n:ℝ)/d ≤ tripleThreshold := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast pos
  have hi : (n:ℝ)/d ≤ 1/8 := by
    rw [div_le_div_iff₀ hd (by norm_num)]
    linarith [show 8 * (n:ℝ) ≤ d by exact_mod_cast small]
  rw [← triple_sign hi, ← mul_nonneg_iff_of_pos_left (pow_pos hd 2)]
  rw [show (d:ℝ)^2 * (35*(n/(d:ℝ))^2 - 30*(n/(d:ℝ)) + 3) =
    35*n*n + 3*d*(d:ℝ) - 30*n*d by field_simp; ring, sub_nonneg]
  norm_cast

/-- The guard rejects the wrong branch of the quadratic before evaluation.
The remaining arithmetic fits in the captured unsigned intermediates. -/
theorem three_layer_verdict (a b : U32) :
    three_layer_strip a b = ok (if b.val = 0 ∨ b.val < a.val then .InvalidWidth
      else if (a.val : ℝ) / b.val ≤ tripleThreshold then .Feasible else .Excluded) := by
  simp only [three_layer_strip, lift, bind_tc_ok, UScalar.eq_equiv,
    show (0#u32).val = 0 from rfl, gt_iff_lt, ge_iff_le, UScalar.lt_equiv,
    UScalar.le_equiv, ite_or, apply_ite (ok : StripVerdict → _)]
  split
  · rfl
  split
  · rfl
  set n := «from» a
  set d := «from» b
  have vn : n.val = a.val := from_val_eq _
  have vd : d.val = b.val := from_val_eq _
  have hn : n.val ≤ 4294967295 := by rw [vn]; scalar_tac
  have hd : d.val ≤ 4294967295 := by rw [vd]; scalar_tac
  have pos : 0 < b.val := by omega
  obtain ⟨eight, m₈, v₈⟩ := spec_imp_exists (U128.mul_spec (x := 8#u128) (y := n)
    (by scalar_tac))
  change eight.val = 8*n.val at v₈
  rw [m₈, bind_tc_ok, v₈]
  split
  next large =>
    have hi : 1/8 < (a.val : ℝ) / b.val := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      have h : b.val < 8*a.val := by omega
      linarith [show (b.val:ℝ) < 8*a.val by exact_mod_cast h]
    have no : ¬ (a.val:ℝ) / b.val ≤ tripleThreshold := by linarith [tripleThreshold_bounds.2]
    simp [no]
  next small =>
    obtain ⟨x, mx, vx⟩ := spec_imp_exists (U128.mul_spec (x := 35#u128) (y := n)
      (by scalar_tac))
    change x.val = 35*n.val at vx
    obtain ⟨xx, mxx, vxx⟩ := spec_imp_exists (U128.mul_spec (x := x) (y := n)
      (by rw [vx]; exact (Nat.mul_le_mul (Nat.mul_le_mul_left 35 hn) hn).trans (by scalar_tac)))
    obtain ⟨y, my, vy⟩ := spec_imp_exists (U128.mul_spec (x := 3#u128) (y := d)
      (by scalar_tac))
    change y.val = 3*d.val at vy
    obtain ⟨yy, myy, vyy⟩ := spec_imp_exists (U128.mul_spec (x := y) (y := d)
      (by rw [vy]; exact (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hd) hd).trans (by scalar_tac)))
    obtain ⟨lhs, ml, vl⟩ := spec_imp_exists (U128.add_spec (x := xx) (y := yy)
      (by rw [vxx,vyy,vx,vy]
          exact (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 35 hn) hn)
            (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hd) hd)).trans (by scalar_tac)))
    obtain ⟨z, mz, vz⟩ := spec_imp_exists (U128.mul_spec (x := 30#u128) (y := n)
      (by scalar_tac))
    change z.val = 30*n.val at vz
    obtain ⟨rhs, mr, vr⟩ := spec_imp_exists (U128.mul_spec (x := z) (y := d)
      (by rw [vz]; exact (Nat.mul_le_mul (Nat.mul_le_mul_left 30 hn) hd).trans (by scalar_tac)))
    have sign : rhs.val ≤ lhs.val ↔ (a.val:ℝ) / b.val ≤ tripleThreshold := by
      rw [vr,vl,vz,vxx,vyy,vx,vy,vn,vd]
      exact clears_iff pos (by omega)
    simp only [mx,mxx,my,myy,ml,mz,mr,bind_tc_ok,sign]

open scoped Classical in
/-- The program classifies all ordered triples, including invalid inputs. -/
theorem three_layer_unbounded_verdict (a b : U32) :
    three_layer_strip a b = ok (if b.val = 0 ∨ b.val < a.val then .InvalidWidth
      else if ∃ i j k, i ≤ j ∧ j ≤ k ∧ StripTriple i j k ((a.val:ℝ) / b.val)
        then .Feasible else .Excluded) := by
  rw [three_layer_verdict]
  simp only [triple_threshold]

theorem three_layer_budget_iff (a b : U32) {D : ℕ} (budget : 8 ≤ D) :
    three_layer_strip a b = ok .Feasible ↔
      0 < b.val ∧ a.val ≤ b.val ∧
        ∃ i j k, i ≤ j ∧ j ≤ k ∧ k < D ∧ StripTriple i j k ((a.val:ℝ) / b.val) := by
  rw [three_layer_verdict, triple_budget_iff budget]
  split_ifs <;> simp_all <;> omega

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
