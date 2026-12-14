import Max.Generated.OctahedralSource
import Max.Hypotheses.Electrostatics.TwoShell

/-! # Checked verdict for the two octahedral orbits -/

namespace Max.Hypotheses.Electrostatics.OctahedralCapture

open Aeneas Aeneas.Std Result WP MaxOctahedralSource.octahedral
open core.convert.num.FromU128U32

set_option autoImplicit false

private theorem square (a b : U32) :
    ∃ s : U128, scaled_square a b = ok s ∧ s.val = a.val * b.val ^ 2 ∧
      s.val ≤ U32.max * U32.max * U32.max := by
  have ha : a.val ≤ U32.max := by scalar_tac
  have hb : b.val ≤ U32.max := by scalar_tac
  have first := Nat.mul_le_mul ha hb
  have second := Nat.mul_le_mul first hb
  obtain ⟨p, hp, vp⟩ := spec_imp_exists (U128.mul_spec (x := «from» a) (y := «from» b)
    (by rw [from_val_eq, from_val_eq]; exact first.trans (by scalar_tac)))
  obtain ⟨s, hs, vs⟩ := spec_imp_exists (U128.mul_spec (x := p) (y := «from» b)
    (by rw [vp, from_val_eq, from_val_eq]; exact second.trans (by scalar_tac)))
  simp only [from_val_eq] at vp vs
  rw [vp] at vs
  exact ⟨s, by simp only [scaled_square, hp, hs, lift, bind_tc_ok],
    by rw [vs, pow_two, mul_assoc], vs.trans_le second⟩

/-- Validation precedes both moment checks. The last check is reduced
using the quartic identity and positivity. -/
def verdict (a b n d : ℕ) : core.result.Result Unit OctahedralError :=
  if a = 0 ∨ b = 0 then .Err .ZeroMass
  else if n = 0 ∨ d ≤ n then .Err .InvalidRadius
  else if 4 * (a * d ^ 2) ≠ b * n ^ 2 then .Err .FourthMoment
  else if 13 * n ≠ 2 * d then .Err .SixthMoment
  else .Ok ()

theorem exact_verdict (r : OctahedralRule) :
    verify_octahedral r = ok (verdict r.axis_mass.val r.edge_mass.val
      r.radius_sq_num.val r.radius_sq_den.val) := by
  obtain ⟨s, hs, vs, bound⟩ := square r.axis_mass r.radius_sq_den
  obtain ⟨t, ht, vt, _⟩ := square r.edge_mass r.radius_sq_num
  obtain ⟨x, hx, vx⟩ := spec_imp_exists (U128.mul_spec (x := 4#u128) (y := s)
    (by exact (Nat.mul_le_mul_left 4 bound).trans (by scalar_tac)))
  obtain ⟨y, hy, vy⟩ := spec_imp_exists (U128.mul_spec (x := 13#u128) (y := «from» r.radius_sq_num)
    (by rw [from_val_eq]; scalar_tac))
  obtain ⟨z, hz, vz⟩ := spec_imp_exists (U128.mul_spec (x := 2#u128) (y := «from» r.radius_sq_den)
    (by rw [from_val_eq]; scalar_tac))
  simp only [verify_octahedral, verdict, hs, ht, hx, hy, hz, lift, bind_tc_ok, UScalar.eq_equiv,
    show (0#u32).val = 0 from rfl, ge_iff_le, UScalar.le_equiv,
    bne_iff_ne, ne_eq, vx, vy, vz, vs, vt, from_val_eq,
    show (4#u128).val = 4 from rfl, show (13#u128).val = 13 from rfl,
    show (2#u128).val = 2 from rfl]
  simp only [ite_or, apply_ite (ok : core.result.Result Unit OctahedralError → _)]

private theorem verdict_ok (a b n d : ℕ) :
    verdict a b n d = .Ok () ↔
    0 < a ∧ 0 < b ∧ 0 < n ∧ n < d ∧ 4 * (a * d ^ 2) = b * n ^ 2 ∧ 13 * n = 2 * d := by
  unfold verdict
  split_ifs <;> simp <;> omega

private theorem parameters {a b n d : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hd : n < d) :
    4 * (a * d ^ 2) = b * n ^ 2 ∧ 13 * n = 2 * d ↔ TwoShell.Exact (a / (a + b)) (n / d) := by
  have hd' := hn.trans hd
  have hab := add_pos ha hb
  rw [TwoShell.exact_iff_parameters (by positivity)
    ((div_lt_one hab).mpr (by linarith)) (by positivity), div_eq_div_iff hab.ne' (by norm_num),
    div_eq_div_iff hd'.ne' (by norm_num)]
  constructor
  · rintro ⟨h4, h6⟩
    refine ⟨mul_right_cancel₀ (pow_ne_zero 2 hd'.ne') ?_, by linarith⟩
    linear_combination 169/4 * h4 + b/4 * (13*n + 2*d) * h6
  · rintro ⟨h4, h6⟩
    refine ⟨?_, by linarith⟩
    linear_combination 4/169 * d^2 * h4 - b/169 * (13*n + 2*d) * h6

/-- Acceptance is equivalent to admissible parameters and exactness on the
whole harmonic subspace, including for non-reduced input ratios. -/
theorem accepts_iff (r : OctahedralRule) :
    verify_octahedral r = ok (.Ok ()) ↔
      0 < r.axis_mass.val ∧ 0 < r.edge_mass.val ∧
      0 < r.radius_sq_num.val ∧ r.radius_sq_num.val < r.radius_sq_den.val ∧
      TwoShell.Exact ((r.axis_mass.val : ℝ) / (r.axis_mass.val + (r.edge_mass.val : ℝ)))
        ((r.radius_sq_num.val : ℝ) / r.radius_sq_den.val) := by
  rw [exact_verdict, Result.ok.injEq, verdict_ok]
  refine and_congr_right fun ha => and_congr_right fun hb =>
    and_congr_right fun hn => and_congr_right fun hd => ?_
  rw [← parameters (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hn) (by exact_mod_cast hd)]
  norm_cast

end Max.Hypotheses.Electrostatics.OctahedralCapture
