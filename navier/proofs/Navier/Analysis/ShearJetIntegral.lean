import Navier.Analysis.ShearJetCheck
import Navier.Analysis.ShearJetVector
import Navier.Analysis.ShearJetReduction

/-!
# Exact integration of the quadratic response

The first table supplies finite support for each Fourier pairing.
The derivative certificate evaluates the time integral at its endpoints.
-/

namespace Navier.Shear.Nonlinear.Fourier.Jet

open Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

private theorem eval_pairing (a b : Table) (T t : ℝ) :
    eval (pairing a b) T t =
      ∑' k, ⟪(row a k).val Complex.I T t, (row b k).val Complex.I T t⟫_ℝ := by
  rw [tsum_eq_sum (s := (keys a).toFinset)]
  · rw [List.sum_toFinset _ (keys_nodup a), pairing]
    generalize keys a = ks
    induction ks with
    | nil => simp
    | cons k ks ih =>
      rw [List.flatMap_cons, eval_append, V.val_dot, ih, List.map_cons, List.sum_cons]
  · intro k hk
    rw [row_off (a := a) (k := k) (by simpa using hk), V.val_zero, inner_zero_left]

variable {T : ℝ}

theorem integrate (hT : T ∈ Icc (0.598 : ℝ) 0.7) (f g p : Trajectory T)
    (a b : Table) (q : Poly)
    (hg : ∀ k (t : Icc (0 : ℝ) T), coeff k g.val t = (row a k).val Complex.I T t.val)
    (hb : ∀ k (t : Icc (0 : ℝ) T),
      pressure (A f.val p.val) k t = (row b k).val Complex.I T t.val)
    (h : zero (diff q ++ scale (-1) (pairing a b)) = true) :
    2 * (∫ s in (0 : ℝ)..T, jetPair hT f g p s + jetPair hT g f p s) =
      eval q T T - eval q T 0 := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_
    ((continuous_const.mul ((jetPair_continuous hT f g p).add
      (jetPair_continuous hT g f p))).intervalIntegrable _ _)
  intro s hs
  rw [uIcc_of_le (by linarith [hT.1] : 0 ≤ T)] at hs
  refine (eval_diff q T s).congr_deriv ?_
  rw [jetPair_add hT f g p hs, tsum_div_const, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  simp_rw [hg, hb]
  rw [← eval_pairing]
  simpa [eval_append, eval_scale, ← sub_eq_add_neg, sub_eq_zero] using eval_zero h T s

theorem gain (hT : T ∈ Icc (0.598 : ℝ) 0.7) (v : Trajectory T) (a : Table)
    (hv : ∀ k (t : Icc (0 : ℝ) T), coeff k v.val t = (row a k).val Complex.I T t.val) :
    ‖(seed hT).trace v‖ ^ 2 = eval (pairing a a) T 0 / 2 := by
  change ‖readout (heatTime hT false) v.val‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, readout_inner, eval_pairing]
  simp_rw [hv]
  rfl

end
end Navier.Shear.Nonlinear.Fourier.Jet

/-- info: 'Navier.Shear.Nonlinear.Fourier.Jet.integrate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Jet.integrate

/-- info: 'Navier.Shear.Nonlinear.Fourier.Jet.gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Jet.gain
