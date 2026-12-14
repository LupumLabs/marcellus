import Navier.Semantics.FourierTest
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.PSeries

/-! Ordinary smooth periodic functions supply the weighted weak-test contract. -/

namespace Navier.Semantics.FourierBackground

open Set MeasureTheory CyclicTransport
open scoped Topology

noncomputable section

private theorem periodic_iteratedDeriv {f : ℝ → ℂ} {L : ℝ}
    (periodic : Function.Periodic f L) (n : ℕ) : Function.Periodic (iteratedDeriv n f) L := by
  have shifted := congrArg (iteratedDeriv n) periodic.funext
  rw [iteratedDeriv_comp_add_const] at shifted
  exact congrFun shifted

private theorem coefficient_bound {L : ℝ} (length : 0 < L) {f : ℝ → ℂ} {M : ℝ}
    (bounded : ∀ x ∈ Icc 0 L, ‖f x‖ ≤ M) (k : ℤ) :
    ‖fourierCoeffOn length f k‖ ≤ M := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr length)]
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
    (a := 0) (b := L) (f := fun x => fourier (-k) (x : AddCircle (L-0)) • f x) (by
      intro x hx
      rw [uIoc_of_le length.le] at hx
      simpa only [norm_smul, fourier_apply, Circle.norm_coe, one_mul] using bounded x ⟨hx.1.le, hx.2⟩)
  simp only [sub_zero, abs_of_pos length] at bound
  calc
    _ ≤ (1 / L) * (M * L) := mul_le_mul_of_nonneg_left bound (one_div_nonneg.mpr length.le)
    _ = M := by field_simp

private theorem coefficient_derivative {L : ℝ} (length : 0 < L) {f : ℝ → ℂ}
    (periodic : Function.Periodic f L) (smooth : ContDiff ℝ 4 f)
    {j : ℕ} (order : j < 4) {k : ℤ} (mode : k ≠ 0) :
    fourierCoeffOn length (iteratedDeriv j f) k =
      ((L : ℂ) / (2 * Real.pi * Complex.I * k)) * fourierCoeffOn length (iteratedDeriv (j+1) f) k := by
  have derivative (x : ℝ) : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f x) x := by
    rw [iteratedDeriv_succ]
    exact (smooth.differentiable_iteratedDeriv j (by exact_mod_cast order) x).hasDerivAt
  have cont := smooth.continuous_iteratedDeriv (j+1) (by exact_mod_cast Nat.succ_le_of_lt order)
  have endpoint : iteratedDeriv j f L = iteratedDeriv j f 0 := by
    simpa using periodic_iteratedDeriv periodic j 0
  rw [fourierCoeffOn_of_hasDerivAt length mode (fun x _ => derivative x) (cont.intervalIntegrable 0 L), endpoint]
  simp only [sub_self, mul_zero, zero_sub]
  have integer : (k : ℂ) ≠ 0 := by exact_mod_cast mode
  have pi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  simp

private theorem weighted_coefficients_summable {L : ℝ} (length : 0 < L) {f : ℝ → ℂ}
    (periodic : Function.Periodic f L) (smooth : ContDiff ℝ 4 f) :
    Summable (fun k : ℤ => ‖fourierCoeffOn length f k‖ * (k : ℝ)^2) := by
  obtain ⟨M, bounded⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (smooth.continuous_iteratedDeriv 4 le_rfl).continuousOn (s := Icc 0 L)
  have powers : Summable (fun k : ℤ => 1 / (k : ℝ)^2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  apply (powers.mul_left (M * (L / (2 * Real.pi))^4)).of_nonneg_of_le
    (fun k => mul_nonneg (norm_nonneg _) (sq_nonneg _))
  intro k
  by_cases zero : k = 0
  · simp [zero]
  have coefficients : fourierCoeffOn length f k =
      ((L : ℂ) / (2 * Real.pi * Complex.I * k)) ^ 4 * fourierCoeffOn length (iteratedDeriv 4 f) k := by
    have first := coefficient_derivative length periodic smooth (j := 0) (by norm_num) zero
    rw [iteratedDeriv_zero] at first
    rw [first, coefficient_derivative length periodic smooth (j := 1) (by norm_num) zero,
      coefficient_derivative length periodic smooth (j := 2) (by norm_num) zero,
      coefficient_derivative length periodic smooth (j := 3) (by norm_num) zero]
    ring
  have factor : ‖(L : ℂ) / (2 * Real.pi * Complex.I * k)‖ = L / (2 * Real.pi * |(k : ℝ)|) := by
    simp [abs_of_pos length, abs_of_pos Real.pi_pos]
  rw [coefficients, norm_mul, norm_pow, factor]
  have estimate := coefficient_bound length bounded k
  have nonzero : (k : ℝ) ≠ 0 := by exact_mod_cast zero
  calc
    _ ≤ (L / (2 * Real.pi * |(k : ℝ)|)) ^ 4 * M * (k : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left estimate (by positivity)) (sq_nonneg _)
    _ = M * (L / (2 * Real.pi))^4 * (1 / (k : ℝ)^2) := by
      have absolute : |(k : ℝ)| ^ 4 = (k : ℝ)^4 := by
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
      rw [div_pow, mul_pow, absolute]
      field_simp

private theorem summable_of_weighted {a : ℤ → ℂ}
    (weighted : Summable (fun k => ‖a k‖ * (k : ℝ)^2)) : Summable (fun k => ‖a k‖) := by
  have at_zero : Summable (fun k : ℤ => if k = 0 then ‖a 0‖ else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by intro k hk; simp_all)
  apply (at_zero.add weighted).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro k
  by_cases zero : k = 0
  · simp [zero]
  · simp only [if_neg zero, zero_add]
    have integer : (1 : ℤ) ≤ k^2 := by nlinarith [sq_pos_of_ne_zero zero]
    have real : (1 : ℝ) ≤ (k : ℝ)^2 := by exact_mod_cast integer
    nlinarith [norm_nonneg (a k)]

/-- Four continuous derivatives suffice for an absolutely summable second derivative series. -/
theorem exists_test_of_contDiff_periodic {L : ℝ} (length : 0 < L) {f : ℝ → ℝ}
    (periodic : Function.Periodic f L) (smooth : ContDiff ℝ 4 f) :
    ∃ test : Test, test.toProfile.density ⟨L, length⟩ = f := by
  let g : ℝ → ℂ := fun x => (f x : ℂ)
  have gs : ContDiff ℝ 4 g := Complex.ofRealCLM.contDiff.comp smooth
  have gp : Function.Periodic g L := fun x => congrArg Complex.ofReal (periodic x)
  letI : Fact (0 < L) := ⟨length⟩
  let F : C(AddCircle L, ℂ) := ⟨gp.lift, by
    apply continuous_quot_lift
    exact gs.continuous⟩
  have coefficients (k : ℤ) : fourierCoeff F k = fourierCoeffOn length g k := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, fourierCoeffOn_eq_integral]
    simp [F, Function.Periodic.lift_coe]
  have weighted := weighted_coefficients_summable length gp gs
  have summable := summable_of_weighted weighted
  let test : Test := {
    amplitude k := fourierCoeffOn length g (-k)
    summable_norm := summable.comp_injective neg_injective
    summable_second := by
      simpa only [Function.comp_def, Int.cast_neg, neg_sq] using
        weighted.comp_injective (show Function.Injective (fun k : ℤ => -k) from neg_injective) }
  refine ⟨test, funext (fun x => ?_)⟩
  have series := has_pointwise_sum_fourier_series_of_summable
    (show Summable (fourierCoeff F) by
      change Summable (fun k => fourierCoeff F k)
      simpa only [coefficients] using summable.of_norm) (x : AddCircle L)
  have reflected := (Equiv.neg ℤ).hasSum_iff.mpr series
  have real_series := Complex.reCLM.hasSum reflected
  have identity := real_series.tsum_eq
  change (∑' k : ℤ, (fourierCoeff F (-k) * fourier (-k) (x : AddCircle L)).re) = (F (x : AddCircle L)).re at identity
  simp only [coefficients, ← phase_fourier] at identity
  exact identity

end
end Navier.Semantics.FourierBackground

/-- info: 'Navier.Semantics.FourierBackground.exists_test_of_contDiff_periodic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.exists_test_of_contDiff_periodic
