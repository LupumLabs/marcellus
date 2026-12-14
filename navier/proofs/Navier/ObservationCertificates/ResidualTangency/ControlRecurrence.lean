import Navier.ObservationCertificates.ResidualTangency.BakerWustholzControl
import Navier.ObservationCertificates.ScalarRecurrence
import Mathlib.Algebra.BigOperators.Fin

/-! The separately supplied order-four recurrence identifies the worked
closed form from its four initial values. -/

namespace Navier.ObservationCertificates.ResidualTangency.BakerWustholzControl

open ScalarRecurrence

def coefficients : Fin 4 → ℚ := ![-1 / 20, 69 / 200, -99 / 100, 3 / 2]

def initialValues : Fin 4 → ℚ := ![1999 / 1000, 1999 / 2500, 562 / 3125, 124 / 15625]

private noncomputable def complexSource (n : ℕ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) ^ n + ((3 + 4 * Complex.I) / 10) ^ n -
    ((1 / 1000 : ℝ) : ℂ) * ((2 / 5 : ℝ) : ℂ) ^ n

private theorem complexSource_re (n : ℕ) : (complexSource n).re = source n := by
  rw [source_eq_closed_form, complexSource]
  have h : (3 + 4 * Complex.I) / 10 = ((1 / 2 : ℝ) : ℂ) * ((3 + 4 * Complex.I) / 5) := by
    push_cast
    ring
  rw [h, mul_pow]
  simp only [← Complex.ofReal_pow, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem geometric_step (z : ℂ)
    (root : z ^ 4 = (3 / 2) * z ^ 3 - (99 / 100) * z ^ 2 + (69 / 200) * z - 1 / 20)
    (n : ℕ) : z ^ (n + 4) = (3 / 2) * z ^ (n + 3) - (99 / 100) * z ^ (n + 2) +
      (69 / 200) * z ^ (n + 1) - (1 / 20) * z ^ n := by
  simp only [pow_add, pow_one]
  linear_combination z ^ n * root

private theorem complexSource_step (n : ℕ) :
    complexSource (n + 4) = ((3 / 2 : ℝ) : ℂ) * complexSource (n + 3) -
      ((99 / 100 : ℝ) : ℂ) * complexSource (n + 2) +
      ((69 / 200 : ℝ) : ℂ) * complexSource (n + 1) - ((1 / 20 : ℝ) : ℂ) * complexSource n := by
  have real := geometric_step (1 / 2) (by norm_num) n
  have remainder := geometric_step (2 / 5) (by norm_num) n
  have rotation := geometric_step ((3 + 4 * Complex.I) / 10) (by
    apply Complex.ext <;>
      norm_num [Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im,
        Complex.normSq_apply, pow_succ]) n
  unfold complexSource
  push_cast
  linear_combination real + rotation - (1 / 1000 : ℂ) * remainder

private theorem closedForm_recurrence :
    SatisfiesRecurrence (fun i => (coefficients i : ℝ)) 0 source := by
  intro n _
  have h := congrArg Complex.re (complexSource_step n)
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, complexSource_re] at h
  simp [coefficients, Fin.sum_univ_succ]
  linear_combination h

private theorem closedForm_initial (j : Fin 4) : source j = (initialValues j : ℝ) := by
  fin_cases j <;> norm_num [source_eq_closed_form, initialValues, Complex.div_re, Complex.div_im,
    Complex.mul_re, Complex.mul_im, Complex.normSq_apply, pow_succ]

theorem recurrence_eq_closedForm {recurrence : ℕ → ℚ}
    (steps : SatisfiesRecurrence coefficients 0 recurrence)
    (initial : ∀ j : Fin 4, recurrence j = initialValues j) (n : ℕ) :
    (recurrence n : ℝ) = source n := by
  have cast_steps : SatisfiesRecurrence (fun i => (coefficients i : ℝ)) 0
      (fun k => (recurrence k : ℝ)) := by
    intro k hk
    simpa only [Rat.cast_sum, Rat.cast_mul] using congrArg (fun q : ℚ => (q : ℝ)) (steps k hk)
  apply eq_of_common_recurrence cast_steps closedForm_recurrence _ (Nat.zero_le n)
  intro j
  simpa only [Nat.zero_add, initial] using (closedForm_initial j).symm

/-- Discharges the exact rational source's sign once the published
separation is supplied for this rotation and target. -/
theorem recurrence_nonnegative (separation : PublishedSeparation) {recurrence : ℕ → ℚ}
    (steps : SatisfiesRecurrence coefficients 0 recurrence)
    (initial : ∀ j : Fin 4, recurrence j = initialValues j) {n : ℕ} (hn : 0 < n) : 0 ≤ recurrence n := by
  exact_mod_cast (show (0 : ℝ) ≤ recurrence n by
    rw [recurrence_eq_closedForm steps initial n]
    exact nonnegative separation hn)

end Navier.ObservationCertificates.ResidualTangency.BakerWustholzControl

/-- info: 'Navier.ObservationCertificates.ResidualTangency.BakerWustholzControl.recurrence_nonnegative'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.ResidualTangency.BakerWustholzControl.recurrence_nonnegative
