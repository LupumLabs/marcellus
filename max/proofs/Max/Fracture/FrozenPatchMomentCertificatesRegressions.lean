import Max.Fracture.FrozenPatchMomentCertificates
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Exact controls for a missing measured-span dual and guarded equality. -/

namespace Max.FrozenPatchMomentCertificates.Controls

open Polynomial
open scoped BigOperators Topology
open Set Filter

set_option autoImplicit false

variable {ι : Type*} [Fintype ι]

/-- The second moment forces every positive weight onto the same zero drive. -/
theorem zero_second_heat {e g : ι → ℝ} (weights : ∀ i, 0 < g i)
    (mass : moment e g 0 = 1) (second : moment e g 2 = 0) :
    (∀ i, e i = 0) ∧ weightedEval e g (heatPolynomial 1 (1/2)) = 1/4 := by
  have zeros := (weightedEval_eq_zero_iff_of_positive (p := (X : ℝ[X]) ^ 2) weights
    (fun i => by simpa using sq_nonneg (e i))).mp (by simpa using second)
  have support (i : ι) : e i = 0 :=
    (sq_eq_zero_iff.mp (by simpa using zeros i))
  have total : ∑ i, g i = 1 := by simpa [moment] using mass
  refine ⟨support, ?_⟩
  simp only [weightedEval_apply, heatPolynomial_at, support]
  norm_num
  rw [← Finset.sum_mul, total, one_mul]

/-- An exact optimum can have no tight majorant in the observed span `1,x²`. -/
theorem no_tight_measured_majorant (b : ℝ) :
    ¬ ∀ x ∈ Icc (-1 : ℝ) 1, (heatPolynomial 1 (1/2)).eval x ≤ 1/4 + b*x^2 := by
  intro assumed
  let slack (x : ℝ) := 1/4 + b*x^2 - (1 - x^2/2)*(1/2+x)^2
  have inside : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have minimum : IsLocalMin slack 0 := by
    change ∀ᶠ x in 𝓝 (0 : ℝ), slack 0 ≤ slack x
    filter_upwards [inside] with x hx
    have nonnegative := sub_nonneg.mpr (assumed x hx)
    norm_num [slack, heatPolynomial_at] at nonnegative ⊢
    exact nonnegative
  have base := hasDerivAt_id (0 : ℝ)
  have derivative : HasDerivAt slack (-1) 0 := by
    have left := (hasDerivAt_const (0 : ℝ) (1/4 : ℝ)).add ((base.pow 2).const_mul b)
    have right₀ := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((base.pow 2).div_const 2)
    have right₁ := ((hasDerivAt_const (0 : ℝ) (1/2 : ℝ)).add base).pow 2
    have result := left.sub (right₀.mul right₁)
    norm_num [slack, pow_succ] at result ⊢
    exact result
  have bad := minimum.hasDerivAt_eq_zero derivative
  norm_num at bad

/-- Positive offsets admit exact majorants even though zero offset does not. -/
theorem approximate_measured_majorant (ε x : ℝ) (positive : 0 < ε) :
    (heatPolynomial 1 (1/2)).eval x ≤ 1/4 + ε + (1 + 1/(4*ε))*x^2 := by
  rw [heatPolynomial_at]
  have factor :
      1/4 + ε + (1 + 1/(4*ε))*x^2 - (1-x^2/2)^1*(1/2+x)^2 =
        (x-2*ε)^2/(4*ε) + (x*(x+1/2))^2/2 := by
    field_simp [positive.ne']
    ring
  have nonnegative : 0 ≤ (x-2*ε)^2/(4*ε) + (x*(x+1/2))^2/2 := by positivity
  exact sub_nonneg.mp (factor ▸ nonnegative)

/-- A strict aggregate guard can exclude equality when the polynomial slack is zero. -/
theorem shifted_strict_guard {e g : ι → ℝ} (weights : ∀ i, 0 ≤ g i) (mass : moment e g 0 = 1)
    (guard : weightedEval e g (heatPolynomial 1 0 + 1) < 2) :
    weightedEval e g (heatPolynomial 1 0) < 1 := by
  let p := heatPolynomial 1 0
  let guards : Unit → UpperGuard := fun _ => ⟨p+1, 2, .openInterval⟩
  let η : Unit → ℝ := fun _ => 1
  have total : weightedEval e g (1 : ℝ[X]) = 1 := by
    simpa [weightedEval_apply,moment] using mass
  have emptySlack : slackPolynomial (-1) p guards η = 0 := by
    simp [slackPolynomial, guards, η]
  have certified := guard_strict_bound (q := -1) (p := p) (guards := guards) (η := η) (measured := -1)
    weights (by simp [total]) (fun _ => zero_le_one)
    (fun _ => guard) (fun _ => by simp [emptySlack]) () zero_lt_one rfl
  have bound : guardBound (-1) guards η = 1 := by norm_num [guardBound, guards, η]
  rw [bound] at certified
  exact certified

private def optionalDrive (i : Fin 2) : ℝ := if i = 0 then 0 else 1
private def optionalWeight (i : Fin 2) : ℝ := if i = 0 then 1 else 0

/-- A zero-weight row can have positive slack at an attained bound. -/
theorem optional_row_contact :
    weightedEval optionalDrive optionalWeight (X ^ 2) = 0 ∧
      0 < ((X : ℝ[X]) ^ 2).eval (optionalDrive 1) := by
  have weights (i : Fin 2) : 0 ≤ optionalWeight i := by
    fin_cases i <;> norm_num [optionalWeight]
  have values (i : Fin 2) : 0 ≤ ((X : ℝ[X]) ^ 2).eval (optionalDrive i) := by
    simpa using sq_nonneg (optionalDrive i)
  refine ⟨(weightedEval_eq_zero_iff weights values).mpr ?_, ?_⟩
  · intro i positive
    fin_cases i
    · norm_num [optionalDrive]
    · norm_num [optionalWeight] at positive
  · norm_num [optionalDrive]

end Max.FrozenPatchMomentCertificates.Controls

/-- info: 'Max.FrozenPatchMomentCertificates.Controls.zero_second_heat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchMomentCertificates.Controls.zero_second_heat

/-- info: 'Max.FrozenPatchMomentCertificates.Controls.no_tight_measured_majorant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchMomentCertificates.Controls.no_tight_measured_majorant

/-- info: 'Max.FrozenPatchMomentCertificates.Controls.shifted_strict_guard' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchMomentCertificates.Controls.shifted_strict_guard
