import Navier.Semantics.MovingKinetics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Harmonic kinetic closure and its missing-storage obligation, over exact reals. -/

namespace Navier.Semantics.QuasisteadyKinetics

open Finset MovingRadial

noncomputable section

def deficitPolynomial (linear quadratic deficit : ℝ) : ℝ :=
  deficit * (linear + quadratic * deficit)

/-- Rationalized root, including zero quadratic coefficient and zero driving. -/
def deficitRoot (linear quadratic driving : ℝ) : ℝ :=
  2 * driving / (linear + Real.sqrt (linear ^ 2 + 4 * quadratic * driving))

theorem root_nonneg (a c z : ℝ) (ha : 0 < a) (hz : 0 ≤ z) :
    0 ≤ deficitRoot a c z := by
  unfold deficitRoot
  exact div_nonneg (by positivity) (by positivity)

theorem root_equation (a c z : ℝ) (ha : 0 < a) (hc : 0 ≤ c) (hz : 0 ≤ z) :
    deficitPolynomial a c (deficitRoot a c z) = z := by
  have hdis : 0 ≤ a ^ 2 + 4 * c * z := by positivity
  let s := Real.sqrt (a ^ 2 + 4 * c * z)
  have hs : s ^ 2 = a ^ 2 + 4 * c * z := Real.sq_sqrt hdis
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hden : a + s ≠ 0 := by positivity
  change (2 * z / (a + s)) * (a + c * (2 * z / (a + s))) = z
  field_simp
  nlinarith [congrArg (fun x : ℝ => z * x) hs]

theorem polynomial_difference (a c x y : ℝ) :
    deficitPolynomial a c y - deficitPolynomial a c x =
      (y - x) * (a + c * (x + y)) := by
  unfold deficitPolynomial
  ring

theorem polynomial_slope (a c x y : ℝ) (hc : 0 ≤ c) (hx : 0 ≤ x) (hxy : x ≤ y) :
    a * (y - x) ≤ deficitPolynomial a c y - deficitPolynomial a c x := by
  rw [polynomial_difference]
  have : 0 ≤ (y - x) * (c * (x + y)) :=
    mul_nonneg (sub_nonneg.mpr hxy) (mul_nonneg hc (by linarith))
  nlinarith

theorem root_unique (a c z x : ℝ) (ha : 0 < a) (hc : 0 ≤ c) (hz : 0 ≤ z)
    (hx : 0 ≤ x) (equation : deficitPolynomial a c x = z) :
    x = deficitRoot a c z := by
  have hr := root_nonneg a c z ha hz
  have he := root_equation a c z ha hc hz
  rcases le_total x (deficitRoot a c z) with h | h
  · have bound := polynomial_slope a c x (deficitRoot a c z) hc hx h
    nlinarith
  · have bound := polynomial_slope a c (deficitRoot a c z) x hc hr h
    nlinarith

theorem root_le_driving (a c z : ℝ) (ha : 1 ≤ a) (hc : 0 ≤ c) (hz : 0 ≤ z) :
    deficitRoot a c z ≤ z := by
  have ha' : 0 < a := by linarith
  have hr := root_nonneg a c z ha' hz
  have he := root_equation a c z ha' hc hz
  have hquad : 0 ≤ c * deficitRoot a c z ^ 2 := by positivity
  unfold deficitPolynomial at he
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) hr]

/-- A bound on the exact residual yields a root bound; a floating residual alone does not. -/
theorem residual_error (a c z x : ℝ) (ha : 0 < a) (hc : 0 ≤ c) (hz : 0 ≤ z)
    (hx : 0 ≤ x) :
    |x - deficitRoot a c z| ≤ |deficitPolynomial a c x - z| / a := by
  apply (le_div_iff₀ ha).2
  have hr := root_nonneg a c z ha hz
  have he := root_equation a c z ha hc hz
  rcases le_total x (deficitRoot a c z) with h | h
  · have bound := polynomial_slope a c x (deficitRoot a c z) hc hx h
    have hp : deficitPolynomial a c x ≤ z := by nlinarith
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr hp)]
    nlinarith
  · have bound := polynomial_slope a c (deficitRoot a c z) x hc hr h
    have hp : z ≤ deficitPolynomial a c x := by nlinarith
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr hp)]
    nlinarith

def intrinsicDeficit (d epsilon driving : ℝ) : ℝ :=
  deficitRoot (1 + d * (1 - epsilon)) (d * epsilon) driving

theorem intrinsic_deficit_range (d e z : ℝ) (hd : 0 ≤ d)
    (he : e ∈ Set.Ico (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    intrinsicDeficit d e z ∈ Set.Icc (0 : ℝ) z := by
  have ha : 1 ≤ 1 + d * (1 - e) := by
    linarith [mul_nonneg hd (sub_nonneg.mpr (le_of_lt he.2))]
  constructor
  · exact root_nonneg _ _ _ (by linarith) hz.1
  · exact root_le_driving _ _ _ ha (mul_nonneg hd he.1) hz.1

theorem intrinsic_flux_identity (d e z : ℝ) (hd : 0 ≤ d)
    (he : e ∈ Set.Ico (0 : ℝ) 1) (hz : 0 ≤ z) :
    z - intrinsicDeficit d e z =
      d * (1 - e + e * intrinsicDeficit d e z) * intrinsicDeficit d e z := by
  have ha : 0 < 1 + d * (1 - e) := by
    linarith [mul_nonneg hd (sub_nonneg.mpr (le_of_lt he.2))]
  have h := root_equation (1 + d * (1 - e)) (d * e) z ha (mul_nonneg hd he.1) hz
  change deficitPolynomial (1 + d * (1 - e)) (d * e) (intrinsicDeficit d e z) = z at h
  unfold deficitPolynomial at h
  nlinarith

theorem diffusive_deficit_identity (d z : ℝ) (hd : 0 ≤ d) :
    z - z / (1 + d) = d * (z / (1 + d)) := by
  have : 1 + d ≠ 0 := by positivity
  field_simp
  ring

/-- Conserving the Minerva face ledger determines the exterior exchange from retained storage. -/
theorem exterior_storage_obligation {cells : ℕ} (stock₀ stock₁ escaped₀ escaped₁ : ℝ)
    (fluid₀ fluid₁ : Fin cells → ℝ) (transfer : Fin (cells + 1) → ℝ)
    (balance : account stock₁ fluid₁ escaped₁ = advance (account stock₀ fluid₀ escaped₀) transfer) :
    escaped₁ - escaped₀ = (stock₀ - stock₁) - ((∑ i, fluid₁ i) - ∑ i, fluid₀ i) := by
  have ledger := discrete_ledger stock₀ stock₁ escaped₀ escaped₁ fluid₀ fluid₁ transfer balance
  linarith

theorem missing_storage_defect (stock₀ stock₁ fluid₀ fluid₁ escaped : ℝ) :
    stock₁ + fluid₁ + escaped - (stock₀ + fluid₀) =
      (fluid₁ - fluid₀) - ((stock₀ - stock₁) - escaped) := by ring

end

end Navier.Semantics.QuasisteadyKinetics

/-- info: 'Navier.Semantics.QuasisteadyKinetics.root_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.QuasisteadyKinetics.root_nonneg

/-- info: 'Navier.Semantics.QuasisteadyKinetics.root_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.QuasisteadyKinetics.root_equation

/-- info: 'Navier.Semantics.QuasisteadyKinetics.polynomial_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.QuasisteadyKinetics.polynomial_difference

/-- info: 'Navier.Semantics.QuasisteadyKinetics.polynomial_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.QuasisteadyKinetics.polynomial_slope

/-- info: 'Navier.Semantics.QuasisteadyKinetics.root_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.QuasisteadyKinetics.root_unique

/-- info: 'Navier.Semantics.QuasisteadyKinetics.root_le_driving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.QuasisteadyKinetics.root_le_driving

/-- info: 'Navier.Semantics.QuasisteadyKinetics.residual_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.QuasisteadyKinetics.residual_error

/-- info: 'Navier.Semantics.QuasisteadyKinetics.intrinsic_deficit_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.QuasisteadyKinetics.intrinsic_deficit_range

/-- info: 'Navier.Semantics.QuasisteadyKinetics.intrinsic_flux_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.QuasisteadyKinetics.intrinsic_flux_identity

/-- info: 'Navier.Semantics.QuasisteadyKinetics.diffusive_deficit_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.QuasisteadyKinetics.diffusive_deficit_identity

/-- info: 'Navier.Semantics.QuasisteadyKinetics.exterior_storage_obligation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.QuasisteadyKinetics.exterior_storage_obligation

/-- info: 'Navier.Semantics.QuasisteadyKinetics.missing_storage_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.QuasisteadyKinetics.missing_storage_defect
