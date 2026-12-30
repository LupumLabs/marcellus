import Mathlib

/-! # The crest region of the uniform field pointing down is not convex in the chart u

Certificate 2 of the claim "(U) is false for m = 1" (section 5 of `reports/Convex.txt`, verdict
U-refuted-field of `reports/ConvexCheck.txt`: valid, with the remark that "for all large h" means h
of order 10^3 and more at these three points). It needs nothing from the closed forms of the
report. The first and second derivatives of `fe` written out here by hand are proved in
`FieldDeriv.lean` (the checker's file). Written by the convexity prover of round two (fifteenth
session, `lean/CexField.lean` of `max.6uwah8D8`), recompiled by its checker (`max.7QrDMqtq`);
moved here with a namespace, `#print axioms` dropped (axioms of `cexField` and `cexField_closed`:
propext, Classical.choice, Quot.sound) and long lines wrapped, the statements and the proofs
unchanged.

Sites a = (-1,0), b = (1,0), point x = (ξ, η) with η > 0, u = (u_a, u_b) = (1/r_a, 1/r_b).
In the chart u:  r_a² = u_a⁻², r_b² = u_b⁻², ξ = (r_a² - r_b²)/4, η² = e(u) := r_a² - (ξ + 1)².
The potential of the uniform field pointing down is P = -η = -√e (the limit of h²/|x - (0,-h)| - h).
Since ∂ᵢ∂ⱼ √e = (2 e eᵢⱼ - eᵢ eⱼ) / (4 e^{3/2}), the Hessian of P in the chart u is negative
definite iff the matrix  M = 2 e · Hess e - ∇e ∇eᵀ  is positive definite, i.e. iff M₁₁ > 0 and
det M > 0.

`cexField` : M is positive definite at u₁ = (7/8, 91/120) and at u₂ = (91/120, 7/8), and det M < 0
at the midpoint (49/60, 49/60).  `cexField_closed` : the same three signs for the closed form
9 η² (1 - ξ²) - 2 r_a² r_b²  of the report (formula (F1) in the limit B = (π/2, π/2, 0)).
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.CexField

/-- ξ in the chart u. -/
noncomputable def fxi (ua ub : ℝ) : ℝ := ((ua ^ 2)⁻¹ - (ub ^ 2)⁻¹) / 4

/-- e = η² in the chart u. -/
noncomputable def fe (ua ub : ℝ) : ℝ := (ua ^ 2)⁻¹ - (fxi ua ub + 1) ^ 2

/-- ∂e/∂u_a = (1 - (ξ+1)/2) · (-2 u_a⁻³). -/
noncomputable def fea (ua ub : ℝ) : ℝ := (1 - (fxi ua ub + 1) / 2) * (-2 * (ua ^ 3)⁻¹)

/-- ∂e/∂u_b = ((ξ+1)/2) · (-2 u_b⁻³). -/
noncomputable def feb (ua ub : ℝ) : ℝ := ((fxi ua ub + 1) / 2) * (-2 * (ub ^ 3)⁻¹)

/-- ∂²e/∂u_a² = -(1/8)(2 u_a⁻³)² + (1 - (ξ+1)/2) · 6 u_a⁻⁴. -/
noncomputable def feaa (ua ub : ℝ) : ℝ :=
  -(1 / 8) * (2 * (ua ^ 3)⁻¹) ^ 2 + (1 - (fxi ua ub + 1) / 2) * (6 * (ua ^ 4)⁻¹)

/-- ∂²e/∂u_a∂u_b = (1/8)(2 u_a⁻³)(2 u_b⁻³). -/
noncomputable def feab (ua ub : ℝ) : ℝ := (1 / 8) * (2 * (ua ^ 3)⁻¹) * (2 * (ub ^ 3)⁻¹)

/-- ∂²e/∂u_b² = -(1/8)(2 u_b⁻³)² + ((ξ+1)/2) · 6 u_b⁻⁴. -/
noncomputable def febb (ua ub : ℝ) : ℝ :=
  -(1 / 8) * (2 * (ub ^ 3)⁻¹) ^ 2 + ((fxi ua ub + 1) / 2) * (6 * (ub ^ 4)⁻¹)

/-- M₁₁ of M = 2 e Hess e - ∇e ∇eᵀ. -/
noncomputable def m11 (ua ub : ℝ) : ℝ := 2 * fe ua ub * feaa ua ub - fea ua ub ^ 2

/-- det M. -/
noncomputable def mdet (ua ub : ℝ) : ℝ :=
  (2 * fe ua ub * feaa ua ub - fea ua ub ^ 2) * (2 * fe ua ub * febb ua ub - feb ua ub ^ 2) -
    (2 * fe ua ub * feab ua ub - fea ua ub * feb ua ub) ^ 2

/-- The closed form of the report: 9 η² (1 - ξ²) - 2 r_a² r_b². -/
noncomputable def gcl (ua ub : ℝ) : ℝ :=
  9 * fe ua ub * (1 - fxi ua ub ^ 2) - 2 * (ua ^ 2)⁻¹ * (ub ^ 2)⁻¹

theorem midField : ((7 : ℝ) / 8 + 91 / 120) / 2 = 49 / 60 := by norm_num

/-- The crest region of P = -η is not convex in the chart u. -/
theorem cexField :
    (0 < fe (7 / 8) (91 / 120) ∧ 0 < m11 (7 / 8) (91 / 120) ∧ 0 < mdet (7 / 8) (91 / 120)) ∧
    (0 < fe (91 / 120) (7 / 8) ∧ 0 < m11 (91 / 120) (7 / 8) ∧ 0 < mdet (91 / 120) (7 / 8)) ∧
    (0 < fe (49 / 60) (49 / 60) ∧ mdet (49 / 60) (49 / 60) < 0) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    norm_num [fe, fxi, fea, feb, feaa, feab, febb, m11, mdet]

/-- The same three signs for the closed form. -/
theorem cexField_closed :
    0 < gcl (7 / 8) (91 / 120) ∧ 0 < gcl (91 / 120) (7 / 8) ∧ gcl (49 / 60) (49 / 60) < 0 ∧
    |fxi (7 / 8) (91 / 120)| < 1 ∧ |fxi (91 / 120) (7 / 8)| < 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [gcl, fe, fxi, abs_lt]

/-- The determinant of M is the closed form up to a positive factor:
det M = 4 e (9 e (1 - ξ²) - 2 r_a² r_b²) (r_a² r_b²)², as an identity of rational functions. -/
theorem mdet_eq (ua ub : ℝ) (ha : ua ≠ 0) (hb : ub ≠ 0) :
    mdet ua ub = 4 * fe ua ub * gcl ua ub * ((ua ^ 2)⁻¹ * (ub ^ 2)⁻¹) ^ 2 := by
  unfold mdet gcl fe fea feb feaa feab febb fxi
  field_simp
  ring

end Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.CexField
