import Navier.Semantics.FreeSurfaceCellCertificate

namespace Navier.Semantics.FreeSurfacePhysical

open FreeSurfaceVertical FreeSurfacePolynomial

example : InBox (parametersOfRatios (fun _ => 200) (fun _ => 200)) := by
  apply parametersOfRatios_inBox
  exact ⟨by intro i; norm_num, by intro i; norm_num, by intro i; norm_num⟩

example {p : Parameters} (box : InBox p) (phi : Profile) :
    |p.density *
      (p.depth * (∫ y in (0 : ℝ)..1, value cubicWords y * phi.value y) +
        p.depth⁻¹ * (∫ y in (0 : ℝ)..1,
          FreeSurfacePolynomial.slope cubicWords y * phi.slope y))| ≤
      (24833683095620 / 2 ^ 48) * Real.sqrt (p.viscosity *
        (4 * p.depth⁻¹ * (∫ y in (0 : ℝ)..1, phi.slope y * phi.slope y) +
          (p.depth ^ 3)⁻¹ * (∫ y in (0 : ℝ)..1,
            (phi.second y + p.depth ^ 2 * phi.value y) ^ 2))) := by
  simpa only [mass_integral, energyNorm, form_integral, profile, cubicPhysicalInertiaCap, pow_two]
    using cubic_physical_inertia box phi

example {p : Parameters} (box : InBox p) (phi : Profile) :
    |phi.top - p.viscosity *
      (4 * p.depth⁻¹ * (∫ y in (0 : ℝ)..1,
          FreeSurfacePolynomial.slope quinticWords y * phi.slope y) +
        (p.depth ^ 3)⁻¹ * (∫ y in (0 : ℝ)..1,
          (curvature quinticWords y + p.depth ^ 2 * value quinticWords y) *
            (phi.second y + p.depth ^ 2 * phi.value y)))| ≤
      (2739184879237 / 2 ^ 48) * energyNorm p phi := by
  simpa only [form_integral, profile, quinticPhysicalStaticCap]
    using quintic_physical_static box phi

/-- info: 'Navier.Semantics.FreeSurfacePhysical.parametersOfRatios_inBox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parametersOfRatios_inBox

/-- info: 'Navier.Semantics.FreeSurfacePhysical.value_poincare_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_poincare_sq

/-- info: 'Navier.Semantics.FreeSurfacePhysical.form_coercive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms form_coercive

/-- info: 'Navier.Semantics.FreeSurfacePhysical.form_perturbation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms form_perturbation

/-- info: 'Navier.Semantics.FreeSurfacePhysical.cubic_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubic_moments

/-- info: 'Navier.Semantics.FreeSurfacePhysical.quintic_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quintic_moments

/-- info: 'Navier.Semantics.FreeSurfacePhysical.cubic_physical_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubic_physical_static

/-- info: 'Navier.Semantics.FreeSurfacePhysical.quintic_physical_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quintic_physical_static

/-- info: 'Navier.Semantics.FreeSurfacePhysical.cubic_physical_inertia' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubic_physical_inertia

/-- info: 'Navier.Semantics.FreeSurfacePhysical.quintic_physical_inertia' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quintic_physical_inertia

end Navier.Semantics.FreeSurfacePhysical

namespace Navier.Semantics.FreeSurfaceCellCertificate

open FreeSurfaceVertical FreeSurfacePolynomial FreeSurfacePhysical

example {p : Parameters} (box : InBox p) {q qDot : ℝ} {omission : Profile → ℝ}
    (amplitude : |q| ≤ 5 / 4096) (slew : |qDot| ≤ velocityCap cubicWords)
    (omitted : ∀ phi, |omission phi| ≤ (1 / 1048576) * energyNorm p phi) (phi : Profile) :
    (1 / 32 : ℝ) *
      (q * (phi.top - form p (profile cubicWords) phi) -
        qDot * mass p (profile cubicWords) phi + omission phi) ^ 2 ≤
      (199424442726489 / 2 ^ 80) * form p phi phi := by
  exact cubic_all_test_charge box amplitude slew omitted phi

example {p : Parameters} (box : InBox p) {q qDot : ℝ} {omission : Profile → ℝ}
    (amplitude : |q| ≤ 5 / 4096) (slew : |qDot| ≤ velocityCap quinticWords)
    (omitted : ∀ phi, |omission phi| ≤ (1 / 1048576) * energyNorm p phi) (phi : Profile) :
    (1 / 32 : ℝ) *
      (q * (phi.top - form p (profile quinticWords) phi) -
        qDot * mass p (profile quinticWords) phi + omission phi) ^ 2 ≤
      (138013731186640 / 2 ^ 80) * form p phi phi := by
  exact quintic_all_test_charge box amplitude slew omitted phi

example {p : Parameters} (box : InBox p) {q qDot : PhaseVector}
    {omission : PhaseTest → ℝ}
    (amplitude : ‖q‖ ≤ 5 / 4096) (slew : ‖qDot‖ ≤ velocityCap cubicWords)
    (omitted : ∀ phi, |omission phi| ≤ (1 / 1048576) * phaseEnergyNorm p phi)
    (phi : PhaseTest) :
    (1 / 32 : ℝ) *
      (q 0 * ((phi 0).top - form p (profile cubicWords) (phi 0)) +
        q 1 * ((phi 1).top - form p (profile cubicWords) (phi 1)) -
        (qDot 0 * mass p (profile cubicWords) (phi 0) +
          qDot 1 * mass p (profile cubicWords) (phi 1)) + omission phi) ^ 2 ≤
      (199424442726489 / 2 ^ 80) *
        (form p (phi 0) (phi 0) + form p (phi 1) (phi 1)) := by
  simpa only [step, phaseResidual, phaseForm, Fin.sum_univ_two]
    using cubic_phase_all_test_charge box amplitude slew omitted phi

example {p : Parameters} (box : InBox p) {q qDot : PhaseVector}
    {omission : PhaseTest → ℝ}
    (amplitude : ‖q‖ ≤ 5 / 4096) (slew : ‖qDot‖ ≤ velocityCap quinticWords)
    (omitted : ∀ phi, |omission phi| ≤ (1 / 1048576) * phaseEnergyNorm p phi)
    (phi : PhaseTest) :
    (1 / 32 : ℝ) *
      (q 0 * ((phi 0).top - form p (profile quinticWords) (phi 0)) +
        q 1 * ((phi 1).top - form p (profile quinticWords) (phi 1)) -
        (qDot 0 * mass p (profile quinticWords) (phi 0) +
          qDot 1 * mass p (profile quinticWords) (phi 1)) + omission phi) ^ 2 ≤
      (138013731186640 / 2 ^ 80) *
        (form p (phi 0) (phi 0) + form p (phi 1) (phi 1)) := by
  simpa only [step, phaseResidual, phaseForm, Fin.sum_univ_two]
    using quintic_phase_all_test_charge box amplitude slew omitted phi

/-- info: 'Navier.Semantics.FreeSurfaceCellCertificate.roundingRadius_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms roundingRadius_le

/-- info: 'Navier.Semantics.FreeSurfaceCellCertificate.cubic_all_test_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubic_all_test_charge

/-- info: 'Navier.Semantics.FreeSurfaceCellCertificate.quintic_all_test_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quintic_all_test_charge

/-- info: 'Navier.Semantics.FreeSurfaceCellCertificate.phaseEnergyNorm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phaseEnergyNorm_sq

/-- info: 'Navier.Semantics.FreeSurfaceCellCertificate.cubic_phase_all_test_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubic_phase_all_test_charge

/-- info: 'Navier.Semantics.FreeSurfaceCellCertificate.quintic_phase_all_test_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quintic_phase_all_test_charge

end Navier.Semantics.FreeSurfaceCellCertificate
