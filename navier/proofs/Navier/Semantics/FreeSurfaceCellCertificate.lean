import Navier.Semantics.FreeSurfacePhysical

/-! Concrete vertical residual composition and the frozen cell charge scalars.

The coefficient bounds are independent premises for the actual reconstruction.
This module does not prove the rounded source recurrence or a Fourier-space lift.
-/

namespace Navier.Semantics.FreeSurfaceCellCertificate

open FreeSurfaceVertical FreeSurfacePolynomial FreeSurfacePhysical

noncomputable section

def step : ℝ := 1 / 32
def amplitudeCap : ℝ := 5 / 4096
def sourceSlewCap : ℝ := 1 / 4096
def omissionCap : ℝ := 1 / 1048576
def roundingRadius : ℝ := Real.sqrt 2 / 2 ^ 45
def roundingRadiusCap : ℝ := 14142135623730951 / (10 ^ 16 * 2 ^ 45)
def kappaCap : ℝ := upper ^ 2 + upper

theorem roundingRadius_le : roundingRadius ≤ roundingRadiusCap := by
  have square : (2 : ℝ) ≤ (14142135623730951 / 10 ^ 16 : ℝ) ^ 2 := by norm_num
  have positive : (0 : ℝ) ≤ 14142135623730951 / 10 ^ 16 := by norm_num
  have root : Real.sqrt 2 ≤ 14142135623730951 / 10 ^ 16 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  unfold roundingRadius roundingRadiusCap
  calc
    Real.sqrt 2 / 2 ^ 45 ≤ (14142135623730951 / 10 ^ 16 : ℝ) / 2 ^ 45 :=
      div_le_div_of_nonneg_right root (by norm_num)
    _ = _ := by ring

def velocityCap (words : Words) : ℝ :=
  sourceSlewCap + kappaCap * (beta words : ℝ) * amplitudeCap +
    kappaCap * roundingRadiusCap / step

def density (words : Words) (staticCap inertiaCap : ℝ) : ℝ :=
  staticCap * amplitudeCap + inertiaCap * velocityCap words + omissionCap

def cubicDensity : ℝ := density cubicWords cubicPhysicalStaticCap cubicPhysicalInertiaCap
def quinticDensity : ℝ := density quinticWords quinticPhysicalStaticCap quinticPhysicalInertiaCap

/-- The actual weak residual of a stored profile with scalar phase coefficients. -/
def residual (p : Parameters) (words : Words) (q qDot : ℝ)
    (omission : Profile → ℝ) (phi : Profile) : ℝ :=
  q * (phi.top - form p (profile words) phi) -
    qDot * mass p (profile words) phi + omission phi

private theorem residual_bound {p : Parameters} (words : Words)
    (staticCap inertiaCap : ℝ)
    (static : ∀ phi, |phi.top - form p (profile words) phi| ≤ staticCap * energyNorm p phi)
    (inertia : ∀ phi, |mass p (profile words) phi| ≤ inertiaCap * energyNorm p phi)
    {q qDot : ℝ} {omission : Profile → ℝ}
    (amplitude : |q| ≤ amplitudeCap) (slew : |qDot| ≤ velocityCap words)
    (omitted : ∀ phi, |omission phi| ≤ omissionCap * energyNorm p phi) :
    ∀ phi, |residual p words q qDot omission phi| ≤
      density words staticCap inertiaCap * energyNorm p phi := by
  intro phi
  have amplitude_nonnegative : 0 ≤ amplitudeCap := by norm_num [amplitudeCap]
  have slew_nonnegative : 0 ≤ velocityCap words := (abs_nonneg qDot).trans slew
  unfold residual
  calc
    _ ≤ |q * (phi.top - form p (profile words) phi)| +
        |qDot * mass p (profile words) phi| + |omission phi| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ = |q| * |phi.top - form p (profile words) phi| +
        |qDot| * |mass p (profile words) phi| + |omission phi| := by
      rw [abs_mul, abs_mul]
    _ ≤ amplitudeCap * (staticCap * energyNorm p phi) +
        velocityCap words * (inertiaCap * energyNorm p phi) +
          omissionCap * energyNorm p phi := by
      exact add_le_add
        (add_le_add
          (mul_le_mul amplitude (static phi) (abs_nonneg _) amplitude_nonnegative)
          (mul_le_mul slew (inertia phi) (abs_nonneg _) slew_nonnegative))
        (omitted phi)
    _ = _ := by unfold density; ring

theorem cubic_residual_bound {p : Parameters} (box : InBox p)
    {q qDot : ℝ} {omission : Profile → ℝ}
    (amplitude : |q| ≤ amplitudeCap) (slew : |qDot| ≤ velocityCap cubicWords)
    (omitted : ∀ phi, |omission phi| ≤ omissionCap * energyNorm p phi) :
    ∀ phi, |residual p cubicWords q qDot omission phi| ≤
      cubicDensity * energyNorm p phi :=
  residual_bound cubicWords cubicPhysicalStaticCap cubicPhysicalInertiaCap
    (cubic_physical_static box) (cubic_physical_inertia box) amplitude slew omitted

theorem quintic_residual_bound {p : Parameters} (box : InBox p)
    {q qDot : ℝ} {omission : Profile → ℝ}
    (amplitude : |q| ≤ amplitudeCap) (slew : |qDot| ≤ velocityCap quinticWords)
    (omitted : ∀ phi, |omission phi| ≤ omissionCap * energyNorm p phi) :
    ∀ phi, |residual p quinticWords q qDot omission phi| ≤
      quinticDensity * energyNorm p phi :=
  residual_bound quinticWords quinticPhysicalStaticCap quinticPhysicalInertiaCap
    (quintic_physical_static box) (quintic_physical_inertia box) amplitude slew omitted

theorem cubic_density_charge : step * cubicDensity ^ 2 ≤ 199424442726489 / 2 ^ 80 := by
  norm_num [step, cubicDensity, density, cubicPhysicalStaticCap, cubicPhysicalInertiaCap,
    amplitudeCap, velocityCap, sourceSlewCap, kappaCap, cubic_beta,
    roundingRadiusCap, omissionCap, upper]

theorem quintic_density_charge : step * quinticDensity ^ 2 ≤ 138013731186640 / 2 ^ 80 := by
  norm_num [step, quinticDensity, density, quinticPhysicalStaticCap, quinticPhysicalInertiaCap,
    amplitudeCap, velocityCap, sourceSlewCap, kappaCap, quintic_beta,
    roundingRadiusCap, omissionCap, upper]

private theorem squared_charge {p : Parameters} (box : InBox p)
    (functional : Profile → ℝ) {M charge : ℝ}
    (bound : ∀ phi, |functional phi| ≤ M * energyNorm p phi)
    (scalar : step * M ^ 2 ≤ charge) :
    ∀ phi, step * functional phi ^ 2 ≤ charge * form p phi phi := by
  intro phi
  have squared : functional phi ^ 2 ≤ (M * energyNorm p phi) ^ 2 := by
    have pointwise := bound phi
    have positive : 0 ≤ M * energyNorm p phi := (abs_nonneg _).trans pointwise
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (functional phi)) positive).2 pointwise
  have scaled := mul_le_mul_of_nonneg_left squared (show 0 ≤ step by norm_num [step])
  have charge_scaled := mul_le_mul_of_nonneg_right scalar (form_nonneg box phi)
  have energy := physical_energy_sq box phi
  calc
    step * functional phi ^ 2 ≤ step * (M * energyNorm p phi) ^ 2 := scaled
    _ = (step * M ^ 2) * form p phi phi := by rw [mul_pow, energy]; ring
    _ ≤ charge * form p phi phi := charge_scaled

/-- Pointwise all-test inequality charged at the full cell length. -/
theorem cubic_all_test_charge {p : Parameters} (box : InBox p)
    {q qDot : ℝ} {omission : Profile → ℝ}
    (amplitude : |q| ≤ amplitudeCap) (slew : |qDot| ≤ velocityCap cubicWords)
    (omitted : ∀ phi, |omission phi| ≤ omissionCap * energyNorm p phi) :
    ∀ phi, step * residual p cubicWords q qDot omission phi ^ 2 ≤
      (199424442726489 / 2 ^ 80) * form p phi phi :=
  squared_charge box _ (cubic_residual_bound box amplitude slew omitted) cubic_density_charge

theorem quintic_all_test_charge {p : Parameters} (box : InBox p)
    {q qDot : ℝ} {omission : Profile → ℝ}
    (amplitude : |q| ≤ amplitudeCap) (slew : |qDot| ≤ velocityCap quinticWords)
    (omitted : ∀ phi, |omission phi| ≤ omissionCap * energyNorm p phi) :
    ∀ phi, step * residual p quinticWords q qDot omission phi ^ 2 ≤
      (138013731186640 / 2 ^ 80) * form p phi phi :=
  squared_charge box _ (quintic_residual_bound box amplitude slew omitted) quintic_density_charge

abbrev PhaseVector := EuclideanSpace ℝ (Fin 2)
abbrev PhaseTest := Fin 2 → Profile

def phaseForm (p : Parameters) (phi : PhaseTest) : ℝ :=
  ∑ i, form p (phi i) (phi i)

def phaseEnergyNorm (p : Parameters) (phi : PhaseTest) : ℝ :=
  ‖(WithLp.toLp 2 (fun i => energyNorm p (phi i)) : PhaseVector)‖

theorem phaseEnergyNorm_sq {p : Parameters} (box : InBox p) (phi : PhaseTest) :
    phaseEnergyNorm p phi ^ 2 = phaseForm p phi := by
  unfold phaseEnergyNorm phaseForm
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, physical_energy_sq box]

theorem phaseForm_nonneg {p : Parameters} (box : InBox p) (phi : PhaseTest) :
    0 ≤ phaseForm p phi := by
  rw [← phaseEnergyNorm_sq box phi]
  exact sq_nonneg _

/-- Both phases share one joint omission functional and one Euclidean charge. -/
def phaseResidual (p : Parameters) (words : Words) (q qDot : PhaseVector)
    (omission : PhaseTest → ℝ) (phi : PhaseTest) : ℝ :=
  (∑ i, q i * ((phi i).top - form p (profile words) (phi i))) -
    (∑ i, qDot i * mass p (profile words) (phi i)) + omission phi

private theorem phase_functional_bound {p : Parameters} {C : ℝ}
    (nonnegative : 0 ≤ C) (functional : Profile → ℝ)
    (bound : ∀ phi, |functional phi| ≤ C * energyNorm p phi)
    (q : PhaseVector) (phi : PhaseTest) :
    |∑ i, q i * functional (phi i)| ≤ ‖q‖ * (C * phaseEnergyNorm p phi) := by
  let values : PhaseVector := WithLp.toLp 2 (fun i => functional (phi i))
  let energies : PhaseVector := WithLp.toLp 2 (fun i => energyNorm p (phi i))
  have squares : ∀ i, functional (phi i) ^ 2 ≤ C ^ 2 * energyNorm p (phi i) ^ 2 := by
    intro i
    have h := bound (phi i)
    have positive : 0 ≤ C * energyNorm p (phi i) := mul_nonneg nonnegative (Real.sqrt_nonneg _)
    have sq := (sq_le_sq₀ (abs_nonneg (functional (phi i))) positive).2 h
    simpa only [sq_abs, mul_pow] using sq
  have square : ‖values‖ ^ 2 ≤ C ^ 2 * ‖energies‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simpa only [values, energies, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, mul_add]
      using add_le_add (squares 0) (squares 1)
  have norm_bound : ‖values‖ ≤ C * phaseEnergyNorm p phi := by
    change ‖values‖ ≤ C * ‖energies‖
    have positive := mul_nonneg nonnegative (norm_nonneg energies)
    nlinarith [norm_nonneg values]
  have sum_eq : (∑ i, q i * functional (phi i)) = inner ℝ q values := by
    simp [values, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [sum_eq]
  calc
    |inner ℝ q values| ≤ ‖q‖ * ‖values‖ := by
      simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) q values
    _ ≤ _ := mul_le_mul_of_nonneg_left norm_bound (norm_nonneg q)

private theorem phase_residual_bound {p : Parameters} (words : Words)
    (staticCap inertiaCap : ℝ)
    (static_positive : 0 ≤ staticCap) (inertia_positive : 0 ≤ inertiaCap)
    (static : ∀ phi, |phi.top - form p (profile words) phi| ≤ staticCap * energyNorm p phi)
    (inertia : ∀ phi, |mass p (profile words) phi| ≤ inertiaCap * energyNorm p phi)
    {q qDot : PhaseVector} {omission : PhaseTest → ℝ}
    (amplitude : ‖q‖ ≤ amplitudeCap) (slew : ‖qDot‖ ≤ velocityCap words)
    (omitted : ∀ phi, |omission phi| ≤ omissionCap * phaseEnergyNorm p phi) :
    ∀ phi, |phaseResidual p words q qDot omission phi| ≤
      density words staticCap inertiaCap * phaseEnergyNorm p phi := by
  intro phi
  have static_sum := phase_functional_bound static_positive
    (fun v => v.top - form p (profile words) v) static q phi
  have inertia_sum := phase_functional_bound inertia_positive
    (mass p (profile words)) inertia qDot phi
  have static_bound := static_sum.trans (mul_le_mul_of_nonneg_right amplitude
    (mul_nonneg static_positive (norm_nonneg _)))
  have inertia_bound := inertia_sum.trans (mul_le_mul_of_nonneg_right slew
    (mul_nonneg inertia_positive (norm_nonneg _)))
  unfold phaseResidual
  calc
    _ ≤ |∑ i, q i * ((phi i).top - form p (profile words) (phi i))| +
        |∑ i, qDot i * mass p (profile words) (phi i)| + |omission phi| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ amplitudeCap * (staticCap * phaseEnergyNorm p phi) +
        velocityCap words * (inertiaCap * phaseEnergyNorm p phi) +
          omissionCap * phaseEnergyNorm p phi :=
      add_le_add (add_le_add static_bound inertia_bound) (omitted phi)
    _ = _ := by unfold density; ring

theorem cubic_phase_residual_bound {p : Parameters} (box : InBox p)
    {q qDot : PhaseVector} {omission : PhaseTest → ℝ}
    (amplitude : ‖q‖ ≤ amplitudeCap) (slew : ‖qDot‖ ≤ velocityCap cubicWords)
    (omitted : ∀ phi, |omission phi| ≤ omissionCap * phaseEnergyNorm p phi) :
    ∀ phi, |phaseResidual p cubicWords q qDot omission phi| ≤
      cubicDensity * phaseEnergyNorm p phi :=
  phase_residual_bound cubicWords cubicPhysicalStaticCap cubicPhysicalInertiaCap
    (by norm_num [cubicPhysicalStaticCap]) (by norm_num [cubicPhysicalInertiaCap])
    (cubic_physical_static box) (cubic_physical_inertia box) amplitude slew omitted

theorem quintic_phase_residual_bound {p : Parameters} (box : InBox p)
    {q qDot : PhaseVector} {omission : PhaseTest → ℝ}
    (amplitude : ‖q‖ ≤ amplitudeCap) (slew : ‖qDot‖ ≤ velocityCap quinticWords)
    (omitted : ∀ phi, |omission phi| ≤ omissionCap * phaseEnergyNorm p phi) :
    ∀ phi, |phaseResidual p quinticWords q qDot omission phi| ≤
      quinticDensity * phaseEnergyNorm p phi :=
  phase_residual_bound quinticWords quinticPhysicalStaticCap quinticPhysicalInertiaCap
    (by norm_num [quinticPhysicalStaticCap]) (by norm_num [quinticPhysicalInertiaCap])
    (quintic_physical_static box) (quintic_physical_inertia box) amplitude slew omitted

private theorem phase_squared_charge {p : Parameters} (box : InBox p)
    (functional : PhaseTest → ℝ) {M charge : ℝ}
    (bound : ∀ phi, |functional phi| ≤ M * phaseEnergyNorm p phi)
    (scalar : step * M ^ 2 ≤ charge) :
    ∀ phi, step * functional phi ^ 2 ≤ charge * phaseForm p phi := by
  intro phi
  have pointwise := bound phi
  have positive : 0 ≤ M * phaseEnergyNorm p phi := (abs_nonneg _).trans pointwise
  have squared : functional phi ^ 2 ≤ (M * phaseEnergyNorm p phi) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (functional phi)) positive).2 pointwise
  have scaled := mul_le_mul_of_nonneg_left squared (show 0 ≤ step by norm_num [step])
  have charge_scaled := mul_le_mul_of_nonneg_right scalar (phaseForm_nonneg box phi)
  calc
    step * functional phi ^ 2 ≤ step * (M * phaseEnergyNorm p phi) ^ 2 := scaled
    _ = (step * M ^ 2) * phaseForm p phi := by rw [mul_pow, phaseEnergyNorm_sq box]; ring
    _ ≤ charge * phaseForm p phi := charge_scaled

/-- The same frozen charge bounds both real phases jointly. -/
theorem cubic_phase_all_test_charge {p : Parameters} (box : InBox p)
    {q qDot : PhaseVector} {omission : PhaseTest → ℝ}
    (amplitude : ‖q‖ ≤ amplitudeCap) (slew : ‖qDot‖ ≤ velocityCap cubicWords)
    (omitted : ∀ phi, |omission phi| ≤ omissionCap * phaseEnergyNorm p phi) :
    ∀ phi, step * phaseResidual p cubicWords q qDot omission phi ^ 2 ≤
      (199424442726489 / 2 ^ 80) * phaseForm p phi :=
  phase_squared_charge box _ (cubic_phase_residual_bound box amplitude slew omitted) cubic_density_charge

theorem quintic_phase_all_test_charge {p : Parameters} (box : InBox p)
    {q qDot : PhaseVector} {omission : PhaseTest → ℝ}
    (amplitude : ‖q‖ ≤ amplitudeCap) (slew : ‖qDot‖ ≤ velocityCap quinticWords)
    (omitted : ∀ phi, |omission phi| ≤ omissionCap * phaseEnergyNorm p phi) :
    ∀ phi, step * phaseResidual p quinticWords q qDot omission phi ^ 2 ≤
      (138013731186640 / 2 ^ 80) * phaseForm p phi :=
  phase_squared_charge box _ (quintic_phase_residual_bound box amplitude slew omitted) quintic_density_charge

end
end Navier.Semantics.FreeSurfaceCellCertificate
