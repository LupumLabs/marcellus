import Navier.Semantics.FreeSurfaceCellCertificate

/-! Time-action certificates for the concrete represented chart core.

The full-test projection contraction is explicit. An omitted physical load acts
on the full test and has an independent temporal L2 envelope. No physical Fourier
carrier or identification with a Bochner dual space is asserted here.
-/

namespace Navier.Semantics.FreeSurfaceTimeCertificate

open MeasureTheory Set FreeSurfaceVertical FreeSurfacePolynomial FreeSurfacePhysical
  FreeSurfaceCellCertificate

noncomputable section

def cellMeasure (start : ℝ) : Measure ℝ := volume.restrict (Icc start (start + step))

instance (start : ℝ) : IsFiniteMeasure (cellMeasure start) := by
  unfold cellMeasure
  infer_instance

theorem cellMeasure_real (start : ℝ) : (cellMeasure start).real univ = step := by
  rw [cellMeasure, measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le]
  · ring
  · have : (0 : ℝ) ≤ step := by norm_num [step]
    linarith

def coreResidual (p : Parameters) (words : Words) (q qDot : PhaseVector) (phi : PhaseTest) : ℝ :=
  phaseResidual p words q qDot (fun _ => 0) phi

def cubicCoreCap : ℝ := cubicPhysicalStaticCap * amplitudeCap +
  cubicPhysicalInertiaCap * velocityCap cubicWords

def quinticCoreCap : ℝ := quinticPhysicalStaticCap * amplitudeCap +
  quinticPhysicalInertiaCap * velocityCap quinticWords

private theorem phase_functional_bound {p : Parameters} {C : ℝ}
    (nonnegative : 0 ≤ C) (functional : Profile → ℝ)
    (bound : ∀ phi, |functional phi| ≤ C * energyNorm p phi)
    (q : PhaseVector) (phi : PhaseTest) :
    |∑ i, q i * functional (phi i)| ≤ ‖q‖ * (C * phaseEnergyNorm p phi) := by
  let values : PhaseVector := WithLp.toLp 2 (fun i => functional (phi i))
  let energies : PhaseVector := WithLp.toLp 2 (fun i => energyNorm p (phi i))
  have squares : ∀ i, functional (phi i) ^ 2 ≤ C ^ 2 * energyNorm p (phi i) ^ 2 := by
    intro i
    have positive : 0 ≤ C * energyNorm p (phi i) :=
      mul_nonneg nonnegative (Real.sqrt_nonneg _)
    simpa only [sq_abs, mul_pow] using
      (sq_le_sq₀ (abs_nonneg (functional (phi i))) positive).2 (bound (phi i))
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
  exact (show |inner ℝ q values| ≤ ‖q‖ * ‖values‖ by
    simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) q values).trans
      (mul_le_mul_of_nonneg_left norm_bound (norm_nonneg q))

private theorem core_bound {p : Parameters} (words : Words) (staticCap inertiaCap : ℝ)
    (static_positive : 0 ≤ staticCap) (inertia_positive : 0 ≤ inertiaCap)
    (static : ∀ phi, |phi.top - form p (profile words) phi| ≤ staticCap * energyNorm p phi)
    (inertia : ∀ phi, |mass p (profile words) phi| ≤ inertiaCap * energyNorm p phi)
    {q qDot : PhaseVector} (amplitude : ‖q‖ ≤ amplitudeCap)
    (slew : ‖qDot‖ ≤ velocityCap words) (phi : PhaseTest) :
    |coreResidual p words q qDot phi| ≤
      (staticCap * amplitudeCap + inertiaCap * velocityCap words) * phaseEnergyNorm p phi := by
  have static_sum := phase_functional_bound static_positive
    (fun v => v.top - form p (profile words) v) static q phi
  have inertia_sum := phase_functional_bound inertia_positive
    (mass p (profile words)) inertia qDot phi
  have static_bound := static_sum.trans (mul_le_mul_of_nonneg_right amplitude
    (mul_nonneg static_positive (norm_nonneg _)))
  have inertia_bound := inertia_sum.trans (mul_le_mul_of_nonneg_right slew
    (mul_nonneg inertia_positive (norm_nonneg _)))
  unfold coreResidual phaseResidual
  rw [add_zero]
  exact (abs_sub _ _).trans ((add_le_add static_bound inertia_bound).trans_eq (by ring))

theorem cubic_core_bound {p : Parameters} (box : InBox p)
    {q qDot : PhaseVector} (amplitude : ‖q‖ ≤ amplitudeCap)
    (slew : ‖qDot‖ ≤ velocityCap cubicWords) (phi : PhaseTest) :
    |coreResidual p cubicWords q qDot phi| ≤ cubicCoreCap * phaseEnergyNorm p phi :=
  core_bound cubicWords cubicPhysicalStaticCap cubicPhysicalInertiaCap
    (by norm_num [cubicPhysicalStaticCap]) (by norm_num [cubicPhysicalInertiaCap])
    (cubic_physical_static box) (cubic_physical_inertia box) amplitude slew phi

theorem quintic_core_bound {p : Parameters} (box : InBox p)
    {q qDot : PhaseVector} (amplitude : ‖q‖ ≤ amplitudeCap)
    (slew : ‖qDot‖ ≤ velocityCap quinticWords) (phi : PhaseTest) :
    |coreResidual p quinticWords q qDot phi| ≤ quinticCoreCap * phaseEnergyNorm p phi :=
  core_bound quinticWords quinticPhysicalStaticCap quinticPhysicalInertiaCap
    (by norm_num [quinticPhysicalStaticCap]) (by norm_num [quinticPhysicalInertiaCap])
    (quintic_physical_static box) (quintic_physical_inertia box) amplitude slew phi

theorem cubicCoreCap_nonneg : 0 ≤ cubicCoreCap := by
  norm_num [cubicCoreCap, cubicPhysicalStaticCap, cubicPhysicalInertiaCap, amplitudeCap,
    velocityCap, sourceSlewCap, kappaCap, cubic_beta, roundingRadiusCap, step, upper]

theorem quinticCoreCap_nonneg : 0 ≤ quinticCoreCap := by
  norm_num [quinticCoreCap, quinticPhysicalStaticCap, quinticPhysicalInertiaCap, amplitudeCap,
    velocityCap, sourceSlewCap, kappaCap, quintic_beta, roundingRadiusCap, step, upper]

theorem cubic_core_charge : step * (cubicCoreCap + omissionCap) ^ 2 ≤
    199424442726489 / 2 ^ 80 := cubic_density_charge

theorem quintic_core_charge : step * (quinticCoreCap + omissionCap) ^ 2 ≤
    138013731186640 / 2 ^ 80 := quintic_density_charge

/-- Gamma acts on the full test, independently of the represented projection. -/
def fullResidual {Test : Type*} (p : Parameters) (words : Words)
    (project : Test → PhaseTest) (q qDot : ℝ → PhaseVector)
    (Gamma : ℝ → Test → ℝ) (t : ℝ) (test : Test) : ℝ :=
  coreResidual p words (q t) (qDot t) (project test) + Gamma t test

/-- A space-time action bound against every measurable, finite-energy varying test. -/
def SquaredActionBound {Test : Type*} (start : ℝ) (energy : Test → ℝ)
    (residual : ℝ → Test → ℝ) (charge : ℝ) : Prop :=
  ∀ test : ℝ → Test,
    MemLp (fun t => energy (test t)) 2 (cellMeasure start) →
    AEStronglyMeasurable (fun t => residual t (test t)) (cellMeasure start) →
    Integrable (fun t => residual t (test t)) (cellMeasure start) ∧
      |∫ t, residual t (test t) ∂cellMeasure start| ^ 2 ≤
        charge * ∫ t, energy (test t) ^ 2 ∂cellMeasure start

private theorem l2_inner {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ t, f t * g t ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t ht hu
  rw [ht, hu]
  change g t * f t = f t * g t
  ring

private theorem l2_norm_sq {μ : Measure ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ t, f t ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, l2_inner]
  simp only [pow_two]

private theorem integral_cauchy {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ t, f t * g t ∂μ| ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  rw [← l2_inner hf hg]
  simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)

private theorem const_l2_norm (start B : ℝ) (positive : 0 ≤ B)
    (hc : MemLp (fun _ : ℝ => B) 2 (cellMeasure start)) :
    ‖hc.toLp (fun _ => B)‖ = B * Real.sqrt step := by
  have square := l2_norm_sq hc
  rw [integral_const, cellMeasure_real, smul_eq_mul] at square
  have root_square := Real.sq_sqrt (show 0 ≤ step by norm_num [step])
  have product_positive := mul_nonneg positive (Real.sqrt_nonneg step)
  nlinarith [norm_nonneg (hc.toLp (fun _ => B))]

private theorem envelope_l2_norm {start : ℝ} {envelope : ℝ → ℝ}
    (hg : MemLp envelope 2 (cellMeasure start))
    (budget : (∫ t, envelope t ^ 2 ∂cellMeasure start) ≤ step * omissionCap ^ 2) :
    ‖hg.toLp envelope‖ ≤ omissionCap * Real.sqrt step := by
  have square := l2_norm_sq hg
  have root_square := Real.sq_sqrt (show 0 ≤ step by norm_num [step])
  have positive : 0 ≤ omissionCap := by norm_num [omissionCap]
  have product_positive := mul_nonneg positive (Real.sqrt_nonneg step)
  nlinarith [norm_nonneg (hg.toLp envelope)]

private theorem sum_envelope_l2_norm {start B : ℝ} (positive : 0 ≤ B)
    {envelope : ℝ → ℝ} (hg : MemLp envelope 2 (cellMeasure start))
    (budget : (∫ t, envelope t ^ 2 ∂cellMeasure start) ≤ step * omissionCap ^ 2) :
    ‖((memLp_const B).add hg).toLp (fun t => B + envelope t)‖ ≤
      (B + omissionCap) * Real.sqrt step := by
  change ‖(memLp_const B).toLp (fun _ : ℝ => B) + hg.toLp envelope‖ ≤ _
  calc
    _ ≤ ‖(memLp_const B).toLp (fun _ : ℝ => B)‖ + ‖hg.toLp envelope‖ := norm_add_le _ _
    _ ≤ B * Real.sqrt step + omissionCap * Real.sqrt step :=
      add_le_add (const_l2_norm start B positive _).le (envelope_l2_norm hg budget)
    _ = _ := by ring

private theorem action_bound_of_envelope {Test : Type*} {start B charge : ℝ}
    (positive : 0 ≤ B) (energy : Test → ℝ) (residual : ℝ → Test → ℝ)
    {envelope : ℝ → ℝ} (hg : MemLp envelope 2 (cellMeasure start))
    (budget : (∫ t, envelope t ^ 2 ∂cellMeasure start) ≤ step * omissionCap ^ 2)
    (majorant : ∀ᵐ t ∂cellMeasure start, ∀ v,
      |residual t v| ≤ (B + envelope t) * energy v)
    (scalar : step * (B + omissionCap) ^ 2 ≤ charge) :
    SquaredActionBound start energy residual charge := by
  intro test hE hR
  let hF : MemLp (fun t => B + envelope t) 2 (cellMeasure start) := (memLp_const B).add hg
  have product_integrable : Integrable
      (fun t => (B + envelope t) * energy (test t)) (cellMeasure start) := hF.integrable_mul hE
  have dominated : ∀ᵐ t ∂cellMeasure start,
      ‖residual t (test t)‖ ≤ (B + envelope t) * energy (test t) := by
    filter_upwards [majorant] with t ht
    simpa only [Real.norm_eq_abs] using ht (test t)
  have integrable : Integrable (fun t => residual t (test t)) (cellMeasure start) :=
    product_integrable.mono' hR dominated
  have action_bound : |∫ t, residual t (test t) ∂cellMeasure start| ≤
      ((B + omissionCap) * Real.sqrt step) * ‖hE.toLp (fun t => energy (test t))‖ := by
    calc
      _ ≤ ∫ t, ‖residual t (test t)‖ ∂cellMeasure start := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun t => residual t (test t))
      _ ≤ ∫ t, (B + envelope t) * energy (test t) ∂cellMeasure start :=
        integral_mono_ae integrable.norm product_integrable dominated
      _ ≤ |∫ t, (B + envelope t) * energy (test t) ∂cellMeasure start| := le_abs_self _
      _ ≤ ‖hF.toLp (fun t => B + envelope t)‖ * ‖hE.toLp (fun t => energy (test t))‖ :=
        integral_cauchy hF hE
      _ ≤ _ := mul_le_mul_of_nonneg_right (sum_envelope_l2_norm positive hg budget) (norm_nonneg _)
  have root_square := Real.sq_sqrt (show 0 ≤ step by norm_num [step])
  have coefficient_nonnegative : 0 ≤ (B + omissionCap) * Real.sqrt step :=
    mul_nonneg (add_nonneg positive (by norm_num [omissionCap])) (Real.sqrt_nonneg _)
  have squared := (sq_le_sq₀ (abs_nonneg (∫ t, residual t (test t) ∂cellMeasure start))
    (mul_nonneg coefficient_nonnegative (norm_nonneg _))).2 action_bound
  have identity : (((B + omissionCap) * Real.sqrt step) *
      ‖hE.toLp (fun t => energy (test t))‖) ^ 2 =
      (step * (B + omissionCap) ^ 2) * ∫ t, energy (test t) ^ 2 ∂cellMeasure start := by
    rw [mul_pow, mul_pow, root_square, l2_norm_sq hE]
    ring
  refine ⟨integrable, squared.trans ?_⟩
  rw [identity]
  exact mul_le_mul_of_nonneg_right scalar
    (integral_nonneg (fun t => sq_nonneg (energy (test t))))

/-- The omission envelope has a cell L2 budget, with no uniform pointwise cap. -/
theorem cubic_time_action_bound {Test : Type*} {p : Parameters} (box : InBox p)
    (start : ℝ) (project : Test → PhaseTest) (energy : Test → ℝ)
    (projection : ∀ v, phaseEnergyNorm p (project v) ≤ energy v)
    (q qDot : ℝ → PhaseVector) (Gamma : ℝ → Test → ℝ) (envelope : ℝ → ℝ)
    (coefficients : ∀ᵐ t ∂cellMeasure start,
      ‖q t‖ ≤ amplitudeCap ∧ ‖qDot t‖ ≤ velocityCap cubicWords)
    (envelope_memLp : MemLp envelope 2 (cellMeasure start))
    (envelope_budget : (∫ t, envelope t ^ 2 ∂cellMeasure start) ≤ step * omissionCap ^ 2)
    (omitted : ∀ᵐ t ∂cellMeasure start, ∀ v, |Gamma t v| ≤ envelope t * energy v) :
    SquaredActionBound start energy (fullResidual p cubicWords project q qDot Gamma)
      (199424442726489 / 2 ^ 80) := by
  apply action_bound_of_envelope cubicCoreCap_nonneg energy _
    envelope_memLp envelope_budget _ cubic_core_charge
  filter_upwards [coefficients, omitted] with t ht hG
  intro v
  calc
    |fullResidual p cubicWords project q qDot Gamma t v| ≤
        |coreResidual p cubicWords (q t) (qDot t) (project v)| + |Gamma t v| := abs_add_le _ _
    _ ≤ cubicCoreCap * phaseEnergyNorm p (project v) + envelope t * energy v :=
      add_le_add (cubic_core_bound box ht.1 ht.2 _) (hG v)
    _ ≤ cubicCoreCap * energy v + envelope t * energy v :=
      add_le_add (mul_le_mul_of_nonneg_left (projection v) cubicCoreCap_nonneg) le_rfl
    _ = _ := by ring

theorem quintic_time_action_bound {Test : Type*} {p : Parameters} (box : InBox p)
    (start : ℝ) (project : Test → PhaseTest) (energy : Test → ℝ)
    (projection : ∀ v, phaseEnergyNorm p (project v) ≤ energy v)
    (q qDot : ℝ → PhaseVector) (Gamma : ℝ → Test → ℝ) (envelope : ℝ → ℝ)
    (coefficients : ∀ᵐ t ∂cellMeasure start,
      ‖q t‖ ≤ amplitudeCap ∧ ‖qDot t‖ ≤ velocityCap quinticWords)
    (envelope_memLp : MemLp envelope 2 (cellMeasure start))
    (envelope_budget : (∫ t, envelope t ^ 2 ∂cellMeasure start) ≤ step * omissionCap ^ 2)
    (omitted : ∀ᵐ t ∂cellMeasure start, ∀ v, |Gamma t v| ≤ envelope t * energy v) :
    SquaredActionBound start energy (fullResidual p quinticWords project q qDot Gamma)
      (138013731186640 / 2 ^ 80) := by
  apply action_bound_of_envelope quinticCoreCap_nonneg energy _
    envelope_memLp envelope_budget _ quintic_core_charge
  filter_upwards [coefficients, omitted] with t ht hG
  intro v
  calc
    |fullResidual p quinticWords project q qDot Gamma t v| ≤
        |coreResidual p quinticWords (q t) (qDot t) (project v)| + |Gamma t v| := abs_add_le _ _
    _ ≤ quinticCoreCap * phaseEnergyNorm p (project v) + envelope t * energy v :=
      add_le_add (quintic_core_bound box ht.1 ht.2 _) (hG v)
    _ ≤ quinticCoreCap * energy v + envelope t * energy v :=
      add_le_add (mul_le_mul_of_nonneg_left (projection v) quinticCoreCap_nonneg) le_rfl
    _ = _ := by ring

/-- Exact-piece operation needs no omitted-load attestation. -/
theorem cubic_exact_piece_time_action_bound {Test : Type*} {p : Parameters} (box : InBox p)
    (start : ℝ) (project : Test → PhaseTest) (energy : Test → ℝ)
    (projection : ∀ v, phaseEnergyNorm p (project v) ≤ energy v)
    (q qDot : ℝ → PhaseVector)
    (coefficients : ∀ᵐ t ∂cellMeasure start,
      ‖q t‖ ≤ amplitudeCap ∧ ‖qDot t‖ ≤ velocityCap cubicWords) :
    SquaredActionBound start energy
      (fun t v => coreResidual p cubicWords (q t) (qDot t) (project v))
      (199424442726489 / 2 ^ 80) := by
  have bound := cubic_time_action_bound box start project energy projection q qDot
    (fun _ _ => 0) (fun _ => 0) coefficients (by simp) (by norm_num [step, omissionCap])
    (Filter.Eventually.of_forall (fun _ v => by simp))
  simpa only [SquaredActionBound, fullResidual, add_zero] using bound

theorem quintic_exact_piece_time_action_bound {Test : Type*} {p : Parameters} (box : InBox p)
    (start : ℝ) (project : Test → PhaseTest) (energy : Test → ℝ)
    (projection : ∀ v, phaseEnergyNorm p (project v) ≤ energy v)
    (q qDot : ℝ → PhaseVector)
    (coefficients : ∀ᵐ t ∂cellMeasure start,
      ‖q t‖ ≤ amplitudeCap ∧ ‖qDot t‖ ≤ velocityCap quinticWords) :
    SquaredActionBound start energy
      (fun t v => coreResidual p quinticWords (q t) (qDot t) (project v))
      (138013731186640 / 2 ^ 80) := by
  have bound := quintic_time_action_bound box start project energy projection q qDot
    (fun _ _ => 0) (fun _ => 0) coefficients (by simp) (by norm_num [step, omissionCap])
    (Filter.Eventually.of_forall (fun _ v => by simp))
  simpa only [SquaredActionBound, fullResidual, add_zero] using bound

end
end Navier.Semantics.FreeSurfaceTimeCertificate
