import Navier.Stokes3Analytic.Dissipation

/-! Real-valued integrated moment bounds for mild solutions.

The `ℝ≥0∞` bounds of `Regularity` and `Dissipation` integrate `moment`, `dissipation` and
`mass`, which equal `ofReal` of `H`, `Q` and `normRho` under summability and `⊤` otherwise. A
finite `lintegral` then gives summability almost everywhere on `(0, δ]`, integrability of the
real moments and the same bounds for their Bochner integrals. -/

namespace Navier.Stokes3Analytic.RealBounds

open Set MeasureTheory Filter Bilinear Mild Local Regularity Dissipation
open scoped ENNReal

/-- If `m = ofReal h` where `P` holds and `m = ⊤` where it fails, with `0 ≤ h` and
`∫⁻ m ≤ ofReal C`, then `P` holds a.e., `h` is integrable and `∫ h ≤ C`. -/
theorem real_of_lintegral {μ : Measure ℝ} {m : ℝ → ℝ≥0∞} {h : ℝ → ℝ} {P : ℝ → Prop} {C : ℝ}
    (meas : AEMeasurable m μ) (bound : ∫⁻ r, m r ∂μ ≤ ENNReal.ofReal C) (hC : 0 ≤ C)
    (top : ∀ r, ¬P r → m r = ∞) (eq : ∀ r, P r → m r = ENNReal.ofReal (h r))
    (nonneg : ∀ r, 0 ≤ h r) :
    (∀ᵐ r ∂μ, P r) ∧ Integrable h μ ∧ ∫ r, h r ∂μ ≤ C := by
  have finite : ∫⁻ r, m r ∂μ ≠ ∞ := (bound.trans_lt ENNReal.ofReal_lt_top).ne
  have lt := ae_lt_top' meas finite
  have holds : ∀ᵐ r ∂μ, P r := lt.mono fun r hr => by
    by_contra hP
    exact (top r hP ▸ hr).ne rfl
  have same : (fun r => (m r).toReal) =ᵐ[μ] h := holds.mono fun r hr => by
    simp only [eq r hr, ENNReal.toReal_ofReal (nonneg r)]
  refine ⟨holds, (integrable_toReal_of_lintegral_ne_top meas finite).congr same, ?_⟩
  rw [← integral_congr_ae same, integral_toReal meas lt]
  exact ENNReal.toReal_le_of_le_ofReal hC bound

theorem mass_eq_top {ρ : ℝ} {L : Lengths} {z : Coeff} (infinite : ¬InX ρ L z) :
    mass ρ L z = ∞ := by
  by_contra finite
  exact infinite ((ENNReal.summable_toReal finite).congr fun l =>
    ENNReal.toReal_ofReal (term_nonneg ρ L z l))

theorem dissipation_eq_top {ρ : ℝ} {L : Lengths} {z : Coeff} (infinite : ¬InQ ρ L z) :
    dissipation ρ L z = ∞ := by
  by_contra finite
  exact infinite ((ENNReal.summable_toReal finite).congr fun l =>
    ENNReal.toReal_ofReal (dissipation_term_nonneg ρ L z l))

/-- A weighted `ℝ≥0∞` sum of coefficients continuous on `[0, δ]` is a.e.-measurable on
`(0, δ]`. -/
theorem aemeasurable_sum {δ : ℝ} {c : ℝ → Coeff} (f : Mode → ℝ)
    (cont : ∀ l, ContinuousOn (fun s => c s l) (Icc 0 δ)) :
    AEMeasurable (fun r => ∑' l, ENNReal.ofReal (f l * ‖c r l‖)) (volume.restrict (Ioc 0 δ)) :=
  AEMeasurable.tsum fun l => ENNReal.measurable_ofReal.comp_aemeasurable
    ((((cont l).norm.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc).const_mul _)

theorem two_J_nonneg (p : Problem) {K0 : ℝ} (initial : normRho p.ρ p.L p.u0 ≤ K0) :
    0 ≤ 2 * J p.nu p.δ * (K0 + p.δ * p.G) :=
  mul_nonneg (mul_nonneg zero_le_two p.J_nonneg)
    (add_nonneg ((normRho_nonneg _ _ _).trans initial) (mul_nonneg p.length.le p.G_nonneg))

theorem two_div_nonneg (p : Problem) {K0 : ℝ} (initial : normRho p.ρ p.L p.u0 ≤ K0) :
    0 ≤ 2 * (K0 + p.δ * p.G) / p.nu :=
  div_nonneg (mul_nonneg zero_le_two
    (add_nonneg ((normRho_nonneg _ _ _).trans initial) (mul_nonneg p.length.le p.G_nonneg)))
    p.viscous.le

/-! ### First moment -/

/-- Real Lemma M2 for any continuous solenoidal mild solution on `[0, δ]`: `InH (u r)` for
a.e. `r` in `(0, δ]`, `H (u r)` integrable there, `∫ H (u r) ≤ 2 J_δ (K0 + δ G)`. -/
theorem H_real_of_solves (p : Problem) {K0 : ℝ} (initial : normRho p.ρ p.L p.u0 ≤ K0)
    {u : ℝ → Coeff} (pu : PathIn p.ρ p.L p.δ u) (su : ∀ s ∈ Icc 0 p.δ, Solenoidal p.L (u s))
    (eu : ∀ t ∈ Icc 0 p.δ, u t = mild p.nu p.L p.u0 p.g u t) :
    (∀ᵐ r ∂volume.restrict (Ioc 0 p.δ), InH p.ρ p.L (u r)) ∧
      IntegrableOn (fun r => H p.ρ p.L (u r)) (Ioc 0 p.δ) ∧
      ∫ r in Ioc 0 p.δ, H p.ρ p.L (u r) ≤ 2 * J p.nu p.δ * (K0 + p.δ * p.G) :=
  real_of_lintegral (aemeasurable_sum _ (PathIn.continuousOn_coeff pu))
    (picard_integrated_H_of_solves p initial pu su eu) (two_J_nonneg p initial)
    (fun _ => moment_eq_top) (fun _ => moment_eq)
    (fun _ => tsum_nonneg (moment_term_nonneg _ _ _))

theorem solves (p : Problem) :
    PathIn p.ρ p.L p.δ p.solution ∧ (∀ s ∈ Icc 0 p.δ, Solenoidal p.L (p.solution s)) ∧
      ∀ t ∈ Icc 0 p.δ, p.solution t = mild p.nu p.L p.u0 p.g p.solution t :=
  ⟨p.solution_spec.1, fun s hs => (p.solution_spec.2 s hs).2.2.1,
    fun t ht => (p.solution_spec.2 t ht).2.2.2.2⟩

/-- `InH (u r)` for a.e. `r` in `(0, δ]`, for the local solution. -/
theorem inH_ae (p : Problem) {K0 : ℝ} (initial : normRho p.ρ p.L p.u0 ≤ K0) :
    ∀ᵐ r ∂volume.restrict (Ioc 0 p.δ), InH p.ρ p.L (p.solution r) :=
  (H_real_of_solves p initial (solves p).1 (solves p).2.1 (solves p).2.2).1

theorem H_integrable (p : Problem) {K0 : ℝ} (initial : normRho p.ρ p.L p.u0 ≤ K0) :
    IntegrableOn (fun r => H p.ρ p.L (p.solution r)) (Ioc 0 p.δ) :=
  (H_real_of_solves p initial (solves p).1 (solves p).2.1 (solves p).2.2).2.1

theorem integral_H_le (p : Problem) {K0 : ℝ} (initial : normRho p.ρ p.L p.u0 ≤ K0) :
    ∫ r in Ioc 0 p.δ, H p.ρ p.L (p.solution r) ≤ 2 * J p.nu p.δ * (K0 + p.δ * p.G) :=
  (H_real_of_solves p initial (solves p).1 (solves p).2.1 (solves p).2.2).2.2

/-! ### Second moment -/

/-- Real dissipation bound for any continuous solenoidal mild solution on `[0, δ]`: `InQ (u r)`
a.e. on `(0, δ]`, `Q (u r)` integrable there, `∫ Q (u r) ≤ 2 (K0 + δ G) / ν`. -/
theorem Q_real_of_solves (p : Problem) {K0 : ℝ} (initial : normRho p.ρ p.L p.u0 ≤ K0)
    {u : ℝ → Coeff} (pu : PathIn p.ρ p.L p.δ u) (su : ∀ s ∈ Icc 0 p.δ, Solenoidal p.L (u s))
    (eu : ∀ t ∈ Icc 0 p.δ, u t = mild p.nu p.L p.u0 p.g u t) :
    (∀ᵐ r ∂volume.restrict (Ioc 0 p.δ), InQ p.ρ p.L (u r)) ∧
      IntegrableOn (fun r => Q p.ρ p.L (u r)) (Ioc 0 p.δ) ∧
      ∫ r in Ioc 0 p.δ, Q p.ρ p.L (u r) ≤ 2 * (K0 + p.δ * p.G) / p.nu :=
  real_of_lintegral (aemeasurable_sum _ (PathIn.continuousOn_coeff pu))
    (dissipation_integrated_of_solves p initial pu su eu).2 (two_div_nonneg p initial)
    (fun _ => dissipation_eq_top) (fun _ => dissipation_eq)
    (fun _ => tsum_nonneg (dissipation_term_nonneg _ _ _))

theorem inQ_ae (p : Problem) {K0 : ℝ} (initial : normRho p.ρ p.L p.u0 ≤ K0) :
    ∀ᵐ r ∂volume.restrict (Ioc 0 p.δ), InQ p.ρ p.L (p.solution r) :=
  (Q_real_of_solves p initial (solves p).1 (solves p).2.1 (solves p).2.2).1

theorem Q_integrable (p : Problem) {K0 : ℝ} (initial : normRho p.ρ p.L p.u0 ≤ K0) :
    IntegrableOn (fun r => Q p.ρ p.L (p.solution r)) (Ioc 0 p.δ) :=
  (Q_real_of_solves p initial (solves p).1 (solves p).2.1 (solves p).2.2).2.1

theorem integral_Q_le (p : Problem) {K0 : ℝ} (initial : normRho p.ρ p.L p.u0 ≤ K0) :
    ∫ r in Ioc 0 p.δ, Q p.ρ p.L (p.solution r) ≤ 2 * (K0 + p.δ * p.G) / p.nu :=
  (Q_real_of_solves p initial (solves p).1 (solves p).2.1 (solves p).2.2).2.2

/-! ### The bilinear term -/

/-- For the local solution, `B (u r) (u r)` is in `X_ρ` a.e. on `(0, δ]`, its weighted norm is
integrable there and `∫ ‖B (u, u)‖_ρ ≤ M · 2 J_δ (K0 + δ G)`. -/
theorem bilinear_real (p : Problem) {K0 : ℝ} (initial : normRho p.ρ p.L p.u0 ≤ K0) :
    (∀ᵐ r ∂volume.restrict (Ioc 0 p.δ),
        InX p.ρ p.L (B p.L (p.solution r) (p.solution r))) ∧
      IntegrableOn (fun r => normRho p.ρ p.L (B p.L (p.solution r) (p.solution r)))
        (Ioc 0 p.δ) ∧
      ∫ r in Ioc 0 p.δ, normRho p.ρ p.L (B p.L (p.solution r) (p.solution r)) ≤
        p.M * (2 * J p.nu p.δ * (K0 + p.δ * p.G)) := by
  refine real_of_lintegral
    (aemeasurable_sum _ (p.coeffs_admissible (p.contracting.fixedPoint p.next)).continuousOn_B)
    ?_ (mul_nonneg p.M_nonneg (two_J_nonneg p initial)) (fun _ => mass_eq_top)
    (fun _ => mass_eq) (fun _ => normRho_nonneg _ _ _)
  rw [ENNReal.ofReal_mul p.M_nonneg]
  exact (picard_integrated_H p initial).2.2

theorem bilinear_integrable (p : Problem) {K0 : ℝ} (initial : normRho p.ρ p.L p.u0 ≤ K0) :
    IntegrableOn (fun r => normRho p.ρ p.L (B p.L (p.solution r) (p.solution r)))
      (Ioc 0 p.δ) :=
  (bilinear_real p initial).2.1

theorem integral_bilinear_le (p : Problem) {K0 : ℝ} (initial : normRho p.ρ p.L p.u0 ≤ K0) :
    ∫ r in Ioc 0 p.δ, normRho p.ρ p.L (B p.L (p.solution r) (p.solution r)) ≤
      p.M * (2 * J p.nu p.δ * (K0 + p.δ * p.G)) :=
  (bilinear_real p initial).2.2

/-! ### The fixture -/

/-- The fixture problem (`ν = 1/20`, `δ = 1/500`, `M = 2`, `G = 453/250`). -/
noncomputable def fixture {ρ : ℝ} {L : Lengths} {u0 : Coeff} {g : ℝ → Coeff}
    (radius : 0 ≤ ρ) (finite : InX ρ L u0) (real : IsReal u0) (mean : MeanZero u0)
    (solenoidal : Solenoidal L u0) (initial : normRho ρ L u0 ≤ 1)
    (source : ForcingPath ρ L (1/500) (453/250) g) : Problem :=
  ⟨1/20, ρ, 1/500, 2, 453/250, L, u0, g, by norm_num, radius, by norm_num,
    finite, real, mean, solenoidal, source, by
      obtain ⟨small, -, -, -, -, -⟩ := fixture_constants
      norm_num
      linarith, by
      obtain ⟨small, -, -, -, -, -⟩ := fixture_constants
      linarith⟩

theorem fixture_H_constant :
    2 * J (1/20) (1/500) * (1 + 1/500 * (453/250)) ≤ 2/5 * (125453/125000) := by
  obtain ⟨small, -, -, -, -, -⟩ := fixture_constants
  linarith

theorem fixture_Q_constant : 2 * (1 + 1/500 * (453/250)) / (1/20 : ℝ) = 40 * (125453/125000) := by
  norm_num

/-- Real fixture bounds for any continuous solenoidal mild solution on `[0, 1/500]`:
`∫ H (u) ≤ (2/5)(125453/125000)` and `∫ Q (u) ≤ 40 · 125453/125000`, both integrable. -/
theorem fixture_real_of_solves {ρ : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (radius : 0 ≤ ρ) (finite : InX ρ L u0) (real : IsReal u0) (mean : MeanZero u0)
    (solenoidal : Solenoidal L u0) (initial : normRho ρ L u0 ≤ 1)
    (source : ForcingPath ρ L (1/500) (453/250) g) (pu : PathIn ρ L (1/500) u)
    (su : ∀ s ∈ Icc 0 (1/500 : ℝ), Solenoidal L (u s))
    (eu : ∀ t ∈ Icc 0 (1/500 : ℝ), u t = mild (1/20) L u0 g u t) :
    IntegrableOn (fun r => H ρ L (u r)) (Ioc 0 (1/500)) ∧
      ∫ r in Ioc 0 (1/500), H ρ L (u r) ≤ 2/5 * (125453/125000) ∧
      IntegrableOn (fun r => Q ρ L (u r)) (Ioc 0 (1/500)) ∧
      ∫ r in Ioc 0 (1/500), Q ρ L (u r) ≤ 40 * (125453/125000) := by
  let p := fixture radius finite real mean solenoidal initial source
  obtain ⟨-, iH, bH⟩ := H_real_of_solves p initial pu su eu
  obtain ⟨-, iQ, bQ⟩ := Q_real_of_solves p initial pu su eu
  exact ⟨iH, bH.trans fixture_H_constant, iQ, bQ.trans fixture_Q_constant.le⟩

/-- The fixture's mild solution, with the real bounds of `fixture_real_of_solves`. -/
theorem fixture_real {ρ : ℝ} {L : Lengths} {u0 : Coeff} {g : ℝ → Coeff}
    (radius : 0 ≤ ρ) (finite : InX ρ L u0) (real : IsReal u0) (mean : MeanZero u0)
    (solenoidal : Solenoidal L u0) (initial : normRho ρ L u0 ≤ 1)
    (source : ForcingPath ρ L (1/500) (453/250) g) :
    ∃ u : ℝ → Coeff, PathIn ρ L (1/500) u ∧ (∀ t ∈ Icc 0 (1/500 : ℝ),
      IsReal (u t) ∧ MeanZero (u t) ∧ Solenoidal L (u t) ∧ normRho ρ L (u t) ≤ 2 ∧
        u t = mild (1/20) L u0 g u t) ∧
      IntegrableOn (fun r => H ρ L (u r)) (Ioc 0 (1/500)) ∧
      ∫ r in Ioc 0 (1/500), H ρ L (u r) ≤ 2/5 * (125453/125000) ∧
      IntegrableOn (fun r => Q ρ L (u r)) (Ioc 0 (1/500)) ∧
      ∫ r in Ioc 0 (1/500), Q ρ L (u r) ≤ 40 * (125453/125000) := by
  let p := fixture radius finite real mean solenoidal initial source
  exact ⟨p.solution, p.solution_spec.1, p.solution_spec.2,
    fixture_real_of_solves radius finite real mean solenoidal initial source
      (solves p).1 (solves p).2.1 (solves p).2.2⟩

end Navier.Stokes3Analytic.RealBounds

/-- info: 'Navier.Stokes3Analytic.RealBounds.real_of_lintegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.RealBounds.real_of_lintegral

/-- info: 'Navier.Stokes3Analytic.RealBounds.mass_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.RealBounds.mass_eq_top

/-- info: 'Navier.Stokes3Analytic.RealBounds.dissipation_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.RealBounds.dissipation_eq_top

/-- info: 'Navier.Stokes3Analytic.RealBounds.aemeasurable_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.RealBounds.aemeasurable_sum

/-- info: 'Navier.Stokes3Analytic.RealBounds.two_J_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.RealBounds.two_J_nonneg

/-- info: 'Navier.Stokes3Analytic.RealBounds.two_div_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.RealBounds.two_div_nonneg

/-- info: 'Navier.Stokes3Analytic.RealBounds.H_real_of_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.RealBounds.H_real_of_solves

/-- info: 'Navier.Stokes3Analytic.RealBounds.solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.RealBounds.solves

/-- info: 'Navier.Stokes3Analytic.RealBounds.inH_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.RealBounds.inH_ae

/-- info: 'Navier.Stokes3Analytic.RealBounds.H_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.RealBounds.H_integrable

/-- info: 'Navier.Stokes3Analytic.RealBounds.integral_H_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.RealBounds.integral_H_le

/-- info: 'Navier.Stokes3Analytic.RealBounds.Q_real_of_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.RealBounds.Q_real_of_solves

/-- info: 'Navier.Stokes3Analytic.RealBounds.inQ_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.RealBounds.inQ_ae

/-- info: 'Navier.Stokes3Analytic.RealBounds.Q_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.RealBounds.Q_integrable

/-- info: 'Navier.Stokes3Analytic.RealBounds.integral_Q_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.RealBounds.integral_Q_le

/-- info: 'Navier.Stokes3Analytic.RealBounds.bilinear_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.RealBounds.bilinear_real

/-- info: 'Navier.Stokes3Analytic.RealBounds.bilinear_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.RealBounds.bilinear_integrable

/-- info: 'Navier.Stokes3Analytic.RealBounds.integral_bilinear_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.RealBounds.integral_bilinear_le

/-- info: 'Navier.Stokes3Analytic.RealBounds.fixture_H_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.RealBounds.fixture_H_constant

/-- info: 'Navier.Stokes3Analytic.RealBounds.fixture_Q_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.RealBounds.fixture_Q_constant

/-- info: 'Navier.Stokes3Analytic.RealBounds.fixture_real_of_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.RealBounds.fixture_real_of_solves

/-- info: 'Navier.Stokes3Analytic.RealBounds.fixture_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.RealBounds.fixture_real
