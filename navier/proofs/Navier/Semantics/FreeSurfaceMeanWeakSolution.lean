import Navier.Semantics.FreeSurfaceMeanForcingAverages
import Navier.Semantics.FreeSurfaceMeanWeakTraceFormula
import Navier.Semantics.FreeSurfaceWeakCompactness

/-! Original weak solutions obtained from the actual averaged implicit histories. -/

namespace Navier.Semantics.FreeSurfaceMeanWeakSolution

open Set Filter MeasureTheory FreeSurfaceMeanState
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceHilbertTimeReconstruction (finish mesh)
open FreeSurfaceHilbertDiscreteHistory (elapsed)
open FreeSurfaceMeanEvolutionHistory FreeSurfaceMeanForcingAverages
open FreeSurfaceMeanWeakEnergy (HasWeakTimeDerivative formPivot)
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private theorem continuousOn_memL2 {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (timeMeasure a b) := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (memLp_const C).mono' (hf.aestronglyMeasurable measurableSet_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact bound t ht

private theorem integral_norm_sq_toLp {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} {f : ℝ → E} (hf : MemLp f 2 μ) :
    (∫ t, ‖f t‖ ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
  let scalar := hf.norm.toLp (fun t => ‖f t‖)
  have scalarNorm : ‖scalar‖ = ‖hf.toLp f‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm]
  calc
    _ = inner ℝ scalar scalar := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf.norm.coeFn_toLp] with t ht
      rw [ht]
      change ‖f t‖ ^ 2 = ‖f t‖ * ‖f t‖
      ring
    _ = ‖hf.toLp f‖ ^ 2 := by rw [real_inner_self_eq_norm_sq, scalarNorm]

/-- The right form values of the actual uniform averaged implicit scheme. -/
def averagedForm (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (initial : H p) (n : ℕ) : ℝ → W p :=
  rightForm p (schedule a b ordered n) (cellAverage p a b ordered f n) initial a

theorem averagedForm_memL2 (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (initial : H p) (n : ℕ) :
    MemLp (averagedForm p a b ordered f initial n) 2 (timeMeasure a b) := by
  have member := FreeSurfaceHilbertTimeReconstruction.rightForm_memL2 (stateInclusion p) (formVelocity p) (coupledForm p) (coupledForm_self p) (shifted p) (schedule a b ordered n)
    (cellAverage p a b ordered f n) initial a
  rwa [uniform_finish] at member

def averagedFormLp (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (initial : H p) (n : ℕ) : Lp (W p) 2 (timeMeasure a b) :=
  (averagedForm_memL2 p a b ordered f initial n).toLp _

def forcingEnergy (p : Point) (a b : ℝ) (f : ℝ → StrongDual ℝ (V p)) : ℝ :=
  ∫ t, ‖f t‖ ^ 2 ∂timeMeasure a b

def historyBound (p : Point) (a b : ℝ) (f : ℝ → StrongDual ℝ (V p)) (initial : H p) : ℝ :=
  ‖initial‖ ^ 2 + forcingEnergy p a b f +
    (b - a) * (‖initial‖ ^ 2 + forcingEnergy p a b f / 2)

theorem averagedForm_bound (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b))
    (initial : H p) (n : ℕ) :
    ‖averagedFormLp p a b ordered f initial n‖ ^ 2 ≤ historyBound p a b f initial := by
  have estimate := FreeSurfaceHilbertTimeReconstruction.rightForm_integral_bound (stateInclusion p) (formVelocity p) (coupledForm p) (coupledForm_self p) (shifted p) (schedule a b ordered n)
    (cellAverage p a b ordered f n) initial a
  rw [uniform_finish] at estimate
  have elapsedEq : elapsed (schedule a b ordered n) (n + 1) le_rfl = b - a := by
    have terminal := uniform_finish a b ordered n
    change a + elapsed (schedule a b ordered n) (n + 1) le_rfl = b at terminal
    linarith
  rw [elapsedEq] at estimate
  have load := loadEnergy_le p a b ordered f hf n
  change loadEnergy p (schedule a b ordered n) (cellAverage p a b ordered f n)
    (n + 1) le_rfl ≤ forcingEnergy p a b f at load
  have monotone := mul_le_mul_of_nonneg_left
    (show ‖initial‖ ^ 2 + loadEnergy p (schedule a b ordered n)
      (cellAverage p a b ordered f n) (n + 1) le_rfl / 2 ≤
      ‖initial‖ ^ 2 + forcingEnergy p a b f / 2 by linarith)
    (sub_pos.mpr ordered).le
  have identity := integral_norm_sq_toLp (averagedForm_memL2 p a b ordered f initial n)
  change (∫ t, ‖averagedForm p a b ordered f initial n t‖ ^ 2 ∂timeMeasure a b) =
    ‖averagedFormLp p a b ordered f initial n‖ ^ 2 at identity
  rw [← identity]
  change (∫ t, ‖averagedForm p a b ordered f initial n t‖ ^ 2 ∂timeMeasure a b) ≤ _ at estimate
  dsimp only [historyBound]
  linarith

/-- Fixed scalar temporal and spatial tests are continuous functionals on the single L2 space. -/
def weightedTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure ℝ) (L : StrongDual ℝ E) (θ : ℝ → ℝ) (hθ : MemLp θ 2 μ) :
    StrongDual ℝ (Lp E 2 μ) :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight L).lpPairing μ 2 2 (hθ.toLp θ)

theorem weightedTest_toLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure ℝ) (L : StrongDual ℝ E) (θ : ℝ → ℝ) (hθ : MemLp θ 2 μ)
    (f : ℝ → E) (hf : MemLp f 2 μ) :
    weightedTest μ L θ hθ (hf.toLp f) = ∫ t, θ t • L (f t) ∂μ := by
  rw [weightedTest, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hθ.coeFn_toLp, hf.coeFn_toLp] with t ht hf'
  simp only [ht, hf', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, smul_apply]

theorem weak_weighted_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure ℝ) (v : ℕ → ℝ → E) (hv : ∀ n, MemLp (v n) 2 μ) (u : Lp E 2 μ)
    (weak : ∀ ℓ : StrongDual ℝ (Lp E 2 μ),
      Tendsto (fun n => ℓ ((hv n).toLp (v n))) atTop (𝓝 (ℓ u)))
    (L : StrongDual ℝ E) (θ : ℝ → ℝ) (hθ : MemLp θ 2 μ) :
    Tendsto (fun n => ∫ t, θ t • L (v n t) ∂μ) atTop
      (𝓝 (∫ t, θ t • L (u t) ∂μ)) := by
  have limit := weak (weightedTest μ L θ hθ)
  have last := weightedTest_toLp μ L θ hθ u (Lp.memLp u)
  rw [Lp.toLp_coeFn] at last
  simpa only [weightedTest_toLp, last] using limit

theorem history_weak_subsequence (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b)) (initial : H p) :
    ∃ (u : Lp (W p) 2 (timeMeasure a b)) (φ : ℕ → ℕ),
      ‖u‖ ≤ Real.sqrt (historyBound p a b f initial) ∧ StrictMono φ ∧
      ∀ ℓ : StrongDual ℝ (Lp (W p) 2 (timeMeasure a b)),
        Tendsto (fun n => ℓ (averagedFormLp p a b ordered f initial (φ n))) atTop (𝓝 (ℓ u)) := by
  have nonnegative : 0 ≤ historyBound p a b f initial :=
    (sq_nonneg _).trans (averagedForm_bound p a b ordered f hf initial 0)
  have bounded (n : ℕ) : ‖averagedFormLp p a b ordered f initial n‖ ≤
      Real.sqrt (historyBound p a b f initial) :=
    (Real.le_sqrt (norm_nonneg _) nonnegative).mpr (averagedForm_bound p a b ordered f hf initial n)
  obtain ⟨u, φ, _, normBound, increasing, weak⟩ :=
    FreeSurfaceWeakCompactness.exists_weak_subsequence
      (averagedFormLp p a b ordered f initial) _ bounded
  exact ⟨u, φ, normBound, increasing, weak⟩

/-- The retained negative interpolation defect is tested before taking its limit. -/
def testDefect (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (initial : H p) (θ : ℝ → ℝ) (n : ℕ) :
    StrongDual ℝ (W p) :=
  ∫ t, deriv θ t • defect p (schedule a b ordered n)
    (cellAverage p a b ordered f n) initial a t ∂timeMeasure a b

theorem testDefect_tendsto (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b))
    (initial : H p) (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ) :
    Tendsto (testDefect p a b ordered f initial θ) atTop (𝓝 0) := by
  have bound (n : ℕ) : ‖testDefect p a b ordered f initial θ n‖ ≤
      ‖stateInclusion p‖ * Real.sqrt (∫ t, ‖deriv θ t‖ ^ 2 ∂timeMeasure a b) *
        Real.sqrt (width a b n / 3 * (‖initial‖ ^ 2 + forcingEnergy p a b f / 2)) := by
    have estimate := test_defect_bound p (schedule a b ordered n)
      (cellAverage p a b ordered f n) initial a θ smooth
    rw [uniform_finish, uniform_mesh] at estimate
    apply estimate.trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (width_pos ordered n).le (by norm_num))
    have load := loadEnergy_le p a b ordered f hf n
    change loadEnergy p (schedule a b ordered n) (cellAverage p a b ordered f n)
      (n + 1) le_rfl ≤ forcingEnergy p a b f at load
    linarith
  apply squeeze_zero_norm bound
  have limit := ((width_tendsto a b).div_const 3).mul_const
    (‖initial‖ ^ 2 + forcingEnergy p a b f / 2)
  have rootLimit := Real.continuous_sqrt.continuousAt.tendsto.comp limit
  simpa only [Function.comp_def, zero_div, zero_mul, Real.sqrt_zero, mul_zero] using
    (tendsto_const_nhds (x := ‖stateInclusion p‖ *
      Real.sqrt (∫ t, ‖deriv θ t‖ ^ 2 ∂timeMeasure a b))).mul rootLimit

private theorem weighted_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} {f : ℝ → E} (hf : MemLp f 2 μ)
    {θ : ℝ → ℝ} (hθ : MemLp θ 2 μ) : Integrable (fun t => θ t • f t) μ :=
  memLp_one_iff_integrable.mp (show MemLp (fun t => θ t • f t) 1 μ from hf.smul hθ)

private theorem weighted_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} {f : ℝ → StrongDual ℝ E} (hf : MemLp f 2 μ)
    {θ : ℝ → ℝ} (hθ : MemLp θ 2 μ) (q : E) :
    (∫ t, θ t • f t ∂μ) q = ∫ t, θ t • f t q ∂μ := by
  rw [ContinuousLinearMap.integral_apply (weighted_integrable hf hθ)]
  rfl

def evolutionRhs (p : Point) (f : ℝ → StrongDual ℝ (V p)) (u : ℝ → W p)
    (t : ℝ) : StrongDual ℝ (W p) := momentumInsert p (f t) - coupledForm p (u t)

theorem evolutionRhs_memL2 (p : Point) {a b : ℝ}
    {f : ℝ → StrongDual ℝ (V p)} {u : ℝ → W p}
    (hf : MemLp f 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b)) :
    MemLp (evolutionRhs p f u) 2 (timeMeasure a b) :=
  ((momentumInsert p).comp_memLp' hf).sub ((coupledForm p).comp_memLp' hu)

theorem averaged_boundary (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (initial : H p) (n : ℕ)
    (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ) (terminal : θ b = 0) :
    (∫ t, deriv θ t • formPivot p (averagedForm p a b ordered f initial n t) ∂timeMeasure a b) -
      (∫ t, θ t • coupledForm p (averagedForm p a b ordered f initial n t) ∂timeMeasure a b) +
      momentumInsert p (∫ t, θ t • averagedLoad p a b ordered f n t ∂timeMeasure a b) =
      -(θ a • pivot p initial) - testDefect p a b ordered f initial θ n := by
  have hθ : MemLp θ 2 (timeMeasure a b) := continuousOn_memL2 smooth.continuous.continuousOn
  have hu := averagedForm_memL2 p a b ordered f initial n
  have hl := averagedLoad_memL2 p a b ordered f n
  have split :
      (∫ t, θ t • stepDual p (schedule a b ordered n)
        (cellAverage p a b ordered f n) initial a t ∂timeMeasure a b) =
      momentumInsert p (∫ t, θ t • averagedLoad p a b ordered f n t ∂timeMeasure a b) -
        (∫ t, θ t • coupledForm p (averagedForm p a b ordered f initial n t) ∂timeMeasure a b) := by
    simp_rw [step_balance, FreeSurfaceMeanWeakEnergy.evolutionRhs, smul_sub]
    have separated := integral_sub (weighted_integrable ((momentumInsert p).comp_memLp' hl) hθ)
      (weighted_integrable ((coupledForm p).comp_memLp' hu) hθ)
    simp only [Function.comp_def] at separated
    change (∫ t, θ t • momentumInsert p (averagedLoad p a b ordered f n t) -
      θ t • coupledForm p (averagedForm p a b ordered f initial n t) ∂timeMeasure a b) = _
    rw [separated]
    congr 1
  have identity := boundary_formula p (schedule a b ordered n)
    (cellAverage p a b ordered f n) initial a θ smooth
  rw [uniform_finish, terminal, zero_smul, zero_sub, split] at identity
  change (∫ t, deriv θ t • formPivot p (averagedForm p a b ordered f initial n t) ∂timeMeasure a b) +
    (momentumInsert p (∫ t, θ t • averagedLoad p a b ordered f n t ∂timeMeasure a b) -
      (∫ t, θ t • coupledForm p (averagedForm p a b ordered f initial n t) ∂timeMeasure a b)) =
    -(θ a • pivot p initial) - testDefect p a b ordered f initial θ n at identity
  calc
    _ = (∫ t, deriv θ t • formPivot p (averagedForm p a b ordered f initial n t) ∂timeMeasure a b) +
        (momentumInsert p (∫ t, θ t • averagedLoad p a b ordered f n t ∂timeMeasure a b) -
          (∫ t, θ t • coupledForm p (averagedForm p a b ordered f initial n t) ∂timeMeasure a b)) := by abel
    _ = _ := identity

theorem weak_limit_boundary (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b)) (initial : H p)
    (u : Lp (W p) 2 (timeMeasure a b)) (φ : ℕ → ℕ) (increasing : StrictMono φ)
    (weak : ∀ ℓ : StrongDual ℝ (Lp (W p) 2 (timeMeasure a b)),
      Tendsto (fun n => ℓ (averagedFormLp p a b ordered f initial (φ n))) atTop (𝓝 (ℓ u)))
    (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ) (terminal : θ b = 0) :
    (∫ t, deriv θ t • formPivot p (u t) ∂timeMeasure a b) +
      (∫ t, θ t • evolutionRhs p f u t ∂timeMeasure a b) = -(θ a • pivot p initial) := by
  let μ := timeMeasure a b
  have hθ : MemLp θ 2 μ := continuousOn_memL2 smooth.continuous.continuousOn
  have hdθ : MemLp (deriv θ) 2 μ :=
    continuousOn_memL2 (smooth.continuous_deriv (by norm_num)).continuousOn
  have hu := Lp.memLp u
  have split : (∫ t, θ t • evolutionRhs p f u t ∂μ) =
      momentumInsert p (∫ t, θ t • f t ∂μ) - (∫ t, θ t • coupledForm p (u t) ∂μ) := by
    simp_rw [evolutionRhs, smul_sub]
    have separated := integral_sub (weighted_integrable ((momentumInsert p).comp_memLp' hf) hθ)
      (weighted_integrable ((coupledForm p).comp_memLp' hu) hθ)
    simp only [Function.comp_def] at separated
    rw [separated]
    congr 1
  change (∫ t, deriv θ t • formPivot p (u t) ∂μ) + (∫ t, θ t • evolutionRhs p f u t ∂μ) = _
  rw [split]
  apply ContinuousLinearMap.ext
  intro q
  let eval : StrongDual ℝ (W p) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ q
  have massLimit := weak_weighted_integral μ
    (fun n => averagedForm p a b ordered f initial (φ n))
    (fun n => averagedForm_memL2 p a b ordered f initial (φ n)) u weak
    (eval.comp (formPivot p)) (deriv θ) hdθ
  have formLimit := weak_weighted_integral μ
    (fun n => averagedForm p a b ordered f initial (φ n))
    (fun n => averagedForm_memL2 p a b ordered f initial (φ n)) u weak
    (eval.comp (coupledForm p)) θ hθ
  have forceLimit := ((eval.comp (momentumInsert p)).continuous.tendsto _).comp
    ((test_consistency p a b ordered f hf θ smooth).comp increasing.tendsto_atTop)
  have defectLimit := (eval.continuous.tendsto 0).comp
    ((testDefect_tendsto p a b ordered f hf initial θ smooth).comp increasing.tendsto_atTop)
  have identities (n : ℕ) := congrArg eval (averaged_boundary p a b ordered f initial (φ n) θ smooth terminal)
  have leftLimit := (massLimit.sub formLimit).add forceLimit
  have rightLimit := (tendsto_const_nhds (x := eval (-(θ a • pivot p initial)))).sub defectLimit
  simp only [Function.comp_def] at leftLimit rightLimit
  have scalarIdentity : (fun n =>
      (∫ t, deriv θ t • (eval.comp (formPivot p)) (averagedForm p a b ordered f initial (φ n) t) ∂μ) -
        (∫ t, θ t • (eval.comp (coupledForm p)) (averagedForm p a b ordered f initial (φ n) t) ∂μ) +
        (eval.comp (momentumInsert p)) (∫ t, θ t • averagedLoad p a b ordered f (φ n) t ∂μ)) =
      fun n => eval (-(θ a • pivot p initial)) - eval (testDefect p a b ordered f initial θ (φ n)) := by
    funext n
    have identity := identities n
    simp only [map_add, map_sub] at identity
    change (∫ t, deriv θ t • formPivot p (averagedForm p a b ordered f initial (φ n) t) ∂μ) q -
      (∫ t, θ t • coupledForm p (averagedForm p a b ordered f initial (φ n) t) ∂μ) q + _ = _ at identity
    have massEval := weighted_apply
      ((formPivot p).comp_memLp' (averagedForm_memL2 p a b ordered f initial (φ n))) hdθ q
    have formEval := weighted_apply
      ((coupledForm p).comp_memLp' (averagedForm_memL2 p a b ordered f initial (φ n))) hθ q
    simp only [Function.comp_def] at massEval formEval
    rw [massEval, formEval] at identity
    exact identity
  rw [scalarIdentity] at leftLimit
  have result := tendsto_nhds_unique leftLimit rightLimit
  simp only [map_zero, sub_zero] at result
  have eval_apply (z : StrongDual ℝ (W p)) : eval z = z q := rfl
  simp only [ContinuousLinearMap.comp_apply, eval_apply] at result
  simp only [add_apply, sub_apply]
  have massEval := weighted_apply ((formPivot p).comp_memLp' hu) hdθ q
  have formEval := weighted_apply ((coupledForm p).comp_memLp' hu) hθ q
  simp only [Function.comp_def] at massEval formEval
  rw [massEval, formEval]
  linarith [result]

/-- The limit retains the original weak equation and the independently derived left boundary. -/
theorem exists_weak_history (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b)) (initial : H p) :
    ∃ u : ℝ → W p, MemLp u 2 (timeMeasure a b) ∧
      MemLp (evolutionRhs p f u) 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b u (evolutionRhs p f u) ∧
      ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → θ b = 0 →
        (∫ t, deriv θ t • formPivot p (u t) ∂timeMeasure a b) +
          (∫ t, θ t • evolutionRhs p f u t ∂timeMeasure a b) = -(θ a • pivot p initial) := by
  obtain ⟨u, φ, _, increasing, weak⟩ := history_weak_subsequence p a b ordered f hf initial
  have boundary := weak_limit_boundary p a b ordered f hf initial u φ increasing weak
  refine ⟨u, Lp.memLp u, evolutionRhs_memL2 p hf (Lp.memLp u), ?_, boundary⟩
  apply (FreeSurfaceMeanWeakEnergy.hasWeakTimeDerivative_iff p a b _ _).mpr
  intro θ smooth _ support
  have atA : θ a = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl a) (support h).1)
  have atB : θ b = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl b) (support h).2)
  have identity := boundary θ (smooth.of_le (by norm_num)) atB
  rw [atA, zero_smul, neg_zero] at identity
  exact eq_neg_of_add_eq_zero_left identity

/-- Arbitrary physical mass data admit a continuous weak solution; no form lift is required. -/
theorem weak_solution_exists_energy (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b)) (initial : H p) :
    ∃ (u : ℝ → W p) (U : ℝ → H p),
      MemLp u 2 (timeMeasure a b) ∧
      MemLp (evolutionRhs p f u) 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b u (evolutionRhs p f u) ∧
      ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧ U a = initial ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖U t‖ ^ 2 - ‖U s‖ ^ 2 =
        2 * ∫ x in s..t, evolutionRhs p f u x (u x)) ∧
      (∀ Z : ℝ → H p, ContinuousOn Z (Icc a b) →
        (Z =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) → EqOn Z U (Icc a b)) := by
  obtain ⟨u, hu, hg, weak, boundary⟩ := exists_weak_history p a b ordered f hf initial
  obtain ⟨U, continuousU, aeU, energy, unique⟩ :=
    FreeSurfaceMeanWeakEnergy.weak_energy_representative p ordered hu hg weak
  have atInitial := FreeSurfaceMeanWeakTraceFormula.initial_trace_of_leftTest_identity p ordered
    hu hg weak U continuousU aeU initial ?_
  · exact ⟨u, U, hu, hg, weak, continuousU, aeU, atInitial, energy, unique⟩
  · simpa only [(FreeSurfaceMeanWeakTraceFormula.leftTest_endpoints ordered).1, one_smul] using
      boundary (FreeSurfaceMeanWeakTraceFormula.leftTest a b)
        ((FreeSurfaceMeanWeakTraceFormula.leftTest_contDiff a b).of_le (by norm_num))
        (FreeSurfaceMeanWeakTraceFormula.leftTest_endpoints ordered).2

theorem weak_solution_exists (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b)) (initial : H p) :
    ∃ (u : ℝ → W p) (U : ℝ → H p), MemLp u 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b u (fun t => momentumInsert p (f t) - coupledForm p (u t)) ∧
      ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧ U a = initial := by
  obtain ⟨u, U, hu, _, weak, continuousU, aeU, atInitial, _⟩ :=
    weak_solution_exists_energy p a b ordered f hf initial
  exact ⟨u, U, hu, weak, continuousU, aeU, atInitial⟩

end

end Navier.Semantics.FreeSurfaceMeanWeakSolution
