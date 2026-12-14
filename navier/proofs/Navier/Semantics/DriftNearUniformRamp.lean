import Navier.Semantics.DriftNearUniformCoefficientApproximation
import Navier.Semantics.DriftNearUniformSmoothSlab
import Navier.Semantics.DriftNearUniformWeakLimit

/-! The original physical ramp for measurable coefficients in a positive
band, conditional on smooth mixed-boundary solvability. -/

namespace Navier.Semantics.DriftNearUniformRamp

open Set Filter MeasureTheory
open DriftNearUniformCoefficientApproximation (exists_smooth_approximation)
open DriftNearUniformEnergy (prefixMeasure errorEnergy errorGradient mismatch estimate_all_prefixes)
open DriftNearUniformLimit (depthMeasure)
open DriftNearUniformPDE (SmoothConservative SmoothFluxEvolution)
open DriftNearUniformSmoothSlab (of_smooth state_initial_eq_zero forcing_memLp ramp_limit_of_smooth_slabs)
open DriftNearUniformWeakEnergy (WeakSlabSolution relative_energy_of_weak_slabs gradient_error_memLp)
open DriftNearUniformWeakLimit (exists_weak_slab_limit_from_rest)
open DriftShearBound (profileMoment)
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open scoped Topology ENNReal ContDiff

set_option autoImplicit false

noncomputable section

/-- Smooth solvability for each coefficient supplied by the approximation.
The mixed derivative is needed only at positive times and interior depths. -/
def SmoothRampSolvable (h T κ B qEnd : ℝ) : Prop :=
  ∀ L : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry L) →
    (∀ t y, L t y ∈ Icc κ B) →
    ∃ V Vt Vy Vty : ℝ → ℝ → ℝ,
      SmoothConservative h T V Vt Vy L (fun t => qEnd * t / T) ∧
      ContinuousOn (Function.uncurry Vy) (Icc 0 T ×ˢ Icc 0 h) ∧
      (∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h,
        HasDerivWithinAt (fun s => Vy s y) (Vty t y) (Icc 0 T) t) ∧
      (∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, HasDerivAt (Vt t) (Vty t y) y)

private theorem ae_eq_of_squared_difference {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ}
    (integrable : Integrable (fun x => (f x - g x) ^ 2) μ)
    (zero : (∫ x, (f x - g x) ^ 2 ∂μ) = 0) : f =ᵐ[μ] g := by
  have squared := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x - g x)) integrable).1 zero
  filter_upwards [squared] with x hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- The original weak evolution has a unique closed-window L² trace and
spacetime slope for a fixed positive coefficient, forcing and initial state. -/
theorem trace_and_slope_eq {h T κ : ℝ} {depth : 0 ≤ h}
    (horizon : 0 < T) (positive : 0 < κ)
    {U Uy V Vy K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (forcing : MemLp q 2 (timeMeasure 0 T))
    (elliptic : ∀ᵐ p ∂prefixMeasure h T, κ ≤ K p.1 p.2)
    (solution : WeakSlabSolution h T depth U Uy K q)
    (other : WeakSlabSolution h T depth V Vy K q)
    (initial : solution.stateTrace 0 = other.stateTrace 0) :
    EqOn solution.stateTrace other.stateTrace (Icc 0 T) ∧
      Function.uncurry Uy =ᵐ[prefixMeasure h T] Function.uncurry Vy := by
  have atZero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, horizon.le⟩
  have sameInitial : U 0 =ᵐ[depthMeasure h] V 0 := by
    filter_upwards [solution.originalProfile 0 atZero, other.originalProfile 0 atZero] with y a b
    rw [initial] at a
    exact a.symm.trans b
  have relative := relative_energy_of_weak_slabs solution other horizon forcing
  have grad := gradient_error_memLp solution other
  have noMismatch : mismatch K K Vy = 0 := by
    funext p
    simp [mismatch]
  have estimate := estimate_all_prefixes positive sameInitial (fun _ _ => rfl) relative
    solution.coefficient elliptic grad (by rw [noMismatch]; exact MemLp.zero)
  have zeroBound (t : ℝ) (ht : t ∈ Icc 0 T) : errorEnergy h U V t +
      κ * (∫ p, errorGradient Uy Vy p ^ 2 ∂prefixMeasure h t) ≤ 0 := by
    simpa only [noMismatch, Pi.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero, mul_zero]
      using estimate t ht
  have stateEnergyNonneg (t : ℝ) : 0 ≤ errorEnergy h U V t :=
    integral_nonneg fun _ => sq_nonneg _
  have gradEnergyNonneg (t : ℝ) : 0 ≤ ∫ p, errorGradient Uy Vy p ^ 2 ∂prefixMeasure h t :=
    integral_nonneg fun _ => sq_nonneg _
  constructor
  · intro t ht
    have zero : errorEnergy h U V t = 0 := by
      refine le_antisymm ?_ (stateEnergyNonneg t)
      exact (le_add_of_nonneg_right (mul_nonneg positive.le (gradEnergyNonneg t))).trans (zeroBound t ht)
    have equal : U t =ᵐ[depthMeasure h] V t :=
      ae_eq_of_squared_difference (relative.profile_memLp t ht).integrable_sq zero
    exact Lp.ext ((solution.originalProfile t ht).trans (equal.trans (other.originalProfile t ht).symm))
  · have zero : (∫ p, errorGradient Uy Vy p ^ 2 ∂prefixMeasure h T) = 0 := by
      refine le_antisymm ?_ (gradEnergyNonneg T)
      exact nonpos_of_mul_nonpos_right
        ((le_add_of_nonneg_left (stateEnergyNonneg T)).trans (zeroBound T ⟨horizon.le, le_rfl⟩))
        positive
    exact ae_eq_of_squared_difference grad.integrable_sq zero

private theorem profile_initial_zero {h T : ℝ} {depth : 0 ≤ h}
    (horizon : 0 ≤ T) {U Uy K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (solution : WeakSlabSolution h T depth U Uy K q)
    (initial : solution.stateTrace 0 = 0) :
    ∀ᵐ y ∂depthMeasure h, U 0 y = 0 := by
  have rest := (Lp.eq_zero_iff_ae_eq_zero.mp initial)
  filter_upwards [solution.originalProfile 0 ⟨le_rfl, horizon⟩, rest] with y original zero
  exact original.symm.trans zero

/-- Construct the actual weak solution for the original ramp and transfer
the nonnegative profile, surviving mass and moment bounds on the full
physical time window. The weak state trace and slope are unique. -/
theorem exists_ramp_solution_and_bounds {h T k₀ ε qEnd : ℝ} {K : ℝ → ℝ → ℝ}
    (depth : 0 < h) (horizon : 0 < T) (diffusivity : 0 < k₀)
    (epsLower : 0 ≤ ε) (epsUpper : ε < 1) (terminalFlux : 0 ≤ qEnd)
    (measurable : AEMeasurable (Function.uncurry K) (prefixMeasure h T))
    (band : ∀ᵐ p ∂prefixMeasure h T, K p.1 p.2 ∈ Icc ((1 - ε) * k₀) ((1 + ε) * k₀))
    (smoothSolutions : SmoothRampSolvable h T ((1 - ε) * k₀) ((1 + ε) * k₀) qEnd) :
    let cap := qEnd * h ^ 2 / (2 * (1 - ε) * k₀)
    ∃ (U Uy : ℝ → ℝ → ℝ)
      (solution : WeakSlabSolution h T depth.le U Uy K (fun t => qEnd * t / T)),
      solution.stateTrace 0 = 0 ∧
      (∀ t ∈ Icc 0 T, (∀ᵐ y ∂depthMeasure h, 0 ≤ U t y) ∧
        (∫ y in (0 : ℝ)..h, U t y) ≤ cap ∧
        profileMoment h (U t) ≤ (∫ y in (0 : ℝ)..h, U t y) ^ 2 / 2 ∧
        profileMoment h (U t) ≤ cap ^ 2 / 2) ∧
      ∀ {V Vy : ℝ → ℝ → ℝ}
        (other : WeakSlabSolution h T depth.le V Vy K (fun t => qEnd * t / T)),
        other.stateTrace 0 = 0 →
        EqOn solution.stateTrace other.stateTrace (Icc 0 T) ∧
          Function.uncurry Uy =ᵐ[prefixMeasure h T] Function.uncurry Vy := by
  let κ := (1 - ε) * k₀
  let B := (1 + ε) * k₀
  have positive : 0 < κ := mul_pos (sub_pos.mpr epsUpper) diffusivity
  have ordered : κ ≤ B := mul_le_mul_of_nonneg_right (by linarith only [epsLower]) diffusivity.le
  obtain ⟨Kₙ, Kt, smooth, exactBand, timeK, rate, converges⟩ :=
    exists_smooth_approximation positive ordered measurable band
  let solutions (n : ℕ) := smoothSolutions (Kₙ n) (smooth n) (exactBand n)
  choose V Vt Vy Vty conservative slopeContinuous timeUy depthUt using solutions
  have evolution (n : ℕ) : SmoothFluxEvolution h T (Vt n) (Vy n) (Kₙ n) (Kt n) (Vty n) :=
    ⟨fun t _ y _ => (timeK n t y).hasDerivWithinAt, timeUy n, depthUt n⟩
  have approxMeasurable (n : ℕ) :
      AEStronglyMeasurable (Function.uncurry (Kₙ n)) (prefixMeasure h T) :=
    (smooth n).continuous.aestronglyMeasurable
  have bounds (n : ℕ) : ∀ᵐ p ∂prefixMeasure h T, ‖Kₙ n p.1 p.2‖ ≤ B := by
    filter_upwards with p
    have range := exactBand n p.1 p.2
    rw [Real.norm_eq_abs, abs_of_nonneg (positive.le.trans range.1)]
    exact range.2
  have targetBound : MemLp (Function.uncurry K) ∞ (prefixMeasure h T) := by
    refine memLp_top_of_bound measurable.aestronglyMeasurable B ?_
    filter_upwards [band] with p range
    change ‖K p.1 p.2‖ ≤ B
    rw [Real.norm_eq_abs, abs_of_nonneg (positive.le.trans range.1)]
    exact range.2
  let approx (n : ℕ) := of_smooth depth.le horizon.le (conservative n) (slopeContinuous n)
    (memLp_top_of_bound (approxMeasurable n) B (bounds n))
  have initial (n : ℕ) : (approx n).stateTrace 0 = 0 :=
    state_initial_eq_zero depth.le horizon.le (conservative n) (slopeContinuous n) _
  have elliptic (n : ℕ) : ∀ᵐ p ∂prefixMeasure h T, κ ≤ Kₙ n p.1 p.2 :=
    Eventually.of_forall fun p => (exactBand n p.1 p.2).1
  have forcing := forcing_memLp depth.le (conservative 0)
  obtain ⟨U, Uy, solution, rest⟩ := exists_weak_slab_limit_from_rest depth horizon positive
    approx initial forcing targetBound elliptic bounds converges
  have interiorRate (n : ℕ) : ∃ C : ℝ, ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, Kt n t y / Kₙ n t y ≤ C := by
    obtain ⟨C, upper⟩ := rate n
    exact ⟨C, fun t ht y hy => upper t ⟨ht.1.le, ht.2⟩ y (Ioo_subset_Icc_self hy)⟩
  refine ⟨U, Uy, solution, rest, ?_, ?_⟩
  · exact ramp_limit_of_smooth_slabs depth horizon diffusivity epsUpper terminalFlux conservative
      evolution slopeContinuous (fun n t _ y _ => (exactBand n t y).1) interiorRate
      approxMeasurable bounds converges solution (profile_initial_zero horizon.le solution rest)
  · intro V Vy other initially
    exact trace_and_slope_eq horizon positive forcing (band.mono fun _ hp => hp.1) solution other
      (rest.trans initially.symm)

end
end Navier.Semantics.DriftNearUniformRamp

/-- info: 'Navier.Semantics.DriftNearUniformRamp.trace_and_slope_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformRamp.trace_and_slope_eq

/-- info: 'Navier.Semantics.DriftNearUniformRamp.exists_ramp_solution_and_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformRamp.exists_ramp_solution_and_bounds
