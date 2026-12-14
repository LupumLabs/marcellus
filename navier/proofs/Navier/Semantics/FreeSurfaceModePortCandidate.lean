import Navier.Semantics.FreeSurfaceModePortStability
import Navier.Semantics.FreeSurfaceModeKineticCandidate

/-! Candidate error under a wave-coherent port.

The actual solution carries the wind feedback on its own state. A candidate
certified against any prescribed load is compared with it: the feedback
evaluated on the candidate, minus what the prescribed load already contains,
is a known normal-load defect and enters the kinetic channel. The error keeps
the port rate. No coupled reference solve is assumed.

A storage port generalises the tube: work that is an exact time derivative of
a state functional is moved into the energy instead of the rate. The reactive
part of the wind response is the instance; any weight `Hs` may be stored and
the remainder `Hc - Hs` is paid at a rate. -/

namespace Navier.Semantics.FreeSurfaceModePortCandidate

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeTraction FreeSurfaceModeKineticTrace FreeSurfaceModeKineticStability
open FreeSurfaceModeKineticCandidate FreeSurfaceModeContinuousKinematics
open FreeSurfaceModePortStability FreeSurfaceModeSharpTrace
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative formPivot)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open scoped Topology ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

noncomputable section

/-! Storage port. -/

/-- The kinetic forcing pairs with the velocity only. -/
theorem mixed_velocity_pairing_bound (p : Point) (k : Frequency) (u : ℝ → W p k)
    (h : ℝ → H p k) (r : ℝ → StrongDual ℝ (V p k)) (t : ℝ) :
    evolutionRhs p k (mixedLoad p k h r) u t (u t) ≤
      ‖r t‖ ^ 2 / 4 + ‖h t‖ * ‖velocity p k (stateInclusion p k (u t))‖ := by
  have residual : r t (formVelocity p k (u t)) ≤ ‖r t‖ * ‖formVelocity p k (u t)‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (r t).le_opNorm _)
  have kinetic : inner ℝ (h t) (inclusion p k (formVelocity p k (u t))) ≤
      ‖h t‖ * ‖velocity p k (stateInclusion p k (u t))‖ := by
    rw [stateInclusion_velocity]
    exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  simp only [evolutionRhs, sub_apply, momentumInsert_apply, mixedLoad, add_apply,
    kineticLoad_apply, coupledForm_self]
  nlinarith [sq_nonneg (‖formVelocity p k (u t)‖ - ‖r t‖ / 2)]

/-- State tube under a load whose work is bounded by a storage decrease plus a
rate on the stored energy `‖U‖ ^ 2 + Φ`. The kinetic forcing pairs with the
velocity, which the stored energy bounds. -/
theorem storage_forcing_state_bound (p : Point) (k : Frequency) {a b κ : ℝ} (ordered : a < b)
    (rate : 0 ≤ κ)
    {u : ℝ → W p k} {h : ℝ → H p k} {r g : ℝ → StrongDual ℝ (V p k)}
    (U : ℝ → X p k) (Φ : ℝ → ℝ)
    (hu : MemLp u 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hr : MemLp r 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k (portLoad p k h r g) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (continuousΦ : ContinuousOn Φ (Icc a b))
    (kinetic : ∀ t ∈ Icc a b, ‖velocity p k (U t)‖ ^ 2 ≤ ‖U t‖ ^ 2 + Φ t)
    (work : ∀ s ∈ Icc a b, ∀ x ∈ Icc a b, s ≤ x →
      2 * ∫ y in s..x, g y (formVelocity p k (u y)) ≤
        Φ s - Φ x + 2 * ∫ y in s..x, κ * (‖U y‖ ^ 2 + Φ y)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      Real.sqrt (‖U t‖ ^ 2 + Φ t) ≤ Real.exp (κ * (t - s)) *
        (Real.sqrt (‖U s‖ ^ 2 + Φ s + (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) +
          ∫ x in s..t, Real.exp (-(κ * (x - s))) * ‖h x‖) := by
  have stored : ∀ t ∈ Icc a b, 0 ≤ ‖U t‖ ^ 2 + Φ t :=
    fun t ht => (sq_nonneg _).trans (kinetic t ht)
  have hf := portLoad_memL2 p k hh hr hg
  have hrhs := FreeSurfaceModeWeakSolution.evolutionRhs_memL2 p k hf hu
  obtain ⟨Q, _, _, energyQ, unique⟩ :=
    FreeSurfaceModeWeakEnergy.weak_energy_representative p k ordered hu hrhs weak
  have same := unique U continuousU aeU
  have energy : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖U t‖ ^ 2 - ‖U s‖ ^ 2 =
        2 * ∫ x in s..t, evolutionRhs p k (portLoad p k h r g) u x (u x) := by
    intro s hs t ht
    simpa only [same hs, same ht] using energyQ s hs t ht
  have actionIntegrable := FreeSurfaceHilbertWeakEnergy.dual_action_integrable
    (timeMeasure a b) u (evolutionRhs p k (portLoad p k h r g) u) hu hrhs
  have portIntegrable : Integrable (fun y => g y (formVelocity p k (u y))) (timeMeasure a b) :=
    FreeSurfaceHilbertWeakEnergy.dual_action_integrable (timeMeasure a b) u
      (fun y => momentumInsert p k (g y)) hu ((momentumInsert p k).comp_memLp' hg)
  have rIntegrable := hr.norm.integrable_sq
  have hIntegrable := hh.norm.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  let N : ℝ → ℝ := fun x => Real.sqrt (‖U x‖ ^ 2 + Φ x)
  have squareN : ∀ x ∈ Icc a b, N x ^ 2 = ‖U x‖ ^ 2 + Φ x :=
    fun x hx => Real.sq_sqrt (stored x hx)
  have velocityBound : ∀ x ∈ Icc a b, ‖velocity p k (U x)‖ ≤ N x :=
    fun x hx => (le_abs_self _).trans (Real.abs_le_sqrt (kinetic x hx))
  have continuousN : ContinuousOn N (Icc a b) :=
    ((continuousU.norm.pow 2).add continuousΦ).sqrt
  intro s hs t ht order
  have sub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hInterval := intervalIntegrable_of_time hIntegrable hs ht
  have rInterval := intervalIntegrable_of_time rIntegrable hs ht
  have nonnegativeR : 0 ≤ ∫ x in s..t, ‖r x‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall order (fun _ => sq_nonneg _)
  have start : 0 ≤ ‖U s‖ ^ 2 + Φ s + (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2 :=
    add_nonneg (stored s hs) (mul_nonneg (by norm_num) nonnegativeR)
  apply scalar_growth_comparison order rate N (fun x => ‖h x‖) (continuousN.mono sub)
    (fun _ => Real.sqrt_nonneg _) (fun _ => norm_nonneg _) hInterval start
  intro x hx
  have inside : x ∈ Icc a b := sub hx
  have small : Icc s x ⊆ Icc a b := Icc_subset_Icc hs.1 inside.2
  have hSmall := intervalIntegrable_of_time hIntegrable hs inside
  have rSmall := intervalIntegrable_of_time rIntegrable hs inside
  have actionSmall := intervalIntegrable_of_time actionIntegrable hs inside
  have portSmall := intervalIntegrable_of_time portIntegrable hs inside
  have continuousSmall : ContinuousOn N (uIcc s x) := by
    rw [uIcc_of_le hx.1]
    exact continuousN.mono small
  have hProduct : IntervalIntegrable (fun y => ‖h y‖ * N y) volume s x :=
    hSmall.mul_continuousOn continuousSmall
  have growth : IntervalIntegrable (fun y => κ * N y ^ 2) volume s x :=
    (continuousOn_const.mul (continuousSmall.pow 2)).intervalIntegrable
  have agree : U =ᵐ[volume.restrict (Icc s x)] fun y => stateInclusion p k (u y) :=
    ae_restrict_of_ae_restrict_of_subset small aeU
  have split : (fun y => evolutionRhs p k (portLoad p k h r g) u y (u y)) =
      fun y => evolutionRhs p k (mixedLoad p k h r) u y (u y) + g y (formVelocity p k (u y)) := by
    funext y
    simp only [evolutionRhs, portLoad, sub_apply, momentumInsert_apply, add_apply]
    ring
  have mixedSmall : IntervalIntegrable
      (fun y => evolutionRhs p k (mixedLoad p k h r) u y (u y)) volume s x := by
    refine (actionSmall.sub portSmall).congr (fun y _ => ?_)
    have pointwise := congrFun split y
    change evolutionRhs p k (portLoad p k h r g) u y (u y) - g y (formVelocity p k (u y)) =
      evolutionRhs p k (mixedLoad p k h r) u y (u y)
    rw [pointwise]
    ring
  have pointwise : (fun y => evolutionRhs p k (mixedLoad p k h r) u y (u y))
      ≤ᵐ[volume.restrict (Icc s x)] fun y => ‖r y‖ ^ 2 / 4 + ‖h y‖ * N y := by
    filter_upwards [agree, ae_restrict_mem measurableSet_Icc] with y hy member
    have bound := mixed_velocity_pairing_bound p k u h r y
    rw [← hy] at bound
    have state := mul_le_mul_of_nonneg_left (velocityBound y (small member)) (norm_nonneg (h y))
    linarith
  have comparison := intervalIntegral.integral_mono_ae_restrict hx.1 mixedSmall
    ((rSmall.div_const 4).add hProduct) pointwise
  rw [intervalIntegral.integral_add (rSmall.div_const 4) hProduct,
    intervalIntegral.integral_div] at comparison
  have residualPrefix := intervalIntegral.integral_mono_interval (a := s) (b := x) (c := s) (d := t)
    le_rfl hx.1 hx.2 (ae_of_all _ (fun _ => sq_nonneg _)) rInterval
  have identity := energy s hs x inside
  rw [split, intervalIntegral.integral_add mixedSmall portSmall] at identity
  have port := work s hs x inside hx.1
  have stored' : (∫ y in s..x, κ * (‖U y‖ ^ 2 + Φ y)) = ∫ y in s..x, κ * N y ^ 2 := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.1] at hy
    simp only [squareN y (small hy)]
  rw [stored'] at port
  have total : (∫ y in s..x, (κ * N y ^ 2 + ‖h y‖ * N y)) =
      (∫ y in s..x, κ * N y ^ 2) + ∫ y in s..x, ‖h y‖ * N y :=
    intervalIntegral.integral_add growth hProduct
  rw [total, squareN x inside]
  linarith

/-! Wind-coupled candidate. -/

private theorem continuous_memL2 {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) (continuous : Continuous f) (a b : ℝ) : MemLp f 2 (timeMeasure a b) := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous.continuousOn
  refine (memLp_const C).mono' (continuous.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact bound t ht

private theorem classical_weak_identity (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    (C dC : ℝ → W p k) (derivative : ∀ t, HasDerivAt C (dC t) t) (continuousDC : Continuous dC) :
    HasWeakTimeDerivative p k a b C (fun t => formPivot p k (dC t)) := by
  apply (FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff p k a b _ _).mpr
  intro theta smooth _ support
  have atA : theta a = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl a) (support h).1)
  have atB : theta b = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl b) (support h).2)
  have continuousC : Continuous C := continuous_iff_continuousAt.mpr fun t => (derivative t).continuousAt
  have first : Continuous (fun t => deriv theta t • formPivot p k (C t)) :=
    (smooth.continuous_deriv (by norm_num)).smul ((formPivot p k).continuous.comp continuousC)
  have second : Continuous (fun t => theta t • formPivot p k (dC t)) :=
    smooth.continuous.smul ((formPivot p k).continuous.comp continuousDC)
  have productDerivative (t : ℝ) : HasDerivAt (fun s => theta s • formPivot p k (C s))
      (deriv theta t • formPivot p k (C t) + theta t • formPivot p k (dC t)) t := by
    have d := ((smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt).smul
      ((formPivot p k).hasFDerivAt.comp_hasDerivAt t (derivative t))
    change HasDerivAt (fun s => theta s • formPivot p k (C s))
      (theta t • formPivot p k (dC t) + deriv theta t • formPivot p k (C t)) t at d
    simpa only [add_comm] using d
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ uIcc a b) => productDerivative t) ((first.add second).intervalIntegrable a b)
  rw [intervalIntegral.integral_add (first.intervalIntegrable a b) (second.intervalIntegrable a b)] at ftc
  simp only [atA, atB, zero_smul, sub_self] at ftc
  apply eq_neg_iff_add_eq_zero.mpr
  change (∫ t in Icc a b, deriv theta t • formPivot p k (C t)) +
    (∫ t in Icc a b, theta t • formPivot p k (dC t)) = 0
  simpa only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ordered.le] using ftc

/-- Kinetic channel of the wind-coupled error: the candidate's kinetic residual
plus the normal-load defect of the feedback. -/
def defectResidual (p : Point) (k : Frequency) (h : ℝ → H p k) (dC : ℝ → W p k)
    (n : ℝ → PhaseVector) : ℝ → H p k :=
  fun t => kineticResidual p k h dC t + normalKineticInsert p k (n t)

theorem defectResidual_norm_le (p : Point) (k : Frequency) {C₀ : ℝ} (positive : 0 < C₀)
    (trace : ∀ v : H p k, ‖normalTrace p k v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2)
    (h : ℝ → H p k) (dC : ℝ → W p k) (n : ℝ → PhaseVector) (t : ℝ) :
    ‖defectResidual p k h dC n t‖ ≤
      ‖kineticResidual p k h dC t‖ + Real.sqrt C₀ * ‖n t‖ :=
  (norm_add_le _ _).trans
    (add_le_add le_rfl (normalKineticInsert_norm_le p k positive trace (n t)))

/-- The error of a candidate against the wind-coupled solution obeys the
wind-coupled equation with the defect in the kinetic channel. `rp` is the
prescribed load the candidate was certified against; `n` is the normal load
by which the true load plus feedback on the candidate exceeds it. -/
theorem wind_candidate_difference (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    (Hc G β : ℝ) {u : ℝ → W p k} {h : ℝ → H p k} {r rp : ℝ → StrongDual ℝ (V p k)}
    {n : ℝ → PhaseVector} (C dC : ℝ → W p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hr : MemLp r 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (portLoad p k h r (fun t => windLoad p k Hc G β (u t))) u))
    (derivative : ∀ t, HasDerivAt C (dC t) t) (continuousDC : Continuous dC)
    (kinematic : ∀ t, formPhysicalHeight p k (dC t) = normalVelocityTrace p k (formVelocity p k (C t)))
    (defect : ∀ t, r t + windLoad p k Hc G β (C t) = rp t + normalLoad p k (n t)) :
    HasWeakTimeDerivative p k a b (u - C)
      (evolutionRhs p k (portLoad p k (defectResidual p k h dC n) (formResidual p k rp C)
        (fun t => windLoad p k Hc G β ((u - C) t))) (u - C)) := by
  have continuousC : Continuous C := continuous_iff_continuousAt.mpr fun t => (derivative t).continuousAt
  have hC := continuous_memL2 C continuousC a b
  have hDC := continuous_memL2 dC continuousDC a b
  have hAcceleration := (candidateAcceleration p k).comp_memLp' hDC
  have hMomentum := (candidateMomentum p k).comp_memLp' hC
  have hCandidate := mixedLoad_memL2 p k hAcceleration hMomentum
  have hWind : MemLp (fun t => windLoad p k Hc G β (u t)) 2 (timeMeasure a b) :=
    (windLoad p k Hc G β).comp_memLp' hu
  have weakC := classical_weak_identity p k ordered C dC derivative continuousDC
  have rhs : (fun t => formPivot p k (dC t)) = evolutionRhs p k (candidateLoad p k C dC) C := by
    funext t
    exact eq_sub_of_add_eq (candidate_balance p k C dC t (kinematic t))
  rw [rhs] at weakC
  have difference := FreeSurfaceModeWeakUniqueness.different_forcing_difference p k a b
    (f := portLoad p k h r (fun t => windLoad p k Hc G β (u t))) (g := candidateLoad p k C dC)
    (portLoad_memL2 p k hh hr hWind) hCandidate hu hC weak weakC
  have loads : portLoad p k h r (fun t => windLoad p k Hc G β (u t)) - candidateLoad p k C dC =
      portLoad p k (defectResidual p k h dC n) (formResidual p k rp C)
        (fun t => windLoad p k Hc G β ((u - C) t)) := by
    funext t
    have shifted := defect t
    simp only [Pi.sub_apply, portLoad, mixedLoad, candidateLoad, defectResidual, kineticResidual,
      formResidual, map_sub, map_add, ← normalLoad_eq_kineticLoad]
    rw [← sub_eq_zero]
    have rearranged : r t = rp t + normalLoad p k (n t) - windLoad p k Hc G β (C t) :=
      eq_sub_of_add_eq shifted
    rw [rearranged]
    abel
  rw [loads] at difference
  exact difference

/-- Wind-coupled error tube of a candidate certified against a prescribed load. -/
theorem wind_candidate_state_bound (p : Point) (k : Frequency) {a b C₀ : ℝ} (ordered : a < b)
    (positive : 0 < C₀) (trace : ∀ v : H p k, ‖normalTrace p k v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2)
    (Hc G β : ℝ) {u : ℝ → W p k} {h : ℝ → H p k} {r rp : ℝ → StrongDual ℝ (V p k)}
    {n : ℝ → PhaseVector} (U : ℝ → X p k) (C dC : ℝ → W p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hr : MemLp r 2 (timeMeasure a b)) (hrp : MemLp rp 2 (timeMeasure a b))
    (hn : MemLp n 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (portLoad p k h r (fun t => windLoad p k Hc G β (u t))) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (derivative : ∀ t, HasDerivAt C (dC t) t) (continuousDC : Continuous dC)
    (kinematic : ∀ t, formPhysicalHeight p k (dC t) = normalVelocityTrace p k (formVelocity p k (C t)))
    (defect : ∀ t, r t + windLoad p k Hc G β (C t) = rp t + normalLoad p k (n t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖U t - stateInclusion p k (C t)‖ ≤ Real.exp (windRate p k C₀ Hc G β * (t - s)) *
        (Real.sqrt (‖U s - stateInclusion p k (C s)‖ ^ 2 +
            (1 / 2 : ℝ) * ∫ x in s..t, ‖formResidual p k rp C x‖ ^ 2) +
          ∫ x in s..t, Real.exp (-(windRate p k C₀ Hc G β * (x - s))) *
            ‖defectResidual p k h dC n x‖) := by
  have continuousC : Continuous C := continuous_iff_continuousAt.mpr fun t => (derivative t).continuousAt
  have hC := continuous_memL2 C continuousC a b
  have hDC := continuous_memL2 dC continuousDC a b
  have hAcceleration := (candidateAcceleration p k).comp_memLp' hDC
  have hMomentum := (candidateMomentum p k).comp_memLp' hC
  have difference := wind_candidate_difference p k ordered Hc G β C dC hu hh hr weak
    derivative continuousDC kinematic defect
  have represents : (fun t => U t - stateInclusion p k (C t)) =ᵐ[timeMeasure a b]
      fun t => stateInclusion p k ((u - C) t) := by
    filter_upwards [aeU] with t ht
    simp only [Pi.sub_apply, map_sub, ht]
  exact wind_state_bound p k ordered positive trace Hc G β
    (fun t => U t - stateInclusion p k (C t)) (hu.sub hC)
    ((hh.sub hAcceleration).add ((normalKineticInsert p k).comp_memLp' hn))
    (hrp.sub hMomentum) difference
    (continuousU.sub ((stateInclusion p k).continuous.comp continuousC).continuousOn) represents

/-! Reactive absorption. The reactive coefficient does work
`-Hc ⟨η, η'⟩ = -(Hc / 2) (‖η‖ ^ 2)'`, an exact derivative. It is stored. -/

/-- Height energy obeys the kinematic identity in square form. -/
theorem physicalHeight_square (p : Point) (k : Frequency) {a b : ℝ}
    {f : ℝ → StrongDual ℝ (V p k)} {u : ℝ → W p k} (U : ℝ → X p k)
    (hf : MemLp f 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k f u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) :
    ∀ s ∈ Icc a b, ∀ x ∈ Icc a b, s ≤ x →
      ‖physicalHeight p k (U x)‖ ^ 2 - ‖physicalHeight p k (U s)‖ ^ 2 =
        2 * ∫ y in s..x,
          inner ℝ (physicalHeight p k (U y)) (normalTrace p k (velocity p k (U y))) := by
  intro s hs x hx order
  let η : ℝ → PhaseVector := fun y => physicalHeight p k (U y)
  let τ : ℝ → PhaseVector := fun y => normalTrace p k (velocity p k (U y))
  have continuousη : ContinuousOn η (Icc a b) :=
    (physicalHeight p k).continuous.comp_continuousOn continuousU
  have continuousτ : ContinuousOn τ (Icc a b) :=
    (normalTrace p k).continuous.comp_continuousOn
      ((velocity p k).continuous.comp_continuousOn continuousU)
  have kinematic := integrated_physicalHeight p k U hf hu weak continuousU aeU
  have sub : Icc s x ⊆ Icc a b := Icc_subset_Icc hs.1 hx.2
  have derivative : ∀ y ∈ Ioo s x,
      HasDerivAt (fun z => ‖η z‖ ^ 2) (2 * inner ℝ (η y) (τ y)) y := by
    intro y hy
    have interior : y ∈ Ioo a b := ⟨hs.1.trans_lt hy.1, hy.2.trans_le hx.2⟩
    have near : Ioo a b ∈ 𝓝 y := isOpen_Ioo.mem_nhds interior
    have atτ : ContinuousAt τ y :=
      continuousτ.continuousAt (Icc_mem_nhds interior.1 interior.2)
    have measurable : StronglyMeasurableAtFilter τ (𝓝 y) volume :=
      (continuousτ.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y interior
    have integrable : IntervalIntegrable τ volume s y := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hy.1.le]
      exact continuousτ.mono (Icc_subset_Icc hs.1 (hy.2.le.trans hx.2))
    have primitive := intervalIntegral.integral_hasDerivAt_right integrable measurable atτ
    have shifted : HasDerivAt (fun z => η s + ∫ w in s..z, τ w) (τ y) y :=
      primitive.const_add (η s)
    have same : η =ᶠ[𝓝 y] fun z => η s + ∫ w in s..z, τ w := by
      filter_upwards [near] with z hz
      have identity := kinematic s hs z (Ioo_subset_Icc_self hz)
      exact eq_add_of_sub_eq' identity
    exact (shifted.congr_of_eventuallyEq same).norm_sq
  have continuousSquare : ContinuousOn (fun z => ‖η z‖ ^ 2) (Icc s x) :=
    (continuousη.mono sub).norm.pow 2
  have integrable : IntervalIntegrable (fun y => 2 * inner ℝ (η y) (τ y)) volume s x :=
    (continuousOn_const.mul ((continuousη.mono sub).inner (continuousτ.mono sub))).intervalIntegrable_of_Icc
      order
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le order continuousSquare
    derivative integrable
  rw [intervalIntegral.integral_const_mul] at ftc
  exact ftc.symm

/-- Energy with the reactive coefficient added to the restoring weight. -/
def storedEnergy (p : Point) (k : Frequency) (Hc : ℝ) (x : X p k) : ℝ :=
  ‖x‖ ^ 2 + Hc * ‖physicalHeight p k x‖ ^ 2

theorem physicalHeight_norm_sq (p : Point) (k : Frequency) (x : X p k) :
    restoringWeight p k * ‖physicalHeight p k x‖ ^ 2 = ‖heightEnergy p k x‖ ^ 2 := by
  have scale := heightScale_pos p k
  rw [physicalHeight, smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg scale.le, mul_pow,
    ← heightScale_sq]
  field_simp

theorem storedEnergy_eq (p : Point) (k : Frequency) (Hc : ℝ) (x : X p k) :
    storedEnergy p k Hc x =
      ‖velocity p k x‖ ^ 2 + (restoringWeight p k + Hc) * ‖physicalHeight p k x‖ ^ 2 := by
  rw [storedEnergy, state_norm_sq, ← physicalHeight_norm_sq]
  ring

/-- Lower norm-equivalence constant of the stored energy. -/
def reactiveFloor (p : Point) (k : Frequency) (Hc : ℝ) : ℝ :=
  min 1 ((restoringWeight p k + Hc) / restoringWeight p k)

/-- Upper norm-equivalence constant of the stored energy. -/
def reactiveCeiling (p : Point) (k : Frequency) (Hc : ℝ) : ℝ :=
  max 1 ((restoringWeight p k + Hc) / restoringWeight p k)

theorem reactiveFloor_pos (p : Point) (k : Frequency) {Hc : ℝ}
    (floor : 0 < restoringWeight p k + Hc) : 0 < reactiveFloor p k Hc :=
  lt_min one_pos (div_pos floor (restoringWeight_pos p k))

theorem storedEnergy_lower (p : Point) (k : Frequency) {Hc : ℝ}
    (floor : 0 < restoringWeight p k + Hc) (x : X p k) :
    reactiveFloor p k Hc * ‖x‖ ^ 2 ≤ storedEnergy p k Hc x := by
  have weight := restoringWeight_pos p k
  have positive := reactiveFloor_pos p k floor
  have unit : reactiveFloor p k Hc ≤ 1 := min_le_left _ _
  have ratio : reactiveFloor p k Hc * restoringWeight p k ≤ restoringWeight p k + Hc :=
    (le_div_iff₀ weight).mp (min_le_right _ _)
  rw [storedEnergy_eq, state_norm_sq, ← physicalHeight_norm_sq]
  nlinarith [sq_nonneg ‖velocity p k x‖, sq_nonneg ‖physicalHeight p k x‖,
    mul_nonneg (sub_nonneg.2 unit) (sq_nonneg ‖velocity p k x‖),
    mul_nonneg (sub_nonneg.2 ratio) (sq_nonneg ‖physicalHeight p k x‖)]

theorem storedEnergy_upper (p : Point) (k : Frequency) (Hc : ℝ) (x : X p k) :
    storedEnergy p k Hc x ≤ reactiveCeiling p k Hc * ‖x‖ ^ 2 := by
  have weight := restoringWeight_pos p k
  have unit : 1 ≤ reactiveCeiling p k Hc := le_max_left _ _
  have ratio : restoringWeight p k + Hc ≤ reactiveCeiling p k Hc * restoringWeight p k :=
    (div_le_iff₀ weight).mp (le_max_right _ _)
  rw [storedEnergy_eq, state_norm_sq, ← physicalHeight_norm_sq]
  nlinarith [sq_nonneg ‖velocity p k x‖, sq_nonneg ‖physicalHeight p k x‖,
    mul_nonneg (sub_nonneg.2 unit) (sq_nonneg ‖velocity p k x‖),
    mul_nonneg (sub_nonneg.2 ratio) (sq_nonneg ‖physicalHeight p k x‖)]

/-- Rate of the wind response with the weight `Hs` stored: the remainder
`Hc - Hs`, the slope and the velocity part are paid. -/
def storedRate (p : Point) (k : Frequency) (C₀ Hs Hc G β : ℝ) : ℝ :=
  portRate (Real.sqrt ((Hc - Hs) ^ 2 + G ^ 2) * Real.sqrt C₀ / Real.sqrt (restoringWeight p k + Hs))
    (β * C₀)

theorem storedRate_nonneg (p : Point) (k : Frequency) (C₀ Hs Hc G β : ℝ) :
    0 ≤ storedRate p k C₀ Hs Hc G β := portRate_nonneg _ _

/-- Rate of the slope and velocity parts once the reactive part is stored. -/
def reactiveRate (p : Point) (k : Frequency) (C₀ Hc G β : ℝ) : ℝ :=
  portRate (|G| * Real.sqrt C₀ / Real.sqrt (restoringWeight p k + Hc)) (β * C₀)

theorem reactiveRate_nonneg (p : Point) (k : Frequency) (C₀ Hc G β : ℝ) :
    0 ≤ reactiveRate p k C₀ Hc G β := portRate_nonneg _ _

/-- Storing the actual coefficient gives the reactive rate. -/
theorem storedRate_self (p : Point) (k : Frequency) (C₀ Hc G β : ℝ) :
    storedRate p k C₀ Hc Hc G β = reactiveRate p k C₀ Hc G β := by
  rw [storedRate, reactiveRate, sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]

/-- Storing `Hs` splits off `-Hs ⟨η, v⟩` and leaves the law with coefficient `Hc - Hs`. -/
theorem windLoad_shift (p : Point) (k : Frequency) (Hs Hc G β : ℝ) (w : W p k) (v : V p k) :
    windLoad p k Hc G β w v =
      -Hs * inner ℝ (physicalHeight p k (stateInclusion p k w)) (normalVelocityTrace p k v) +
        windLoad p k (Hc - Hs) G β w v := by
  simp only [windLoad, windNormal, ContinuousLinearMap.comp_apply, normalLoad_apply,
    sub_apply, neg_apply, add_apply, smul_apply, inner_sub_left, inner_neg_left, inner_add_left,
    inner_smul_left, conj_trivial]
  ring

/-- The reactive part of the wind work is a multiple of `⟨η, v⟩`. -/
theorem windLoad_split (p : Point) (k : Frequency) (Hc G β : ℝ) (w : W p k) (v : V p k) :
    windLoad p k Hc G β w v =
      -Hc * inner ℝ (physicalHeight p k (stateInclusion p k w)) (normalVelocityTrace p k v) +
        windLoad p k 0 G β w v := by
  simpa only [sub_self] using windLoad_shift p k Hc Hc G β w v

/-- Work of the remainder law against the stored energy. -/
theorem stored_work_le (p : Point) (k : Frequency) {C₀ : ℝ} (positive : 0 < C₀)
    (trace : ∀ v : H p k, ‖normalTrace p k v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2)
    {Hs : ℝ} (Hc G β : ℝ) (floor : 0 < restoringWeight p k + Hs) (w : W p k) :
    windLoad p k (Hc - Hs) G β w (formVelocity p k w) ≤
      storedRate p k C₀ Hs Hc G β * storedEnergy p k Hs (stateInclusion p k w) := by
  have rootC := Real.sqrt_pos.2 positive
  have rootSq := Real.sq_sqrt positive.le
  have rootR := Real.sqrt_pos.2 floor
  have rootRSq := Real.sq_sqrt floor.le
  set x := stateInclusion p k w with hx
  set τ := normalVelocityTrace p k (formVelocity p k w) with hτ
  set η := physicalHeight p k x with hη
  have traceBound : ‖τ‖ ^ 2 ≤ C₀ * ‖velocity p k x‖ ^ 2 := by
    rw [hτ, normalVelocityTrace_inclusion, hx, stateInclusion_velocity]
    exact trace _
  have work : windLoad p k (Hc - Hs) G β w (formVelocity p k w) =
      -inner ℝ ((Hc - Hs) • η + G • phaseTurn η) τ - β * ‖τ‖ ^ 2 := by
    simp only [windLoad, windNormal, ContinuousLinearMap.comp_apply, normalLoad_apply,
      sub_apply, neg_apply, add_apply,
      smul_apply, inner_sub_left, inner_neg_left, inner_smul_left,
      real_inner_self_eq_norm_sq, conj_trivial, ← hx, ← hη, ← hτ]
  have cauchy : -inner ℝ ((Hc - Hs) • η + G • phaseTurn η) τ ≤
      Real.sqrt ((Hc - Hs) ^ 2 + G ^ 2) * ‖η‖ * ‖τ‖ := by
    have bound := abs_real_inner_le_norm ((Hc - Hs) • η + G • phaseTurn η) τ
    rw [height_response_norm] at bound
    exact (neg_le_abs _).trans bound
  set y := ‖τ‖ / Real.sqrt C₀ with hy
  set z := Real.sqrt (restoringWeight p k + Hs) * ‖η‖ with hz
  have ySq : y ^ 2 ≤ ‖velocity p k x‖ ^ 2 := by
    rw [hy, div_pow, rootSq]
    exact (div_le_iff₀ positive).mpr (by linarith)
  have zSq : z ^ 2 = (restoringWeight p k + Hs) * ‖η‖ ^ 2 := by
    rw [hz, mul_pow, rootRSq]
  have recoverτ : ‖τ‖ = y * Real.sqrt C₀ := by
    rw [hy]
    field_simp
  have recoverη : ‖η‖ = z / Real.sqrt (restoringWeight p k + Hs) := by
    rw [hz]
    field_simp
  have quadratic := port_quadratic_le (Real.sqrt ((Hc - Hs) ^ 2 + G ^ 2) * Real.sqrt C₀ /
    Real.sqrt (restoringWeight p k + Hs)) (β * C₀) z y
  have rewrite : Real.sqrt ((Hc - Hs) ^ 2 + G ^ 2) * ‖η‖ * ‖τ‖ - β * ‖τ‖ ^ 2 =
      Real.sqrt ((Hc - Hs) ^ 2 + G ^ 2) * Real.sqrt C₀ / Real.sqrt (restoringWeight p k + Hs) *
        z * y - β * C₀ * y ^ 2 := by
    rw [recoverη, recoverτ, mul_pow, rootSq]
    field_simp
  have rateNonneg := storedRate_nonneg p k C₀ Hs Hc G β
  have stored := storedEnergy_eq p k Hs x
  unfold storedRate at rateNonneg ⊢
  rw [work, stored, ← zSq]
  nlinarith [mul_le_mul_of_nonneg_left ySq rateNonneg]

/-- Work of the slope and velocity parts against the stored energy. -/
theorem slope_work_le (p : Point) (k : Frequency) {C₀ : ℝ} (positive : 0 < C₀)
    (trace : ∀ v : H p k, ‖normalTrace p k v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2)
    {Hc : ℝ} (G β : ℝ) (floor : 0 < restoringWeight p k + Hc) (w : W p k) :
    windLoad p k 0 G β w (formVelocity p k w) ≤
      reactiveRate p k C₀ Hc G β * storedEnergy p k Hc (stateInclusion p k w) := by
  have bound := stored_work_le p k positive trace Hc G β floor w
  rwa [sub_self, storedRate_self] at bound

/-- Wind-coupled tube in the energy with the weight `Hs` stored. The kinetic
forcing enters at factor one. -/
theorem stored_wind_state_bound (p : Point) (k : Frequency) {a b C₀ : ℝ} (ordered : a < b)
    (positive : 0 < C₀) (trace : ∀ v : H p k, ‖normalTrace p k v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2)
    {Hs : ℝ} (Hc G β : ℝ) (floor : 0 < restoringWeight p k + Hs)
    {u : ℝ → W p k} {h : ℝ → H p k} {r : ℝ → StrongDual ℝ (V p k)} (U : ℝ → X p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hr : MemLp r 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (portLoad p k h r (fun t => windLoad p k Hc G β (u t))) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      Real.sqrt (storedEnergy p k Hs (U t)) ≤
        Real.exp (storedRate p k C₀ Hs Hc G β * (t - s)) *
          (Real.sqrt (storedEnergy p k Hs (U s) + (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) +
            ∫ x in s..t, Real.exp (-(storedRate p k C₀ Hs Hc G β * (x - s))) * ‖h x‖) := by
  have hWind : MemLp (fun t => windLoad p k Hc G β (u t)) 2 (timeMeasure a b) :=
    (windLoad p k Hc G β).comp_memLp' hu
  have hf := portLoad_memL2 p k hh hr hWind
  let η : ℝ → PhaseVector := fun y => physicalHeight p k (U y)
  let τ : ℝ → PhaseVector := fun y => normalTrace p k (velocity p k (U y))
  have continuousη : ContinuousOn η (Icc a b) :=
    (physicalHeight p k).continuous.comp_continuousOn continuousU
  have continuousτ : ContinuousOn τ (Icc a b) :=
    (normalTrace p k).continuous.comp_continuousOn
      ((velocity p k).continuous.comp_continuousOn continuousU)
  have continuousΦ : ContinuousOn (fun t => Hs * ‖η t‖ ^ 2) (Icc a b) :=
    continuousOn_const.mul (continuousη.norm.pow 2)
  have windIntegrable : Integrable
      (fun y => windLoad p k Hc G β (u y) (formVelocity p k (u y))) (timeMeasure a b) :=
    FreeSurfaceHilbertWeakEnergy.dual_action_integrable (timeMeasure a b) u
      (fun y => momentumInsert p k (windLoad p k Hc G β (u y))) hu
      ((momentumInsert p k).comp_memLp' hWind)
  apply storage_forcing_state_bound p k ordered (storedRate_nonneg p k C₀ Hs Hc G β)
    U (fun t => Hs * ‖η t‖ ^ 2) hu hh hr hWind weak continuousU aeU continuousΦ
  · intro t _
    change ‖velocity p k (U t)‖ ^ 2 ≤ storedEnergy p k Hs (U t)
    rw [storedEnergy_eq]
    nlinarith [mul_nonneg floor.le (sq_nonneg ‖physicalHeight p k (U t)‖)]
  · intro s hs x hx order
    have small : Icc s x ⊆ Icc a b := Icc_subset_Icc hs.1 hx.2
    have windSmall := intervalIntegrable_of_time windIntegrable hs hx
    have reactive : IntervalIntegrable (fun y => -Hs * inner ℝ (η y) (τ y)) volume s x :=
      (continuousOn_const.mul ((continuousη.mono small).inner
        (continuousτ.mono small))).intervalIntegrable_of_Icc order
    have stored : IntervalIntegrable
        (fun y => storedRate p k C₀ Hs Hc G β * (‖U y‖ ^ 2 + Hs * ‖η y‖ ^ 2)) volume s x :=
      (continuousOn_const.mul (((continuousU.mono small).norm.pow 2).add
        (continuousΦ.mono small))).intervalIntegrable_of_Icc order
    have agree : U =ᵐ[volume.restrict (Icc s x)] fun y => stateInclusion p k (u y) :=
      ae_restrict_of_ae_restrict_of_subset small aeU
    have pointwise : (fun y => windLoad p k Hc G β (u y) (formVelocity p k (u y)))
        ≤ᵐ[volume.restrict (Icc s x)] fun y => -Hs * inner ℝ (η y) (τ y) +
          storedRate p k C₀ Hs Hc G β * (‖U y‖ ^ 2 + Hs * ‖η y‖ ^ 2) := by
      filter_upwards [agree] with y hy
      have remainder := stored_work_le p k positive trace Hc G β floor (u y)
      rw [windLoad_shift p k Hs, normalVelocityTrace_inclusion, ← stateInclusion_velocity, ← hy]
      rw [← hy] at remainder
      exact add_le_add le_rfl remainder
    have comparison := intervalIntegral.integral_mono_ae_restrict order windSmall
      (reactive.add stored) pointwise
    rw [intervalIntegral.integral_add reactive stored,
      intervalIntegral.integral_const_mul] at comparison
    have square := physicalHeight_square p k U hf hu weak continuousU aeU s hs x hx order
    change ‖η x‖ ^ 2 - ‖η s‖ ^ 2 = 2 * ∫ y in s..x, inner ℝ (η y) (τ y) at square
    have scaled : Hs * (‖η x‖ ^ 2 - ‖η s‖ ^ 2) =
        Hs * (2 * ∫ y in s..x, inner ℝ (η y) (τ y)) := by rw [square]
    linarith

/-- Wind-coupled tube in the stored energy: the reactive coefficient costs no rate. -/
theorem reactive_wind_state_bound (p : Point) (k : Frequency) {a b C₀ : ℝ} (ordered : a < b)
    (positive : 0 < C₀) (trace : ∀ v : H p k, ‖normalTrace p k v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2)
    {Hc : ℝ} (G β : ℝ) (floor : 0 < restoringWeight p k + Hc)
    {u : ℝ → W p k} {h : ℝ → H p k} {r : ℝ → StrongDual ℝ (V p k)} (U : ℝ → X p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hr : MemLp r 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (portLoad p k h r (fun t => windLoad p k Hc G β (u t))) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      Real.sqrt (storedEnergy p k Hc (U t)) ≤
        Real.exp (reactiveRate p k C₀ Hc G β * (t - s)) *
          (Real.sqrt (storedEnergy p k Hc (U s) + (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) +
            ∫ x in s..t, Real.exp (-(reactiveRate p k C₀ Hc G β * (x - s))) * ‖h x‖) := by
  rw [← storedRate_self]
  exact stored_wind_state_bound p k ordered positive trace Hc G β floor U hu hh hr weak
    continuousU aeU

/-- Wind-coupled candidate error in the energy with the weight `Hs` stored. -/
theorem stored_wind_candidate_state_bound (p : Point) (k : Frequency) {a b C₀ : ℝ}
    (ordered : a < b) (positive : 0 < C₀)
    (trace : ∀ v : H p k, ‖normalTrace p k v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2)
    {Hs : ℝ} (Hc G β : ℝ) (floor : 0 < restoringWeight p k + Hs)
    {u : ℝ → W p k} {h : ℝ → H p k} {r rp : ℝ → StrongDual ℝ (V p k)}
    {n : ℝ → PhaseVector} (U : ℝ → X p k) (C dC : ℝ → W p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hr : MemLp r 2 (timeMeasure a b)) (hrp : MemLp rp 2 (timeMeasure a b))
    (hn : MemLp n 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (portLoad p k h r (fun t => windLoad p k Hc G β (u t))) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (derivative : ∀ t, HasDerivAt C (dC t) t) (continuousDC : Continuous dC)
    (kinematic : ∀ t, formPhysicalHeight p k (dC t) = normalVelocityTrace p k (formVelocity p k (C t)))
    (defect : ∀ t, r t + windLoad p k Hc G β (C t) = rp t + normalLoad p k (n t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      Real.sqrt (storedEnergy p k Hs (U t - stateInclusion p k (C t))) ≤
        Real.exp (storedRate p k C₀ Hs Hc G β * (t - s)) *
          (Real.sqrt (storedEnergy p k Hs (U s - stateInclusion p k (C s)) +
              (1 / 2 : ℝ) * ∫ x in s..t, ‖formResidual p k rp C x‖ ^ 2) +
            ∫ x in s..t, Real.exp (-(storedRate p k C₀ Hs Hc G β * (x - s))) *
              ‖defectResidual p k h dC n x‖) := by
  have continuousC : Continuous C := continuous_iff_continuousAt.mpr fun t => (derivative t).continuousAt
  have hC := continuous_memL2 C continuousC a b
  have hDC := continuous_memL2 dC continuousDC a b
  have hAcceleration := (candidateAcceleration p k).comp_memLp' hDC
  have hMomentum := (candidateMomentum p k).comp_memLp' hC
  have difference := wind_candidate_difference p k ordered Hc G β C dC hu hh hr weak
    derivative continuousDC kinematic defect
  have represents : (fun t => U t - stateInclusion p k (C t)) =ᵐ[timeMeasure a b]
      fun t => stateInclusion p k ((u - C) t) := by
    filter_upwards [aeU] with t ht
    simp only [Pi.sub_apply, map_sub, ht]
  exact stored_wind_state_bound p k ordered positive trace Hc G β floor
    (fun t => U t - stateInclusion p k (C t)) (hu.sub hC)
    ((hh.sub hAcceleration).add ((normalKineticInsert p k).comp_memLp' hn))
    (hrp.sub hMomentum) difference
    (continuousU.sub ((stateInclusion p k).continuous.comp continuousC).continuousOn) represents

/-- Wind-coupled candidate error in the stored energy. -/
theorem reactive_wind_candidate_state_bound (p : Point) (k : Frequency) {a b C₀ : ℝ}
    (ordered : a < b) (positive : 0 < C₀)
    (trace : ∀ v : H p k, ‖normalTrace p k v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2)
    {Hc : ℝ} (G β : ℝ) (floor : 0 < restoringWeight p k + Hc)
    {u : ℝ → W p k} {h : ℝ → H p k} {r rp : ℝ → StrongDual ℝ (V p k)}
    {n : ℝ → PhaseVector} (U : ℝ → X p k) (C dC : ℝ → W p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hr : MemLp r 2 (timeMeasure a b)) (hrp : MemLp rp 2 (timeMeasure a b))
    (hn : MemLp n 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (portLoad p k h r (fun t => windLoad p k Hc G β (u t))) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (derivative : ∀ t, HasDerivAt C (dC t) t) (continuousDC : Continuous dC)
    (kinematic : ∀ t, formPhysicalHeight p k (dC t) = normalVelocityTrace p k (formVelocity p k (C t)))
    (defect : ∀ t, r t + windLoad p k Hc G β (C t) = rp t + normalLoad p k (n t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      Real.sqrt (storedEnergy p k Hc (U t - stateInclusion p k (C t))) ≤
        Real.exp (reactiveRate p k C₀ Hc G β * (t - s)) *
          (Real.sqrt (storedEnergy p k Hc (U s - stateInclusion p k (C s)) +
              (1 / 2 : ℝ) * ∫ x in s..t, ‖formResidual p k rp C x‖ ^ 2) +
            ∫ x in s..t, Real.exp (-(reactiveRate p k C₀ Hc G β * (x - s))) *
              ‖defectResidual p k h dC n x‖) := by
  rw [← storedRate_self]
  exact stored_wind_candidate_state_bound p k ordered positive trace Hc G β floor U C dC
    hu hh hr hrp hn weak continuousU aeU derivative continuousDC kinematic defect

/-- The stored-energy tube in the state norm: the entry ceiling and the exit
floor are the only conversions. -/
theorem stored_wind_candidate_norm_bound (p : Point) (k : Frequency) {a b C₀ : ℝ}
    (ordered : a < b) (positive : 0 < C₀)
    (trace : ∀ v : H p k, ‖normalTrace p k v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2)
    {Hs : ℝ} (Hc G β : ℝ) (floor : 0 < restoringWeight p k + Hs)
    {u : ℝ → W p k} {h : ℝ → H p k} {r rp : ℝ → StrongDual ℝ (V p k)}
    {n : ℝ → PhaseVector} (U : ℝ → X p k) (C dC : ℝ → W p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hr : MemLp r 2 (timeMeasure a b)) (hrp : MemLp rp 2 (timeMeasure a b))
    (hn : MemLp n 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (portLoad p k h r (fun t => windLoad p k Hc G β (u t))) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (derivative : ∀ t, HasDerivAt C (dC t) t) (continuousDC : Continuous dC)
    (kinematic : ∀ t, formPhysicalHeight p k (dC t) = normalVelocityTrace p k (formVelocity p k (C t)))
    (defect : ∀ t, r t + windLoad p k Hc G β (C t) = rp t + normalLoad p k (n t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖U t - stateInclusion p k (C t)‖ ≤
        (Real.sqrt (reactiveFloor p k Hs))⁻¹ *
          (Real.exp (storedRate p k C₀ Hs Hc G β * (t - s)) *
            (Real.sqrt (reactiveCeiling p k Hs * ‖U s - stateInclusion p k (C s)‖ ^ 2 +
                (1 / 2 : ℝ) * ∫ x in s..t, ‖formResidual p k rp C x‖ ^ 2) +
              ∫ x in s..t, Real.exp (-(storedRate p k C₀ Hs Hc G β * (x - s))) *
                ‖defectResidual p k h dC n x‖)) := by
  have floorPos := reactiveFloor_pos p k floor
  have rootFloor := Real.sqrt_pos.2 floorPos
  have stored := stored_wind_candidate_state_bound p k ordered positive trace Hc G β floor U C dC
    hu hh hr hrp hn weak continuousU aeU derivative continuousDC kinematic defect
  intro s hs t ht order
  have bound := stored s hs t ht order
  have initial : Real.sqrt (storedEnergy p k Hs (U s - stateInclusion p k (C s)) +
        (1 / 2 : ℝ) * ∫ x in s..t, ‖formResidual p k rp C x‖ ^ 2) ≤
      Real.sqrt (reactiveCeiling p k Hs * ‖U s - stateInclusion p k (C s)‖ ^ 2 +
        (1 / 2 : ℝ) * ∫ x in s..t, ‖formResidual p k rp C x‖ ^ 2) :=
    Real.sqrt_le_sqrt (add_le_add (storedEnergy_upper p k Hs _) le_rfl)
  have widened := bound.trans (mul_le_mul_of_nonneg_left (add_le_add initial le_rfl)
    (Real.exp_pos _).le)
  have lower := storedEnergy_lower p k floor (U t - stateInclusion p k (C t))
  have terminal : ‖U t - stateInclusion p k (C t)‖ ≤
      (Real.sqrt (reactiveFloor p k Hs))⁻¹ *
        Real.sqrt (storedEnergy p k Hs (U t - stateInclusion p k (C t))) := by
    rw [inv_mul_eq_div, le_div_iff₀ rootFloor, ← Real.sqrt_sq (norm_nonneg _),
      ← Real.sqrt_mul' _ floorPos.le]
    apply Real.sqrt_le_sqrt
    linarith
  exact terminal.trans (mul_le_mul_of_nonneg_left widened (inv_nonneg.2 rootFloor.le))

/-- The stored-energy tube in the state norm. The reactive coefficient enters
only through the two norm-equivalence constants. -/
theorem reactive_wind_candidate_norm_bound (p : Point) (k : Frequency) {a b C₀ : ℝ}
    (ordered : a < b) (positive : 0 < C₀)
    (trace : ∀ v : H p k, ‖normalTrace p k v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2)
    {Hc : ℝ} (G β : ℝ) (floor : 0 < restoringWeight p k + Hc)
    {u : ℝ → W p k} {h : ℝ → H p k} {r rp : ℝ → StrongDual ℝ (V p k)}
    {n : ℝ → PhaseVector} (U : ℝ → X p k) (C dC : ℝ → W p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hr : MemLp r 2 (timeMeasure a b)) (hrp : MemLp rp 2 (timeMeasure a b))
    (hn : MemLp n 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (portLoad p k h r (fun t => windLoad p k Hc G β (u t))) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (derivative : ∀ t, HasDerivAt C (dC t) t) (continuousDC : Continuous dC)
    (kinematic : ∀ t, formPhysicalHeight p k (dC t) = normalVelocityTrace p k (formVelocity p k (C t)))
    (defect : ∀ t, r t + windLoad p k Hc G β (C t) = rp t + normalLoad p k (n t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖U t - stateInclusion p k (C t)‖ ≤
        (Real.sqrt (reactiveFloor p k Hc))⁻¹ *
          (Real.exp (reactiveRate p k C₀ Hc G β * (t - s)) *
            (Real.sqrt (reactiveCeiling p k Hc * ‖U s - stateInclusion p k (C s)‖ ^ 2 +
                (1 / 2 : ℝ) * ∫ x in s..t, ‖formResidual p k rp C x‖ ^ 2) +
              ∫ x in s..t, Real.exp (-(reactiveRate p k C₀ Hc G β * (x - s))) *
                ‖defectResidual p k h dC n x‖)) := by
  rw [← storedRate_self]
  exact stored_wind_candidate_norm_bound p k ordered positive trace Hc G β floor U C dC
    hu hh hr hrp hn weak continuousU aeU derivative continuousDC kinematic defect

/-- A larger restoring weight lowers the stored rate: an interval of reactive
coefficients is bounded at its lower end. -/
theorem reactiveRate_anti (p : Point) (k : Frequency) {C₀ Hc Hc' : ℝ} (G β : ℝ)
    (floor : 0 < restoringWeight p k + Hc) (order : Hc ≤ Hc') :
    reactiveRate p k C₀ Hc' G β ≤ reactiveRate p k C₀ Hc G β := by
  have root := Real.sqrt_pos.2 floor
  have roots : Real.sqrt (restoringWeight p k + Hc) ≤ Real.sqrt (restoringWeight p k + Hc') :=
    Real.sqrt_le_sqrt (by linarith)
  have numerator : 0 ≤ |G| * Real.sqrt C₀ := mul_nonneg (abs_nonneg G) (Real.sqrt_nonneg C₀)
  unfold reactiveRate
  apply portRate_mono_left
  rw [abs_of_nonneg (div_nonneg numerator (Real.sqrt_nonneg _)),
    abs_of_nonneg (div_nonneg numerator (Real.sqrt_nonneg _))]
  exact div_le_div_of_nonneg_left numerator root roots

/-- The rate inequality of a checking kernel at the stored weight. `Z` bounds
the remainder response; only the shifted sign `0 ≤ 2 κ + β C₀` is needed. -/
theorem storedRate_le_of_check (p : Point) (k : Frequency) {C₀ Hs Hc G β Z κ : ℝ}
    (positive : 0 < C₀) (floor : 0 < restoringWeight p k + Hs)
    (response : (Hc - Hs) ^ 2 + G ^ 2 ≤ Z ^ 2) (shifted : 0 ≤ 2 * κ + β * C₀)
    (check : Z ^ 2 * C₀ ≤ 4 * κ * (κ + β * C₀) * (restoringWeight p k + Hs)) :
    storedRate p k C₀ Hs Hc G β ≤ κ := by
  unfold storedRate
  apply portRate_le_of_check shifted
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt positive.le,
    Real.sq_sqrt floor.le, div_le_iff₀ floor]
  nlinarith [mul_le_mul_of_nonneg_right response positive.le]

/-- The rate inequality of a checking kernel at the stored restoring weight. -/
theorem reactiveRate_le_of_check (p : Point) (k : Frequency) {C₀ Hc G β Z κ : ℝ}
    (positive : 0 < C₀) (floor : 0 < restoringWeight p k + Hc) (response : G ^ 2 ≤ Z ^ 2)
    (rate : 0 ≤ κ) (velocity : 0 ≤ β)
    (check : Z ^ 2 * C₀ ≤ 4 * κ * (κ + β * C₀) * (restoringWeight p k + Hc)) :
    reactiveRate p k C₀ Hc G β ≤ κ := by
  rw [← storedRate_self]
  refine storedRate_le_of_check p k positive floor ?_
    (add_nonneg (by linarith) (mul_nonneg velocity positive.le)) check
  rw [sub_self, zero_pow two_ne_zero, zero_add]
  exact response

end
end Navier.Semantics.FreeSurfaceModePortCandidate
