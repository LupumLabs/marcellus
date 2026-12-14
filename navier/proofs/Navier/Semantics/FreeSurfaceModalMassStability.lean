import Navier.Semantics.FreeSurfaceModeAirPairing
import Navier.Semantics.FreeSurfaceModalPortStability

/-! Three-term air law on the error of a reference, in the paired problem.

A weak solution of the paired problem minus a classical reference solves the
paired problem again. The reference's mass form carries `m ⟨τ C', τ φ⟩`, so its
own added-mass load `-m τ C'` joins the defect beside the air law evaluated on
the reference: `n = N_true + N_air(C) - m τ C' - N_ref`. With a kinematic
discrepancy `ζ` the height test is unchanged, since the trace does not see a
height test, so the energy `‖x‖ ^ 2 + Hs ‖η‖ ^ 2 + m ‖τ‖ ^ 2` is charged
`-(R + Hs) ⟨ζ, η⟩`: the discrepancy costs `sqrt (R + Hs) ‖ζ‖`, as in the stored
route, and the added mass costs it nothing. The remainder law is paid at the
stored rate of `massTrace C₀ m`; the kinetic channel stays at factor one. -/

namespace Navier.Semantics.FreeSurfaceModalMassStability

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeTraction FreeSurfaceModeKineticTrace FreeSurfaceModeKineticStability
open FreeSurfaceModeKineticCandidate
open FreeSurfaceModePortStability FreeSurfaceModalPortStability FreeSurfaceModePortCandidate
open FreeSurfaceModeAirMass FreeSurfaceModeAirPairing
open FreeSurfaceModalCandidateStability (coupledDerivative coupledDerivative_memL2
  coupledDerivative_pairing)
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative formPivot)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open scoped Topology ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

noncomputable section

private theorem continuous_memL2 {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (continuous : Continuous f) (a b : ℝ) : MemLp f 2 (timeMeasure a b) := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous.continuousOn
  refine (memLp_const C).mono' continuous.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact bound t ht

private theorem continuousOn_memL2 {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (timeMeasure a b) := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (memLp_const C).mono' (hf.aestronglyMeasurable measurableSet_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact bound t ht

private theorem weighted_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} {f : ℝ → E} (hf : MemLp f 2 μ)
    {θ : ℝ → ℝ} (hθ : MemLp θ 2 μ) : Integrable (fun t => θ t • f t) μ :=
  memLp_one_iff_integrable.mp (show MemLp (fun t => θ t • f t) 1 μ from hf.smul hθ)

/-! Linear facts of the paired derivative. -/

/-- A classical path has the mass form of its derivative as paired derivative. -/
theorem mass_classical_weak_identity (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    (m : ℝ) (C dC : ℝ → W p k) (derivative : ∀ t, HasDerivAt C (dC t) t)
    (continuousDC : Continuous dC) :
    HasMassTimeDerivative p k m a b C (fun t => massPivot p k m (dC t)) := by
  apply (hasMassTimeDerivative_iff p k m a b _ _).mpr
  intro theta smooth _ support
  have atA : theta a = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl a) (support h).1)
  have atB : theta b = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl b) (support h).2)
  have continuousC : Continuous C :=
    continuous_iff_continuousAt.mpr fun t => (derivative t).continuousAt
  have first : Continuous (fun t => deriv theta t • massPivot p k m (C t)) :=
    (smooth.continuous_deriv (by norm_num)).smul ((massPivot p k m).continuous.comp continuousC)
  have second : Continuous (fun t => theta t • massPivot p k m (dC t)) :=
    smooth.continuous.smul ((massPivot p k m).continuous.comp continuousDC)
  have productDerivative (t : ℝ) : HasDerivAt (fun s => theta s • massPivot p k m (C s))
      (deriv theta t • massPivot p k m (C t) + theta t • massPivot p k m (dC t)) t := by
    have d := ((smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt).smul
      ((massPivot p k m).hasFDerivAt.comp_hasDerivAt t (derivative t))
    change HasDerivAt (fun s => theta s • massPivot p k m (C s))
      (theta t • massPivot p k m (dC t) + deriv theta t • massPivot p k m (C t)) t at d
    simpa only [add_comm] using d
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ uIcc a b) => productDerivative t) ((first.add second).intervalIntegrable a b)
  rw [intervalIntegral.integral_add (first.intervalIntegrable a b)
    (second.intervalIntegrable a b)] at ftc
  simp only [atA, atB, zero_smul, sub_self] at ftc
  apply eq_neg_iff_add_eq_zero.mpr
  change (∫ t in Icc a b, deriv theta t • massPivot p k m (C t)) +
    (∫ t in Icc a b, theta t • massPivot p k m (dC t)) = 0
  simpa only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ordered.le] using ftc

/-- Subtraction of two paired weak solutions. -/
theorem mass_weak_sub (p : Point) (k : Frequency) (m a b : ℝ)
    {u v : ℝ → W p k} {g h : ℝ → StrongDual ℝ (W p k)}
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (hg : MemLp g 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (weakU : HasMassTimeDerivative p k m a b u g) (weakV : HasMassTimeDerivative p k m a b v h) :
    HasMassTimeDerivative p k m a b (u - v) (g - h) := by
  apply (hasMassTimeDerivative_iff p k m a b _ _).mpr
  intro θ smooth compact support
  have hθ := continuous_memL2 smooth.continuous a b
  have hdθ := continuous_memL2 (smooth.continuous_deriv (by norm_num)) a b
  have massSub := integral_sub (weighted_integrable ((massPivot p k m).comp_memLp' hu) hdθ)
    (weighted_integrable ((massPivot p k m).comp_memLp' hv) hdθ)
  have dualSub := integral_sub (weighted_integrable hg hθ) (weighted_integrable hh hθ)
  simp only [Function.comp_def] at massSub
  simp_rw [Pi.sub_apply, map_sub, smul_sub]
  rw [massSub, dualSub,
    (hasMassTimeDerivative_iff p k m a b _ _).mp weakU θ smooth compact support,
    (hasMassTimeDerivative_iff p k m a b _ _).mp weakV θ smooth compact support]
  abel

/-- The paired derivative only matters almost everywhere. -/
theorem mass_weak_congr_ae (p : Point) (k : Frequency) (m : ℝ) {a b : ℝ} {u : ℝ → W p k}
    {g g' : ℝ → StrongDual ℝ (W p k)} (weak : HasMassTimeDerivative p k m a b u g)
    (same : g =ᵐ[timeMeasure a b] g') : HasMassTimeDerivative p k m a b u g' := by
  apply (hasMassTimeDerivative_iff p k m a b u g').mpr
  intro θ smooth compact support
  rw [(hasMassTimeDerivative_iff p k m a b u g).mp weak θ smooth compact support]
  congr 1
  apply integral_congr_ae
  filter_upwards [same] with t ht
  rw [ht]

/-! Candidate under the three-term air law. -/

/-- The paired equation of a candidate whose height rate is its surface
velocity: the reference load less the candidate's own added-mass load. -/
private theorem candidate_mass_balance (p : Point) (k : Frequency) {m : ℝ} (mass : 0 ≤ m)
    (C dC : ℝ → W p k) (t : ℝ)
    (kinematic : formPhysicalHeight p k (dC t) = normalVelocityTrace p k (formVelocity p k (C t))) :
    massPivot p k m (dC t) = evolutionRhs p k (fun t => candidateLoad p k C dC t -
      addedMassLoad p k m (fun t => surfaceTrace p k (dC t)) t) C t := by
  have balance := candidate_balance p k C dC t kinematic
  rw [massPivot_eq p k mass, eq_sub_of_add_eq balance]
  simp only [evolutionRhs, addedMassLoad, map_sub, map_neg, map_smul, neg_smul]
  abel

/-- The error of a candidate against a weak solution of the paired problem under
the three-term air law solves the paired problem. `rp` is the load the
candidate was certified against; `n` is the normal load by which the true load,
the air law on the candidate and the candidate's added-mass load `-m τ C'`
exceed it. -/
theorem mass_candidate_difference (p : Point) (k : Frequency) {a b m : ℝ} (ordered : a < b)
    (mass : 0 ≤ m) (Hc G β Γ : ℝ) {u : ℝ → W p k} {h : ℝ → H p k}
    {r rp : ℝ → StrongDual ℝ (V p k)} {n : ℝ → PhaseVector} (C dC : ℝ → W p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hr : MemLp r 2 (timeMeasure a b))
    (weak : HasMassTimeDerivative p k m a b u
      (evolutionRhs p k (portLoad p k h r (fun t => airLoad p k Hc G β Γ (u t))) u))
    (derivative : ∀ t, HasDerivAt C (dC t) t) (continuousDC : Continuous dC)
    (kinematic : ∀ t,
      formPhysicalHeight p k (dC t) = normalVelocityTrace p k (formVelocity p k (C t)))
    (defect : ∀ t, r t + airLoad p k Hc G β Γ (C t) +
      addedMassLoad p k m (fun t => surfaceTrace p k (dC t)) t = rp t + normalLoad p k (n t)) :
    HasMassTimeDerivative p k m a b (u - C)
      (evolutionRhs p k (portLoad p k (defectResidual p k h dC n) (formResidual p k rp C)
        (fun t => airLoad p k Hc G β Γ ((u - C) t))) (u - C)) := by
  have continuousC : Continuous C :=
    continuous_iff_continuousAt.mpr fun t => (derivative t).continuousAt
  have hC := continuous_memL2 continuousC a b
  have hDC := continuous_memL2 continuousDC a b
  have hAir : MemLp (fun t => airLoad p k Hc G β Γ (u t)) 2 (timeMeasure a b) :=
    (airLoad p k Hc G β Γ).comp_memLp' hu
  have hf := portLoad_memL2 p k hh hr hAir
  have hCandidate : MemLp (fun t => candidateLoad p k C dC t -
      addedMassLoad p k m (fun t => surfaceTrace p k (dC t)) t) 2 (timeMeasure a b) :=
    (mixedLoad_memL2 p k ((candidateAcceleration p k).comp_memLp' hDC)
      ((candidateMomentum p k).comp_memLp' hC)).sub
        (addedMassLoad_memL2 p k m ((surfaceTrace p k).comp_memLp' hDC))
  have weakC := mass_classical_weak_identity p k ordered m C dC derivative continuousDC
  have candidateRhs : (fun t => massPivot p k m (dC t)) = evolutionRhs p k
      (fun t => candidateLoad p k C dC t -
        addedMassLoad p k m (fun t => surfaceTrace p k (dC t)) t) C :=
    funext fun t => candidate_mass_balance p k mass C dC t (kinematic t)
  rw [candidateRhs] at weakC
  have difference := mass_weak_sub p k m a b hu hC
    (FreeSurfaceModeWeakSolution.evolutionRhs_memL2 p k hf hu)
    (FreeSurfaceModeWeakSolution.evolutionRhs_memL2 p k hCandidate hC) weak weakC
  have combine : evolutionRhs p k (portLoad p k h r (fun t => airLoad p k Hc G β Γ (u t))) u -
      evolutionRhs p k (fun t => candidateLoad p k C dC t -
        addedMassLoad p k m (fun t => surfaceTrace p k (dC t)) t) C =
      evolutionRhs p k (portLoad p k h r (fun t => airLoad p k Hc G β Γ (u t)) -
        fun t => candidateLoad p k C dC t -
          addedMassLoad p k m (fun t => surfaceTrace p k (dC t)) t) (u - C) := by
    funext t
    simp only [Pi.sub_apply, evolutionRhs, map_sub]
    abel
  have loads : (portLoad p k h r (fun t => airLoad p k Hc G β Γ (u t)) -
      fun t => candidateLoad p k C dC t -
        addedMassLoad p k m (fun t => surfaceTrace p k (dC t)) t) =
      portLoad p k (defectResidual p k h dC n) (formResidual p k rp C)
        (fun t => airLoad p k Hc G β Γ ((u - C) t)) := by
    funext t
    have rearranged : r t = rp t + normalLoad p k (n t) - airLoad p k Hc G β Γ (C t) -
        addedMassLoad p k m (fun t => surfaceTrace p k (dC t)) t := by
      rw [← defect t]
      abel
    simp only [Pi.sub_apply, portLoad, mixedLoad, candidateLoad, defectResidual, kineticResidual,
      formResidual, map_sub, map_add, ← normalLoad_eq_kineticLoad]
    rw [rearranged]
    abel
  rw [combine, loads] at difference
  exact difference

/-- Error tube of a candidate under the three-term air law, in the energy with
the stiffness `Hs` and the added mass `m` stored, for every weak solution of the
paired problem. -/
theorem mass_candidate_state_bound (p : Point) (k : Frequency) {a b C₀ : ℝ} (ordered : a < b)
    (positive : 0 < C₀) (trace : ∀ v : H p k, ‖normalTrace p k v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2)
    {m Hs : ℝ} (Hc G β Γ : ℝ) (mass : 0 ≤ m) (floor : 0 < restoringWeight p k + Hs)
    {u : ℝ → W p k} {h : ℝ → H p k} {r rp : ℝ → StrongDual ℝ (V p k)}
    {n : ℝ → PhaseVector} (U : ℝ → X p k) (C dC : ℝ → W p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hr : MemLp r 2 (timeMeasure a b)) (hrp : MemLp rp 2 (timeMeasure a b))
    (hn : MemLp n 2 (timeMeasure a b))
    (weak : HasMassTimeDerivative p k m a b u
      (evolutionRhs p k (portLoad p k h r (fun t => airLoad p k Hc G β Γ (u t))) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (derivative : ∀ t, HasDerivAt C (dC t) t) (continuousDC : Continuous dC)
    (kinematic : ∀ t,
      formPhysicalHeight p k (dC t) = normalVelocityTrace p k (formVelocity p k (C t)))
    (defect : ∀ t, r t + airLoad p k Hc G β Γ (C t) +
      addedMassLoad p k m (fun t => surfaceTrace p k (dC t)) t = rp t + normalLoad p k (n t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      Real.sqrt (massEnergy p k m Hs (U t - stateInclusion p k (C t))) ≤
        Real.exp (storedRate p k (massTrace C₀ m) Hs Hc G β * (t - s)) *
          (Real.sqrt (massEnergy p k m Hs (U s - stateInclusion p k (C s)) +
              (1 / 2 : ℝ) * ∫ x in s..t, ‖formResidual p k rp C x‖ ^ 2) +
            ∫ x in s..t, Real.exp (-(storedRate p k (massTrace C₀ m) Hs Hc G β * (x - s))) *
              ‖defectResidual p k h dC n x‖) := by
  have continuousC : Continuous C :=
    continuous_iff_continuousAt.mpr fun t => (derivative t).continuousAt
  have hC := continuous_memL2 continuousC a b
  have hDC := continuous_memL2 continuousDC a b
  have hAcceleration := (candidateAcceleration p k).comp_memLp' hDC
  have hMomentum := (candidateMomentum p k).comp_memLp' hC
  have difference := mass_candidate_difference p k ordered mass Hc G β Γ C dC hu hh hr weak
    derivative continuousDC kinematic defect
  have represents : (fun t => U t - stateInclusion p k (C t)) =ᵐ[timeMeasure a b]
      fun t => stateInclusion p k ((u - C) t) := by
    filter_upwards [aeU] with t ht
    simp only [Pi.sub_apply, map_sub, ht]
  exact mass_weak_state_bound p k ordered positive trace Hc G β Γ mass floor
    (fun t => U t - stateInclusion p k (C t)) (hu.sub hC)
    ((hh.sub hAcceleration).add ((normalKineticInsert p k).comp_memLp' hn))
    (hrp.sub hMomentum) difference
    (continuousU.sub ((stateInclusion p k).continuous.comp continuousC).continuousOn) represents

/-! Kinematic discrepancy channel. -/

private theorem kinematic_inner (p : Point) (k : Frequency) (z : PhaseVector) (x : X p k) :
    inner ℝ (physicalKinematicInsert p k z) x =
      restoringWeight p k * inner ℝ z (physicalHeight p k x) := by
  conv_lhs => rw [← encodeState_decode p k x]
  rw [physicalKinematicInsert_apply, encodeState_inner, inner_zero_left, zero_add]

/-- Port stability of the paired coupled derivative under the three-term air
law, in the energy with the stiffness `Hs` and the added mass `m` stored. The
discrepancy is charged at `sqrt (R + Hs)`, the kinetic defect at one, the
remainder law at the stored rate of `massTrace C₀ m`. -/
theorem mass_port_weak_stability (p : Point) (k : Frequency) {a b C₀ : ℝ} (hab : a < b)
    (positive : 0 < C₀) (trace : ∀ v : H p k, ‖normalTrace p k v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2)
    {m Hs : ℝ} (Hc G β Γ : ℝ) (mass : 0 ≤ m) (floor : 0 < restoringWeight p k + Hs)
    (u : ℝ → W p k) (r : ℝ → StrongDual ℝ (V p k)) (h : ℝ → H p k) (zeta : ℝ → PhaseVector)
    (hu : MemLp u 2 (timeMeasure a b)) (hr : MemLp r 2 (timeMeasure a b))
    (hh : MemLp h 2 (timeMeasure a b)) (hzeta : MemLp zeta 2 (timeMeasure a b))
    (weak : HasMassTimeDerivative p k m a b u
      (coupledDerivative p k u (portForcing p k r h (fun t => airLoad p k Hc G β Γ (u t)))
        zeta)) :
    ∃ U : ℝ → X p k, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        Real.sqrt (massEnergy p k m Hs (U t)) ≤
          Real.exp (storedRate p k (massTrace C₀ m) Hs Hc G β * (t - s)) *
            (Real.sqrt (massEnergy p k m Hs (U s) + (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) +
              ∫ x in s..t, Real.exp (-(storedRate p k (massTrace C₀ m) Hs Hc G β * (x - s))) *
                (Real.sqrt (restoringWeight p k + Hs) * ‖zeta x‖ + ‖h x‖))) ∧
      (∀ Q : ℝ → X p k, ContinuousOn Q (Icc a b) →
        (Q =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) → EqOn Q U (Icc a b)) := by
  set κ := storedRate p k (massTrace C₀ m) Hs Hc G β with hκ
  have hAir : MemLp (fun t => airLoad p k Hc G β Γ (u t)) 2 (timeMeasure a b) :=
    (airLoad p k Hc G β Γ).comp_memLp' hu
  have forcing := portForcing_memL2 p k hr hh hAir
  have gLp := coupledDerivative_memL2 p k a b u _ zeta hu forcing hzeta
  obtain ⟨U, continuousU, aeU, energy, unique⟩ :=
    mass_energy_representative p k hab mass hu gLp weak
  refine ⟨U, continuousU, aeU, ?_, unique⟩
  have height := mass_coupled_height_square p k hab hu forcing hzeta weak U continuousU aeU
  let η : ℝ → PhaseVector := fun y => physicalHeight p k (U y)
  let τ : ℝ → PhaseVector := fun y => normalTrace p k (velocity p k (U y))
  let E : ℝ → ℝ := fun y => massEnergy p k m Hs (U y)
  have continuousη : ContinuousOn η (Icc a b) :=
    (physicalHeight p k).continuous.comp_continuousOn continuousU
  have continuousτ : ContinuousOn τ (Icc a b) :=
    (normalTrace p k).continuous.comp_continuousOn
      ((velocity p k).continuous.comp_continuousOn continuousU)
  have unfoldE (y : ℝ) : E y = ‖U y‖ ^ 2 + Hs * ‖η y‖ ^ 2 + m * ‖τ y‖ ^ 2 := rfl
  have continuousE : ContinuousOn E (Icc a b) :=
    (((continuousU.norm.pow 2).add ((continuousOn_const (c := Hs)).mul
      (continuousη.norm.pow 2))).add ((continuousOn_const (c := m)).mul
        (continuousτ.norm.pow 2))).congr (fun y _ => unfoldE y)
  have nonnegativeE (y : ℝ) : 0 ≤ E y :=
    (mul_nonneg (reactiveFloor_pos p k floor).le (sq_nonneg _)).trans
      (massEnergy_lower p k mass floor (U y))
  have expanded (y : ℝ) : E y = ‖velocity p k (U y)‖ ^ 2 + m * ‖τ y‖ ^ 2 +
      (restoringWeight p k + Hs) * ‖η y‖ ^ 2 := massEnergy_eq p k m Hs (U y)
  have velocityBound (y : ℝ) : ‖velocity p k (U y)‖ ≤ Real.sqrt (E y) := by
    apply (le_abs_self _).trans (Real.abs_le_sqrt _)
    nlinarith [expanded y, mul_nonneg mass (sq_nonneg ‖τ y‖),
      mul_nonneg floor.le (sq_nonneg ‖η y‖)]
  have heightBound (y : ℝ) : Real.sqrt (restoringWeight p k + Hs) * ‖η y‖ ≤ Real.sqrt (E y) := by
    apply (le_abs_self _).trans (Real.abs_le_sqrt _)
    rw [mul_pow, Real.sq_sqrt floor.le]
    nlinarith [expanded y, mul_nonneg mass (sq_nonneg ‖τ y‖), sq_nonneg ‖velocity p k (U y)‖]
  have actionIntegrable := FreeSurfaceHilbertWeakEnergy.dual_action_integrable (timeMeasure a b) u
    _ hu gLp
  have etaDual : MemLp (fun y => innerSL ℝ (η y)) 2 (timeMeasure a b) :=
    continuousOn_memL2 ((innerSL ℝ).continuous.comp_continuousOn continuousη)
  have crossIntegrable : Integrable (fun y => inner ℝ (η y) (zeta y)) (timeMeasure a b) := by
    exact FreeSurfaceHilbertWeakEnergy.dual_action_integrable
      (timeMeasure a b) zeta (fun y => innerSL ℝ (η y)) hzeta etaDual
  have rIntegrable : Integrable (fun y => ‖r y‖ ^ 2 / 4) (timeMeasure a b) :=
    hr.norm.integrable_sq.div_const 4
  have channelIntegrable : Integrable
      (fun x => Real.sqrt (restoringWeight p k + Hs) * ‖zeta x‖ + ‖h x‖) (timeMeasure a b) :=
    ((hzeta.norm.integrable one_le_two).const_mul _).add (hh.norm.integrable one_le_two)
  have bound := balance_root_bound (storedRate_nonneg p k (massTrace C₀ m) Hs Hc G β) E
    (fun y => ‖r y‖ ^ 2 / 4) (fun y => Real.sqrt (restoringWeight p k + Hs) * ‖zeta y‖ + ‖h y‖)
    continuousE (fun y _ => nonnegativeE y) (fun _ => by positivity)
    (fun _ => add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    rIntegrable channelIntegrable (by
      intro s hs x hx order
      have small : Icc s x ⊆ Icc a b := Icc_subset_Icc hs.1 hx.2
      have identity := energy s hs x hx
      have heightId := height s hs x hx
      change ‖η x‖ ^ 2 - ‖η s‖ ^ 2 = 2 * ∫ y in s..x, inner ℝ (η y) (τ y - zeta y) at heightId
      have actionSmall := intervalIntegrable_of_time actionIntegrable hs hx
      have crossSmall := intervalIntegrable_of_time crossIntegrable hs hx
      have traceSmall : IntervalIntegrable (fun y => inner ℝ (η y) (τ y)) volume s x :=
        ((continuousη.mono small).inner (continuousτ.mono small)).intervalIntegrable_of_Icc order
      have heightSmall : IntervalIntegrable (fun y => inner ℝ (η y) (τ y - zeta y)) volume s x :=
        (traceSmall.sub crossSmall).congr (fun y _ => (inner_sub_right _ _ _).symm)
      have rSmall := intervalIntegrable_of_time rIntegrable hs hx
      have channelSmall := intervalIntegrable_of_time channelIntegrable hs hx
      have continuousRoot : ContinuousOn (fun y => Real.sqrt (E y)) (uIcc s x) := by
        rw [uIcc_of_le order]
        exact (continuousE.mono small).sqrt
      have upper : IntervalIntegrable (fun y => ‖r y‖ ^ 2 / 4 + κ * E y +
          (Real.sqrt (restoringWeight p k + Hs) * ‖zeta y‖ + ‖h y‖) * Real.sqrt (E y))
          volume s x :=
        (rSmall.add ((continuousOn_const.mul (continuousE.mono small)).intervalIntegrable_of_Icc
          order)).add (channelSmall.mul_continuousOn continuousRoot)
      have lower := actionSmall.add (heightSmall.const_mul Hs)
      have agree : U =ᵐ[volume.restrict (Icc s x)] fun y => stateInclusion p k (u y) :=
        ae_restrict_of_ae_restrict_of_subset small aeU
      have pointwise : (fun y => coupledDerivative p k u
          (portForcing p k r h (fun t => airLoad p k Hc G β Γ (u t))) zeta y (u y) +
            Hs * inner ℝ (η y) (τ y - zeta y))
          ≤ᵐ[volume.restrict (Icc s x)] fun y => ‖r y‖ ^ 2 / 4 + κ * E y +
            (Real.sqrt (restoringWeight p k + Hs) * ‖zeta y‖ + ‖h y‖) * Real.sqrt (E y) := by
        filter_upwards [agree] with y hy
        have remainder := mass_work_le p k positive mass trace Hc G β Γ floor (u y)
        rw [gyro_work_zero, ← hy] at remainder
        have air : airLoad p k Hc G β Γ (u y) (formVelocity p k (u y)) =
            -Hs * inner ℝ (η y) (τ y) +
              windLoad p k (Hc - Hs) G β (u y) (formVelocity p k (u y)) := by
          rw [gyro_work_zero, windLoad_shift p k Hs, normalVelocityTrace_inclusion,
            ← stateInclusion_velocity, ← hy]
        have residual : r y (formVelocity p k (u y)) ≤ ‖r y‖ * ‖formVelocity p k (u y)‖ :=
          (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (r y).le_opNorm _)
        have kinetic : kineticLoad p k (h y) (formVelocity p k (u y)) ≤
            ‖h y‖ * Real.sqrt (E y) := by
          rw [kineticLoad_apply, ← stateInclusion_velocity, ← hy]
          exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (velocityBound y) (norm_nonneg _)))
        have cross : -((restoringWeight p k + Hs) * inner ℝ (zeta y) (η y)) ≤
            Real.sqrt (restoringWeight p k + Hs) * ‖zeta y‖ * Real.sqrt (E y) := by
          have cauchy := (neg_le_abs (inner ℝ (zeta y) (η y))).trans
            (abs_real_inner_le_norm (zeta y) (η y))
          have root := Real.mul_self_sqrt floor.le
          calc
            -((restoringWeight p k + Hs) * inner ℝ (zeta y) (η y)) =
                (restoringWeight p k + Hs) * -inner ℝ (zeta y) (η y) := by ring
            _ ≤ (restoringWeight p k + Hs) * (‖zeta y‖ * ‖η y‖) :=
                mul_le_mul_of_nonneg_left cauchy floor.le
            _ = Real.sqrt (restoringWeight p k + Hs) * ‖zeta y‖ *
                  (Real.sqrt (restoringWeight p k + Hs) * ‖η y‖) := by
                linear_combination (‖zeta y‖ * ‖η y‖) * root.symm
            _ ≤ _ := mul_le_mul_of_nonneg_left (heightBound y)
                (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        rw [coupledDerivative_pairing, ← hy, kinematic_inner]
        simp only [portForcing, add_apply]
        rw [air, inner_sub_right, real_inner_comm (zeta y) (η y)] at *
        nlinarith [sq_nonneg (‖formVelocity p k (u y)‖ - ‖r y‖ / 2)]
      have comparison := intervalIntegral.integral_mono_ae_restrict order lower upper pointwise
      rw [intervalIntegral.integral_add actionSmall (heightSmall.const_mul Hs),
        intervalIntegral.integral_const_mul] at comparison
      have scaled : Hs * (‖η x‖ ^ 2 - ‖η s‖ ^ 2) =
          Hs * (2 * ∫ y in s..x, inner ℝ (η y) (τ y - zeta y)) := by rw [heightId]
      have split (y : ℝ) : E y = massEnergy p k m 0 (U y) + Hs * ‖η y‖ ^ 2 := by
        simp only [E, massEnergy, storedEnergy, η]
        ring
      rw [← hκ, split x, split s]
      linarith)
  intro s hs t ht order
  have result := bound s hs t ht order
  have half : 2 * ∫ x in s..t, ‖r x‖ ^ 2 / 4 = (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2 := by
    rw [intervalIntegral.integral_div]
    ring
  rw [half] at result
  exact result

end
end Navier.Semantics.FreeSurfaceModalMassStability
