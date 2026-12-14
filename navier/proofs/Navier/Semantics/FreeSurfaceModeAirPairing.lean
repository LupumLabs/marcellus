import Navier.Semantics.FreeSurfaceModeAirMass
import Navier.Semantics.FreeSurfaceModalCandidateStability

/-! Added-mass pairing of the time derivative.

With the added mass `m ≥ 0` the time derivative is paired through the mass form
`⟨w, φ⟩ + m ⟨τ w, τ φ⟩`, `τ` the surface normal velocity: `(⟨u, φ⟩ + m ⟨τ u, τ φ⟩)' = g φ`
for every form `φ`, `g` square integrable in the form dual. This is the weak
problem of the graph inclusion `w ↦ (w, √m τ w)` into `X × PhaseVector`, so every
weak solution has a continuous representative with
`(‖U‖ ^ 2 + m ‖τ U‖ ^ 2)(t) - (‖U‖ ^ 2 + m ‖τ U‖ ^ 2)(s) = 2 ∫ g u`, and the surface
velocity needs no time regularity. A height test carries no trace, so the
kinematic identity is the plain one. Under the three-term air law the added
mass is in the pairing, not in the load, and the remainder law is paid at the
stored rate of `C₀ / (1 + m C₀)`. A plain solution under the load `-m τ'` with
`τ'` square integrable solves the paired problem. -/

namespace Navier.Semantics.FreeSurfaceModeAirPairing

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeTraction FreeSurfaceModeKineticTrace FreeSurfaceModeKineticStability
open FreeSurfaceModePortStability FreeSurfaceModePortCandidate FreeSurfaceModeAirMass
open FreeSurfaceModalCandidateStability (coupledDerivative coupledDerivative_memL2)
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative formPivot)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open scoped Topology ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-! Graph inclusion. -/

/-- Surface normal velocity of a form. -/
def surfaceTrace (p : Point) (k : Frequency) : W p k →L[ℝ] PhaseVector :=
  (normalVelocityTrace p k).comp (formVelocity p k)

/-- The surface trace of a form is the trace of its state velocity. -/
theorem surfaceTrace_inclusion (p : Point) (k : Frequency) (w : W p k) :
    surfaceTrace p k w = normalTrace p k (velocity p k (stateInclusion p k w)) := by
  rw [surfaceTrace, ContinuousLinearMap.comp_apply, normalVelocityTrace_inclusion,
    stateInclusion_velocity]

/-- Carrier of the paired derivative: a state and a surface phase vector. -/
abbrev MassState (p : Point) (k : Frequency) := WithLp 2 (X p k × PhaseVector)

/-- Graph inclusion `w ↦ (w, √m τ w)` of the added mass `m`. For `m < 0` the root
vanishes and the inclusion is the plain one; every theorem below takes `0 ≤ m`. -/
def massInclusion (p : Point) (k : Frequency) (m : ℝ) : W p k →L[ℝ] MassState p k :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (X p k) PhaseVector).symm.toContinuousLinearMap.comp
    ((stateInclusion p k).prod (Real.sqrt m • surfaceTrace p k))

/-- State component of the graph inclusion. -/
theorem massInclusion_fst (p : Point) (k : Frequency) (m : ℝ) (w : W p k) :
    (massInclusion p k m w).fst = stateInclusion p k w := rfl

/-- Trace component of the graph inclusion. -/
theorem massInclusion_snd (p : Point) (k : Frequency) (m : ℝ) (w : W p k) :
    (massInclusion p k m w).snd = Real.sqrt m • surfaceTrace p k w := rfl

/-- Mass form of the paired derivative. -/
def massPivot (p : Point) (k : Frequency) (m : ℝ) : W p k →L[ℝ] StrongDual ℝ (W p k) :=
  FreeSurfaceHilbertTimeRegularization.formPivot (massInclusion p k m)

private theorem massPivot_split (p : Point) (k : Frequency) (m : ℝ) (v w : W p k) :
    massPivot p k m v w = inner ℝ (stateInclusion p k v) (stateInclusion p k w) +
      inner ℝ (Real.sqrt m • surfaceTrace p k v) (Real.sqrt m • surfaceTrace p k w) := rfl

/-- The mass form is the state pairing plus `m` times the trace pairing. -/
theorem massPivot_apply (p : Point) (k : Frequency) {m : ℝ} (mass : 0 ≤ m) (v w : W p k) :
    massPivot p k m v w = inner ℝ (stateInclusion p k v) (stateInclusion p k w) +
      m * inner ℝ (surfaceTrace p k v) (surfaceTrace p k w) := by
  rw [massPivot_split, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    Real.mul_self_sqrt mass]

/-- The mass form is the plain form pivot plus the added-mass normal load of the trace. -/
theorem massPivot_eq (p : Point) (k : Frequency) {m : ℝ} (mass : 0 ≤ m) (v : W p k) :
    massPivot p k m v =
      formPivot p k v + m • momentumInsert p k (normalLoad p k (surfaceTrace p k v)) := by
  ext w
  rw [massPivot_apply p k mass, add_apply, FreeSurfaceModeWeakEnergy.formPivot_apply, smul_apply,
    momentumInsert_apply, normalLoad_apply, smul_eq_mul]
  rfl

/-- Weak time derivative paired through the mass form. -/
abbrev HasMassTimeDerivative (p : Point) (k : Frequency) (m a b : ℝ) (u : ℝ → W p k)
    (g : ℝ → StrongDual ℝ (W p k)) : Prop :=
  FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative (massInclusion p k m) a b u g

/-- The paired derivative tested against compactly supported smooth functions. -/
theorem hasMassTimeDerivative_iff (p : Point) (k : Frequency) (m a b : ℝ) (u : ℝ → W p k)
    (g : ℝ → StrongDual ℝ (W p k)) :
    HasMassTimeDerivative p k m a b u g ↔
      ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
        (∫ t, deriv θ t • massPivot p k m (u t) ∂timeMeasure a b) =
          -(∫ t, θ t • g t ∂timeMeasure a b) := Iff.rfl

/-- Without added mass the paired derivative is the plain one. -/
theorem hasMassTimeDerivative_zero (p : Point) (k : Frequency) (a b : ℝ) (u : ℝ → W p k)
    (g : ℝ → StrongDual ℝ (W p k)) :
    HasMassTimeDerivative p k 0 a b u g ↔ HasWeakTimeDerivative p k a b u g := by
  have same : massPivot p k 0 = formPivot p k := by
    ext v w
    rw [massPivot_apply p k le_rfl, zero_mul, add_zero, FreeSurfaceModeWeakEnergy.formPivot_apply]
  rw [hasMassTimeDerivative_iff, FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff, same]

/-! Energy of the paired problem. -/

/-- Every weak solution of the paired problem has a unique continuous state
representative; its energy `‖U‖ ^ 2 + m ‖τ U‖ ^ 2`, the mass energy with no
stored weight, changes by twice the action of the derivative on the solution. -/
theorem mass_energy_representative (p : Point) (k : Frequency) {a b m : ℝ} (hab : a < b)
    (mass : 0 ≤ m) {u : ℝ → W p k} {g : ℝ → StrongDual ℝ (W p k)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasMassTimeDerivative p k m a b u g) :
    ∃ U : ℝ → X p k, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        massEnergy p k m 0 (U t) - massEnergy p k m 0 (U s) = 2 * ∫ x in s..t, g x (u x)) ∧
      (∀ V : ℝ → X p k, ContinuousOn V (Icc a b) →
        (V =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) → EqOn V U (Icc a b)) := by
  obtain ⟨Q, continuousQ, aeQ, energyQ, _⟩ :=
    FreeSurfaceHilbertWeakEnergy.weak_energy_representative (massInclusion p k m) hab hu hg weak
  let U : ℝ → X p k := fun t => WithLp.fstL 2 ℝ (X p k) PhaseVector (Q t)
  have continuousU : ContinuousOn U (Icc a b) :=
    (WithLp.fstL 2 ℝ (X p k) PhaseVector).continuous.comp_continuousOn continuousQ
  have aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t) := by
    filter_upwards [aeQ] with t ht
    change (Q t).fst = _
    rw [ht, massInclusion_fst]
  have continuousSnd : ContinuousOn (fun t => (Q t).snd) (Icc a b) :=
    (WithLp.sndL 2 ℝ (X p k) PhaseVector).continuous.comp_continuousOn continuousQ
  have continuousTrace : ContinuousOn
      (fun t => Real.sqrt m • normalTrace p k (velocity p k (U t))) (Icc a b) :=
    ((normalTrace p k).continuous.comp_continuousOn
      ((velocity p k).continuous.comp_continuousOn continuousU)).const_smul (Real.sqrt m)
  have traceSame : EqOn (fun t => (Q t).snd)
      (fun t => Real.sqrt m • normalTrace p k (velocity p k (U t))) (Icc a b) := by
    apply Measure.eqOn_Icc_of_ae_eq volume hab.ne _ continuousSnd continuousTrace
    change ∀ᵐ t ∂timeMeasure a b, _
    filter_upwards [aeQ, aeU] with t hQ hU
    rw [hU, hQ, massInclusion_snd, surfaceTrace_inclusion]
  have norm (t : ℝ) (ht : t ∈ Icc a b) : ‖Q t‖ ^ 2 = massEnergy p k m 0 (U t) := by
    have snd := traceSame ht
    simp only at snd
    rw [WithLp.prod_norm_sq_eq_of_L2, snd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt mass, massEnergy, storedEnergy, zero_mul, add_zero]
    rfl
  refine ⟨U, continuousU, aeU, fun s hs t ht => ?_, fun V continuousV aeV =>
    FreeSurfaceHilbertWeakEnergy.continuous_representative_unique (stateInclusion p k) hab u V U
      continuousV continuousU aeV aeU⟩
  rw [← norm t ht, ← norm s hs]
  exact energyQ s hs t ht

/-- Energy identity of every weak solution of the paired forced problem, in the
normalisation of `‖U‖ ^ 2`, twice the physical energy:
`(‖U‖ ^ 2 + m ‖τ U‖ ^ 2)(t) - (‖U‖ ^ 2 + m ‖τ U‖ ^ 2)(s) = 2 ∫ (f v - ‖v‖ ^ 2)`. -/
theorem mass_weak_energy (p : Point) (k : Frequency) {a b m : ℝ} (hab : a < b) (mass : 0 ≤ m)
    {f : ℝ → StrongDual ℝ (V p k)} {u : ℝ → W p k}
    (hf : MemLp f 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasMassTimeDerivative p k m a b u (evolutionRhs p k f u)) :
    ∃ U : ℝ → X p k, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        massEnergy p k m 0 (U t) - massEnergy p k m 0 (U s) =
          2 * ∫ x in s..t, (f x (formVelocity p k (u x)) - ‖formVelocity p k (u x)‖ ^ 2)) ∧
      (∀ V : ℝ → X p k, ContinuousOn V (Icc a b) →
        (V =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) → EqOn V U (Icc a b)) := by
  obtain ⟨U, continuousU, aeU, energy, unique⟩ := mass_energy_representative p k hab mass hu
    (FreeSurfaceModeWeakSolution.evolutionRhs_memL2 p k hf hu) weak
  refine ⟨U, continuousU, aeU, fun s hs t ht => ?_, unique⟩
  rw [energy s hs t ht]
  congr 2
  funext x
  simp only [evolutionRhs, sub_apply, momentumInsert_apply, coupledForm_self]

/-! Height under the paired derivative. -/

/-- Height part of a form. -/
private def heightPart (p : Point) (k : Frequency) : W p k →L[ℝ] W p k :=
  (PiLp.continuousLinearEquiv 2 ℝ (FormComponent p k)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun | false => 0 | true => formHeightEnergy p k))

private theorem formVelocity_heightPart (p : Point) (k : Frequency) (w : W p k) :
    formVelocity p k (heightPart p k w) = 0 := rfl

private theorem formHeightEnergy_heightPart (p : Point) (k : Frequency) (w : W p k) :
    formHeightEnergy p k (heightPart p k w) = formHeightEnergy p k w := rfl

private theorem heightPart_heightPart (p : Point) (k : Frequency) (w : W p k) :
    heightPart p k (heightPart p k w) = heightPart p k w :=
  form_ext p k rfl rfl

private theorem stateInclusion_heightPart (p : Point) (k : Frequency) (w : W p k) :
    stateInclusion p k (heightPart p k w) = energyHeightInsert p k (formHeightEnergy p k w) := by
  rw [energyHeightInsert_apply]
  apply state_ext p k
  · rw [stateInclusion_velocity, formVelocity_heightPart, map_zero]
    rfl
  · rfl

/-- The mass form does not see the height part. -/
private theorem massPivot_heightPart (p : Point) (k : Frequency) (m : ℝ) (v w : W p k) :
    massPivot p k m v (heightPart p k w) = formPivot p k (heightPart p k v) w := by
  have zero : surfaceTrace p k (heightPart p k w) = 0 := by
    rw [surfaceTrace, ContinuousLinearMap.comp_apply, formVelocity_heightPart, map_zero]
  rw [massPivot_split, zero, smul_zero, inner_zero_right, add_zero,
    FreeSurfaceModeWeakEnergy.formPivot_apply]
  simp only [state_inner, stateInclusion_velocity, stateInclusion_heightEnergy,
    formVelocity_heightPart, formHeightEnergy_heightPart, map_zero, inner_zero_left,
    inner_zero_right]

/-- Precomposition with the height part. -/
private def heightDual (p : Point) (k : Frequency) :
    StrongDual ℝ (W p k) →L[ℝ] StrongDual ℝ (W p k) :=
  (ContinuousLinearMap.compL ℝ (W p k) (W p k) ℝ).flip (heightPart p k)

private theorem heightDual_apply (p : Point) (k : Frequency) (ℓ : StrongDual ℝ (W p k))
    (w : W p k) : heightDual p k ℓ w = ℓ (heightPart p k w) := rfl

private theorem continuous_memL2 {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (continuous : Continuous f) (a b : ℝ) : MemLp f 2 (timeMeasure a b) := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous.continuousOn
  refine (memLp_const C).mono' continuous.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact bound t ht

/-- The height part of a paired weak solution is a plain weak solution of the
tested derivative. -/
private theorem mass_weak_heightPart (p : Point) (k : Frequency) {a b m : ℝ}
    {u : ℝ → W p k} {g : ℝ → StrongDual ℝ (W p k)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasMassTimeDerivative p k m a b u g) :
    HasWeakTimeDerivative p k a b (fun t => heightPart p k (u t))
      (fun t => heightDual p k (g t)) := by
  apply (FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff p k a b _ _).mpr
  intro θ smooth compact support
  have hθ := continuous_memL2 smooth.continuous a b
  have hdθ := continuous_memL2 (smooth.continuous_deriv (by norm_num)) a b
  have pivotIntegrable : Integrable (fun t => deriv θ t • massPivot p k m (u t))
      (timeMeasure a b) :=
    memLp_one_iff_integrable.mp
      (show MemLp (fun t => deriv θ t • massPivot p k m (u t)) 1 (timeMeasure a b) from
        ((massPivot p k m).comp_memLp' hu).smul hdθ)
  have dual : Integrable (fun t => θ t • g t) (timeMeasure a b) :=
    memLp_one_iff_integrable.mp
      (show MemLp (fun t => θ t • g t) 1 (timeMeasure a b) from hg.smul hθ)
  have pivots : (fun t => deriv θ t • formPivot p k (heightPart p k (u t))) =
      fun t => heightDual p k (deriv θ t • massPivot p k m (u t)) := by
    funext t
    rw [map_smul]
    congr 1
    ext w
    exact (massPivot_heightPart p k m (u t) w).symm
  have duals : (fun t => θ t • heightDual p k (g t)) = fun t => heightDual p k (θ t • g t) := by
    funext t
    rw [map_smul]
  rw [pivots, duals, (heightDual p k).integral_comp_comm pivotIntegrable,
    (heightDual p k).integral_comp_comm dual,
    (hasMassTimeDerivative_iff p k m a b u g).mp weak θ smooth compact support, map_neg]

/-- Height energy of a paired weak solution: its rate is the derivative tested
on the height part. -/
private theorem mass_height_energy (p : Point) (k : Frequency) {a b m : ℝ} (hab : a < b)
    {u : ℝ → W p k} {g : ℝ → StrongDual ℝ (W p k)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasMassTimeDerivative p k m a b u g)
    (U : ℝ → X p k) (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖heightEnergy p k (U t)‖ ^ 2 - ‖heightEnergy p k (U s)‖ ^ 2 =
        2 * ∫ x in s..t, g x (heightPart p k (u x)) := by
  have hPu : MemLp (fun t => heightPart p k (u t)) 2 (timeMeasure a b) :=
    (heightPart p k).comp_memLp' hu
  have hPg : MemLp (fun t => heightDual p k (g t)) 2 (timeMeasure a b) :=
    (heightDual p k).comp_memLp' hg
  obtain ⟨V, _, _, energyV, uniqueV⟩ := FreeSurfaceModeWeakEnergy.weak_energy_representative p k
    hab hPu hPg (mass_weak_heightPart p k hu hg weak)
  have same := uniqueV (fun t => energyHeightInsert p k (heightEnergy p k (U t)))
    ((energyHeightInsert p k).continuous.comp_continuousOn
      ((heightEnergy p k).continuous.comp_continuousOn continuousU))
    (by
      filter_upwards [aeU] with t ht
      rw [ht, stateInclusion_heightPart, stateInclusion_heightEnergy])
  intro s hs t ht
  have identity := energyV s hs t ht
  rw [← same hs, ← same ht] at identity
  simpa only [energyHeightInsert_norm, heightDual_apply, heightPart_heightPart] using identity

private theorem coupledDerivative_heightPart (p : Point) (k : Frequency) (u : ℝ → W p k)
    (F : ℝ → StrongDual ℝ (V p k)) (zeta : ℝ → PhaseVector) (t : ℝ) :
    coupledDerivative p k u F zeta t (heightPart p k (u t)) =
      restoringWeight p k * inner ℝ (physicalHeight p k (stateInclusion p k (u t)))
        (normalTrace p k (velocity p k (stateInclusion p k (u t))) - zeta t) := by
  have kinematic : inner ℝ (physicalKinematicInsert p k (zeta t))
      (stateInclusion p k (heightPart p k (u t))) =
        heightScale p k * inner ℝ (zeta t) (formHeightEnergy p k (u t)) := by
    rw [stateInclusion_heightPart, state_inner, physicalKinematicInsert_apply, encodeState_velocity,
      inner_zero_left, zero_add, energyHeightInsert_apply, heightEnergy_energyState,
      encodeState_heightEnergy, real_inner_smul_left]
  have energy : formHeightEnergy p k (u t) =
      heightScale p k • physicalHeight p k (stateInclusion p k (u t)) := by
    rw [heightEnergy_physicalHeight, stateInclusion_heightEnergy]
  simp only [coupledDerivative, sub_apply, add_apply, neg_apply, coupledForm_apply,
    momentumInsert_apply, pivot_apply, formVelocity_heightPart, formHeightEnergy_heightPart,
    map_zero, inner_zero_right, kinematic]
  rw [energy, energyNormalTrace_apply, stateInclusion_velocity, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, inner_sub_right,
    real_inner_comm (normalTrace p k (inclusion p k (formVelocity p k (u t)))),
    real_inner_comm (zeta t), ← heightScale_sq]
  ring

/-- Height energy under the paired coupled derivative: the height rate is the
surface velocity minus the discrepancy, as for the plain pairing. -/
theorem mass_coupled_height_square (p : Point) (k : Frequency) {a b m : ℝ} (hab : a < b)
    {u : ℝ → W p k} {F : ℝ → StrongDual ℝ (V p k)} {zeta : ℝ → PhaseVector}
    (hu : MemLp u 2 (timeMeasure a b)) (hF : MemLp F 2 (timeMeasure a b))
    (hzeta : MemLp zeta 2 (timeMeasure a b))
    (weak : HasMassTimeDerivative p k m a b u (coupledDerivative p k u F zeta))
    (U : ℝ → X p k) (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖physicalHeight p k (U t)‖ ^ 2 - ‖physicalHeight p k (U s)‖ ^ 2 =
        2 * ∫ x in s..t, inner ℝ (physicalHeight p k (U x))
          (normalTrace p k (velocity p k (U x)) - zeta x) := by
  have weight := restoringWeight_pos p k
  have identity := mass_height_energy p k hab hu
    (coupledDerivative_memL2 p k a b u F zeta hu hF hzeta) weak U continuousU aeU
  intro s hs t ht
  have energy := identity s hs t ht
  have agree : ∀ᵐ x, x ∈ uIoc s t → coupledDerivative p k u F zeta x (heightPart p k (u x)) =
      restoringWeight p k * inner ℝ (physicalHeight p k (U x))
        (normalTrace p k (velocity p k (U x)) - zeta x) := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp aeU] with x hx member
    rw [hx (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht) member), coupledDerivative_heightPart]
  rw [intervalIntegral.integral_congr_ae agree, intervalIntegral.integral_const_mul,
    ← physicalHeight_norm_sq, ← physicalHeight_norm_sq] at energy
  apply mul_left_cancel₀ weight.ne'
  linarith

/-- Kinematics of the paired forced problem in square form: the height rate is
the surface velocity. -/
theorem mass_height_square (p : Point) (k : Frequency) {a b m : ℝ} (hab : a < b)
    {f : ℝ → StrongDual ℝ (V p k)} {u : ℝ → W p k}
    (hf : MemLp f 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasMassTimeDerivative p k m a b u (evolutionRhs p k f u))
    (U : ℝ → X p k) (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖physicalHeight p k (U t)‖ ^ 2 - ‖physicalHeight p k (U s)‖ ^ 2 =
        2 * ∫ x in s..t,
          inner ℝ (physicalHeight p k (U x)) (normalTrace p k (velocity p k (U x))) := by
  have same : evolutionRhs p k f u = coupledDerivative p k u f 0 := by
    funext t
    simp only [evolutionRhs, coupledDerivative, Pi.zero_apply, map_zero, sub_zero]
    abel
  rw [same] at weak
  have height := mass_coupled_height_square p k hab hu hf MemLp.zero weak U continuousU aeU
  simpa only [Pi.zero_apply, sub_zero] using height

/-! Tube from an energy balance. -/

/-- If an energy `E` grows on every subinterval at most by twice
`ρ + κ E + c √E`, its root grows by `exp κ`: `ρ` enters under the root and `c`
linearly. -/
theorem balance_root_bound {a b κ : ℝ} (rate : 0 ≤ κ) (E ρ c : ℝ → ℝ)
    (continuousE : ContinuousOn E (Icc a b)) (nonnegativeE : ∀ t ∈ Icc a b, 0 ≤ E t)
    (nonnegativeρ : ∀ t, 0 ≤ ρ t) (nonnegativeC : ∀ t, 0 ≤ c t)
    (hρ : Integrable ρ (timeMeasure a b)) (hc : Integrable c (timeMeasure a b))
    (balance : ∀ s ∈ Icc a b, ∀ x ∈ Icc a b, s ≤ x →
      E x - E s ≤ 2 * ∫ y in s..x, (ρ y + κ * E y + c y * Real.sqrt (E y))) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      Real.sqrt (E t) ≤ Real.exp (κ * (t - s)) *
        (Real.sqrt (E s + 2 * ∫ x in s..t, ρ x) +
          ∫ x in s..t, Real.exp (-(κ * (x - s))) * c x) := by
  intro s hs t ht order
  have sub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have ρInterval := intervalIntegrable_of_time hρ hs ht
  have cInterval := intervalIntegrable_of_time hc hs ht
  have nonnegativeIntegral : 0 ≤ ∫ x in s..t, ρ x :=
    intervalIntegral.integral_nonneg_of_forall order nonnegativeρ
  apply scalar_growth_comparison order rate (fun x => Real.sqrt (E x)) c
    ((continuousE.mono sub).sqrt) (fun _ => Real.sqrt_nonneg _) nonnegativeC cInterval
    (add_nonneg (nonnegativeE s hs) (mul_nonneg (by norm_num) nonnegativeIntegral))
  intro x hx
  have inside : x ∈ Icc a b := sub hx
  have small : Icc s x ⊆ Icc a b := Icc_subset_Icc hs.1 inside.2
  have ρSmall := intervalIntegrable_of_time hρ hs inside
  have cSmall := intervalIntegrable_of_time hc hs inside
  have continuousSmall : ContinuousOn (fun y => Real.sqrt (E y)) (uIcc s x) := by
    rw [uIcc_of_le hx.1]
    exact (continuousE.mono small).sqrt
  have product : IntervalIntegrable (fun y => c y * Real.sqrt (E y)) volume s x :=
    cSmall.mul_continuousOn continuousSmall
  have growth : IntervalIntegrable (fun y => κ * Real.sqrt (E y) ^ 2) volume s x :=
    (continuousOn_const.mul (continuousSmall.pow 2)).intervalIntegrable
  have squared : ∀ y ∈ Icc a b, Real.sqrt (E y) ^ 2 = E y :=
    fun y hy => Real.sq_sqrt (nonnegativeE y hy)
  have rewrite : (∫ y in s..x, (ρ y + κ * E y + c y * Real.sqrt (E y))) =
      (∫ y in s..x, ρ y) + ∫ y in s..x, (κ * Real.sqrt (E y) ^ 2 + c y * Real.sqrt (E y)) := by
    rw [← intervalIntegral.integral_add ρSmall (growth.add product)]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.1] at hy
    simp only [squared y (small hy)]
    ring
  have prefixρ := intervalIntegral.integral_mono_interval (a := s) (b := x) (c := s) (d := t)
    le_rfl hx.1 hx.2 (ae_of_all _ nonnegativeρ) ρInterval
  have step := balance s hs x inside hx.1
  rw [rewrite] at step
  rw [squared x inside]
  linarith

/-! State tube of the paired problem. -/

/-- State tube of every weak solution of the paired problem under the three-term
air law and residual forcing, in the energy with the stiffness `Hs` and the
added mass `m` stored. The gyroscopic term costs nothing; the remainder law is
paid at the stored rate of `massTrace C₀ m`; the kinetic forcing enters at
factor one. No time regularity of the surface velocity is assumed. -/
theorem mass_weak_state_bound (p : Point) (k : Frequency) {a b C₀ : ℝ} (ordered : a < b)
    (positive : 0 < C₀) (trace : ∀ v : H p k, ‖normalTrace p k v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2)
    {m Hs : ℝ} (Hc G β Γ : ℝ) (mass : 0 ≤ m) (floor : 0 < restoringWeight p k + Hs)
    {u : ℝ → W p k} {h : ℝ → H p k} {r : ℝ → StrongDual ℝ (V p k)} (U : ℝ → X p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hr : MemLp r 2 (timeMeasure a b))
    (weak : HasMassTimeDerivative p k m a b u
      (evolutionRhs p k (portLoad p k h r (fun t => airLoad p k Hc G β Γ (u t))) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      Real.sqrt (massEnergy p k m Hs (U t)) ≤
        Real.exp (storedRate p k (massTrace C₀ m) Hs Hc G β * (t - s)) *
          (Real.sqrt (massEnergy p k m Hs (U s) + (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) +
            ∫ x in s..t,
              Real.exp (-(storedRate p k (massTrace C₀ m) Hs Hc G β * (x - s))) * ‖h x‖) := by
  set κ := storedRate p k (massTrace C₀ m) Hs Hc G β with hκ
  have hAir : MemLp (fun t => airLoad p k Hc G β Γ (u t)) 2 (timeMeasure a b) :=
    (airLoad p k Hc G β Γ).comp_memLp' hu
  have hf := portLoad_memL2 p k hh hr hAir
  obtain ⟨Q, _, _, energyQ, unique⟩ := mass_weak_energy p k ordered mass hf hu weak
  have same := unique U continuousU aeU
  have height := mass_height_square p k ordered hf hu weak U continuousU aeU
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
  have velocityBound (y : ℝ) : ‖velocity p k (U y)‖ ≤ Real.sqrt (E y) := by
    apply (le_abs_self _).trans (Real.abs_le_sqrt _)
    have expanded := massEnergy_eq p k m Hs (U y)
    change E y = _ at expanded
    nlinarith [mul_nonneg mass (sq_nonneg ‖normalTrace p k (velocity p k (U y))‖),
      mul_nonneg floor.le (sq_nonneg ‖physicalHeight p k (U y)‖)]
  have workIntegrable := FreeSurfaceModeWeakEnergy.forcing_work_integrable p k hf hu
  have dissipation := FreeSurfaceModeWeakEnergy.dissipation_integrable p k hu
  have rIntegrable : Integrable (fun y => ‖r y‖ ^ 2 / 4) (timeMeasure a b) :=
    hr.norm.integrable_sq.div_const 4
  have hIntegrable : Integrable (fun y => ‖h y‖) (timeMeasure a b) :=
    hh.norm.integrable one_le_two
  have bound := balance_root_bound (storedRate_nonneg p k (massTrace C₀ m) Hs Hc G β) E (fun y => ‖r y‖ ^ 2 / 4)
    (fun y => ‖h y‖) continuousE (fun y _ => nonnegativeE y) (fun _ => by positivity)
    (fun _ => norm_nonneg _) rIntegrable hIntegrable (by
      intro s hs x hx order
      have small : Icc s x ⊆ Icc a b := Icc_subset_Icc hs.1 hx.2
      have identity := energyQ s hs x hx
      rw [← same hs, ← same hx] at identity
      have heightId := height s hs x hx
      change ‖η x‖ ^ 2 - ‖η s‖ ^ 2 = 2 * ∫ y in s..x, inner ℝ (η y) (τ y) at heightId
      have workSmall := intervalIntegrable_of_time workIntegrable hs hx
      have dissipationSmall := intervalIntegrable_of_time dissipation hs hx
      have reactive : IntervalIntegrable (fun y => Hs * inner ℝ (η y) (τ y)) volume s x :=
        (continuousOn_const.mul ((continuousη.mono small).inner
          (continuousτ.mono small))).intervalIntegrable_of_Icc order
      have rSmall := intervalIntegrable_of_time rIntegrable hs hx
      have hSmall := intervalIntegrable_of_time hIntegrable hs hx
      have continuousRoot : ContinuousOn (fun y => Real.sqrt (E y)) (uIcc s x) := by
        rw [uIcc_of_le order]
        exact (continuousE.mono small).sqrt
      have upper : IntervalIntegrable
          (fun y => ‖r y‖ ^ 2 / 4 + κ * E y + ‖h y‖ * Real.sqrt (E y)) volume s x :=
        (rSmall.add ((continuousOn_const.mul (continuousE.mono small)).intervalIntegrable_of_Icc
          order)).add (hSmall.mul_continuousOn continuousRoot)
      have lower := (workSmall.sub dissipationSmall).add reactive
      have agree : U =ᵐ[volume.restrict (Icc s x)] fun y => stateInclusion p k (u y) :=
        ae_restrict_of_ae_restrict_of_subset small aeU
      have pointwise : (fun y =>
          (portLoad p k h r (fun t => airLoad p k Hc G β Γ (u t)) y (formVelocity p k (u y)) -
            ‖formVelocity p k (u y)‖ ^ 2) + Hs * inner ℝ (η y) (τ y))
          ≤ᵐ[volume.restrict (Icc s x)]
            fun y => ‖r y‖ ^ 2 / 4 + κ * E y + ‖h y‖ * Real.sqrt (E y) := by
        filter_upwards [agree] with y hy
        have remainder := mass_work_le p k positive mass trace Hc G β Γ floor (u y)
        rw [gyro_work_zero, ← hy] at remainder
        have air : airLoad p k Hc G β Γ (u y) (formVelocity p k (u y)) =
            -Hs * inner ℝ (η y) (τ y) + windLoad p k (Hc - Hs) G β (u y) (formVelocity p k (u y)) := by
          rw [gyro_work_zero, windLoad_shift p k Hs, normalVelocityTrace_inclusion,
            ← stateInclusion_velocity, ← hy]
        have residual : r y (formVelocity p k (u y)) ≤ ‖r y‖ * ‖formVelocity p k (u y)‖ :=
          (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (r y).le_opNorm _)
        have kinetic : kineticLoad p k (h y) (formVelocity p k (u y)) ≤
            ‖h y‖ * Real.sqrt (E y) := by
          rw [kineticLoad_apply, ← stateInclusion_velocity, ← hy]
          exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (velocityBound y) (norm_nonneg _)))
        simp only [portLoad, mixedLoad, add_apply]
        rw [air]
        nlinarith [sq_nonneg (‖formVelocity p k (u y)‖ - ‖r y‖ / 2)]
      have comparison := intervalIntegral.integral_mono_ae_restrict order lower upper pointwise
      rw [intervalIntegral.integral_add (workSmall.sub dissipationSmall) reactive,
        intervalIntegral.integral_const_mul] at comparison
      have split (y : ℝ) : E y = massEnergy p k m 0 (U y) + Hs * ‖η y‖ ^ 2 := by
        simp only [E, massEnergy, storedEnergy, η]
        ring
      have scaled : Hs * (‖η x‖ ^ 2 - ‖η s‖ ^ 2) =
          Hs * (2 * ∫ y in s..x, inner ℝ (η y) (τ y)) := by rw [heightId]
      rw [← hκ, split x, split s]
      linarith)
  intro s hs t ht order
  have result := bound s hs t ht order
  have half : 2 * ∫ x in s..t, ‖r x‖ ^ 2 / 4 = (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2 := by
    rw [intervalIntegral.integral_div]
    ring
  rw [half] at result
  exact result

/-! The plain problem under the added-mass load. -/

/-- Phase component as a functional. -/
private def phase (i : Fin 2) : PhaseVector →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i

private theorem phase_apply (i : Fin 2) (v : PhaseVector) : phase i v = v i := rfl

/-- Integration by parts against a primitive: for a test `θ` vanishing at the
ends and `τ = τ a + ∫ α` on `[a, b]`, `∫ θ' τ = -∫ θ α`. -/
private theorem primitive_parts {a b : ℝ} (ordered : a < b) {θ : ℝ → ℝ}
    (smooth : ContDiff ℝ ∞ θ) (atA : θ a = 0) (atB : θ b = 0) {τ α : ℝ → PhaseVector}
    (continuousτ : ContinuousOn τ (Icc a b)) (integrable : Integrable α (timeMeasure a b))
    (primitive : ∀ t ∈ Icc a b, τ t = τ a + ∫ y in a..t, α y) :
    (∫ t, deriv θ t • τ t ∂timeMeasure a b) = -∫ t, θ t • α t ∂timeMeasure a b := by
  have interval : IntervalIntegrable α volume a b :=
    intervalIntegrable_of_time integrable ⟨le_rfl, ordered.le⟩ ⟨ordered.le, le_rfl⟩
  have continuousθ' : Continuous (deriv θ) := smooth.continuous_deriv (by norm_num)
  have left : IntervalIntegrable (fun t => deriv θ t • τ t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ordered.le]
    exact continuousθ'.continuousOn.smul continuousτ
  have right : IntervalIntegrable (fun t => θ t • α t) volume a b :=
    interval.continuousOn_smul smooth.continuous.continuousOn
  change (∫ t in Icc a b, deriv θ t • τ t) = -∫ t in Icc a b, θ t • α t
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ordered.le, ← intervalIntegral.integral_of_le ordered.le]
  ext i
  have componentL := (phase i).intervalIntegral_comp_comm left
  have componentR := (phase i).intervalIntegral_comp_comm right
  simp only [phase_apply, PiLp.smul_apply, smul_eq_mul] at componentL componentR
  rw [PiLp.neg_apply, ← componentL, ← componentR]
  have αi : IntervalIntegrable (fun t => α t i) volume a b :=
    ⟨(phase i).integrable_comp interval.1, (phase i).integrable_comp interval.2⟩
  let F : ℝ → ℝ := fun t => τ a i + ∫ y in a..t, α y i
  have absoluteF : AbsolutelyContinuousOnInterval F a b :=
    (contDiffOn_const (c := τ a i)).absolutelyContinuousOnInterval.fun_add
      (αi.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp))
  have absoluteθ : AbsolutelyContinuousOnInterval θ a b :=
    (smooth.of_le (by norm_num)).contDiffOn.absolutelyContinuousOnInterval
  have parts := absoluteθ.integral_deriv_mul_eq_sub absoluteF
  rw [atA, atB, zero_mul, zero_mul, sub_zero] at parts
  have sameF : ∀ t ∈ Icc a b, F t = τ t i := by
    intro t ht
    have inside : IntervalIntegrable α volume a t :=
      interval.mono_set (by
        rw [uIcc_of_le ordered.le, uIcc_of_le ht.1]
        exact Icc_subset_Icc le_rfl ht.2)
    have commute := (phase i).intervalIntegral_comp_comm inside
    simp only [phase_apply] at commute
    rw [primitive t ht, PiLp.add_apply, ← commute]
  have derivative : ∀ᵐ y, y ∈ uIoc a b →
      deriv θ y * F y + θ y * deriv F y = deriv θ y * τ y i + θ y * α y i := by
    filter_upwards [αi.ae_hasDerivAt_integral] with y hy member
    have inside : y ∈ uIcc a b := uIoc_subset_uIcc member
    have slope : deriv F y = α y i := ((hy inside a (by simp)).const_add (τ a i)).deriv
    rw [slope, sameF y (by rwa [uIcc_of_le ordered.le] at inside)]
  have continuousL : IntervalIntegrable (fun t => deriv θ t * τ t i) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ordered.le]
    exact continuousθ'.continuousOn.mul ((phase i).continuous.comp_continuousOn continuousτ)
  have productR : IntervalIntegrable (fun t => θ t * α t i) volume a b :=
    αi.continuousOn_mul smooth.continuous.continuousOn
  rw [intervalIntegral.integral_congr_ae derivative,
    intervalIntegral.integral_add continuousL productR] at parts
  linarith

/-- A solution of the plain problem under the added-mass load `-m α` of a
square-integrable surface acceleration `α` solves the paired problem with that
load removed. -/
theorem mass_weak_of_regular_load (p : Point) (k : Frequency) {a b m : ℝ} (ordered : a < b)
    (mass : 0 ≤ m) {u : ℝ → W p k} {f : ℝ → StrongDual ℝ (V p k)} {α : ℝ → PhaseVector}
    (U : ℝ → X p k) (hu : MemLp u 2 (timeMeasure a b)) (hf : MemLp f 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (fun t => f t + addedMassLoad p k m α t) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (surface : SurfaceVelocityH1 p k a b U α) :
    HasMassTimeDerivative p k m a b u (evolutionRhs p k f u) := by
  apply (hasMassTimeDerivative_iff p k m a b u _).mpr
  intro θ smooth compact support
  have atA : θ a = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl a) (support h).1)
  have atB : θ b = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl b) (support h).2)
  let L : PhaseVector →L[ℝ] StrongDual ℝ (W p k) := m • (momentumInsert p k).comp (normalLoad p k)
  have hθ := continuous_memL2 smooth.continuous a b
  have hdθ := continuous_memL2 (smooth.continuous_deriv (by norm_num)) a b
  have pivotIntegrable : Integrable (fun t => deriv θ t • formPivot p k (u t)) (timeMeasure a b) :=
    memLp_one_iff_integrable.mp
      (show MemLp (fun t => deriv θ t • formPivot p k (u t)) 1 (timeMeasure a b) from
        ((formPivot p k).comp_memLp' hu).smul hdθ)
  have traceIntegrable : Integrable (fun t => deriv θ t • surfaceTrace p k (u t))
      (timeMeasure a b) :=
    memLp_one_iff_integrable.mp
      (show MemLp (fun t => deriv θ t • surfaceTrace p k (u t)) 1 (timeMeasure a b) from
        ((surfaceTrace p k).comp_memLp' hu).smul hdθ)
  have rhsIntegrable : Integrable (fun t => θ t • evolutionRhs p k f u t) (timeMeasure a b) :=
    memLp_one_iff_integrable.mp
      (show MemLp (fun t => θ t • evolutionRhs p k f u t) 1 (timeMeasure a b) from
        (FreeSurfaceModeWeakSolution.evolutionRhs_memL2 p k hf hu).smul hθ)
  have accelerationIntegrable : Integrable (fun t => θ t • α t) (timeMeasure a b) :=
    memLp_one_iff_integrable.mp
      (show MemLp (fun t => θ t • α t) 1 (timeMeasure a b) from surface.1.smul hθ)
  have pivots : (fun t => deriv θ t • massPivot p k m (u t)) =
      fun t => deriv θ t • formPivot p k (u t) + L (deriv θ t • surfaceTrace p k (u t)) := by
    funext t
    rw [massPivot_eq p k mass, smul_add, map_smul]
    rfl
  have duals : (fun t => θ t • evolutionRhs p k (fun t => f t + addedMassLoad p k m α t) u t) =
      fun t => θ t • evolutionRhs p k f u t - L (θ t • α t) := by
    funext t
    rw [map_smul, ← smul_sub]
    congr 1
    ext w
    simp only [evolutionRhs, addedMassLoad, sub_apply, momentumInsert_apply, add_apply,
      smul_apply, L, ContinuousLinearMap.comp_apply, neg_smul, neg_apply, smul_eq_mul]
    ring
  have continuousτ : ContinuousOn (fun t => normalTrace p k (velocity p k (U t))) (Icc a b) :=
    (normalTrace p k).continuous.comp_continuousOn
      ((velocity p k).continuous.comp_continuousOn continuousU)
  have traceAE : (fun t => deriv θ t • surfaceTrace p k (u t)) =ᵐ[timeMeasure a b]
      fun t => deriv θ t • normalTrace p k (velocity p k (U t)) := by
    filter_upwards [aeU] with t ht
    rw [surfaceTrace_inclusion, ← ht]
  have parts := primitive_parts ordered smooth atA atB continuousτ
    (surface.1.integrable one_le_two) surface.2
  have plain := (FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff p k a b _ _).mp weak θ
    smooth compact support
  rw [duals, integral_sub rhsIntegrable (L.integrable_comp accelerationIntegrable),
    L.integral_comp_comm accelerationIntegrable] at plain
  rw [pivots, integral_add pivotIntegrable (L.integrable_comp traceIntegrable),
    L.integral_comp_comm traceIntegrable, integral_congr_ae traceAE, parts, map_neg, plain]
  abel

/-- The bridge for the three-term air law: under the surface-velocity premise a
solution of the plain problem of `mass_wind_state_bound` solves the paired
problem, to which `mass_weak_state_bound` applies without that premise. -/
theorem mass_weak_of_regular (p : Point) (k : Frequency) {a b m : ℝ} (ordered : a < b)
    (mass : 0 ≤ m) (Hc G β Γ : ℝ) {u : ℝ → W p k} {h : ℝ → H p k}
    {r : ℝ → StrongDual ℝ (V p k)} {α : ℝ → PhaseVector} (U : ℝ → X p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hr : MemLp r 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (portLoad p k h r
        (fun t => airLoad p k Hc G β Γ (u t) + addedMassLoad p k m α t)) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (surface : SurfaceVelocityH1 p k a b U α) :
    HasMassTimeDerivative p k m a b u
      (evolutionRhs p k (portLoad p k h r (fun t => airLoad p k Hc G β Γ (u t))) u) := by
  have hAir : MemLp (fun t => airLoad p k Hc G β Γ (u t)) 2 (timeMeasure a b) :=
    (airLoad p k Hc G β Γ).comp_memLp' hu
  have loads : portLoad p k h r
      (fun t => airLoad p k Hc G β Γ (u t) + addedMassLoad p k m α t) =
        fun t => portLoad p k h r (fun t => airLoad p k Hc G β Γ (u t)) t +
          addedMassLoad p k m α t := by
    funext t
    simp only [portLoad, add_assoc]
  rw [loads] at weak
  exact mass_weak_of_regular_load p k ordered mass U hu (portLoad_memL2 p k hh hr hAir) weak
    continuousU aeU surface

end
end Navier.Semantics.FreeSurfaceModeAirPairing
