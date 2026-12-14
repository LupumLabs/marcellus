import Navier.Semantics.FreeSurfaceModalPortStability
import Navier.Semantics.FreeSurfaceModePortCandidate

/-! Stored wind energy with a kinematic discrepancy channel.

Tested on its height part, the coupled derivative gives the height rate of the
error: surface velocity minus the discrepancy `ζ`. The stored work
`-Hs ⟨η, v⟩` is then the derivative of `-(Hs / 2) ‖η‖ ^ 2` plus `-Hs ⟨η, ζ⟩`;
with the kinematic term `-R ⟨ζ, η⟩` of the coupled derivative the energy
`‖x‖ ^ 2 + Hs ‖η‖ ^ 2` is charged `-(R + Hs) ⟨ζ, η⟩`. The discrepancy enters at
`sqrt (R + Hs)` in place of `sqrt R`; the kinetic channel stays at factor one. -/

namespace Navier.Semantics.FreeSurfaceModalStoredStability

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeTraction FreeSurfaceModeKineticTrace FreeSurfaceModalCandidateStability
open FreeSurfaceModePortStability FreeSurfaceModalPortStability FreeSurfaceModePortCandidate
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative formPivot)
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

noncomputable section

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

private theorem formPivot_heightPart (p : Point) (k : Frequency) (v w : W p k) :
    formPivot p k (heightPart p k v) w = formPivot p k v (heightPart p k w) := by
  simp only [FreeSurfaceModeWeakEnergy.formPivot_apply, state_inner, stateInclusion_velocity,
    stateInclusion_heightEnergy, formVelocity_heightPart, formHeightEnergy_heightPart, map_zero,
    inner_zero_left, inner_zero_right]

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

/-- The height part of a weak solution is a weak solution of the tested derivative. -/
private theorem weak_heightPart (p : Point) (k : Frequency) {a b : ℝ}
    {u : ℝ → W p k} {g : ℝ → StrongDual ℝ (W p k)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u g) :
    HasWeakTimeDerivative p k a b (fun t => heightPart p k (u t))
      (fun t => heightDual p k (g t)) := by
  apply (FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff p k a b _ _).mpr
  intro θ smooth compact support
  have hθ := continuous_memL2 smooth.continuous a b
  have hdθ := continuous_memL2 (smooth.continuous_deriv (by norm_num)) a b
  have mass : Integrable (fun t => deriv θ t • formPivot p k (u t)) (timeMeasure a b) :=
    memLp_one_iff_integrable.mp
      (show MemLp (fun t => deriv θ t • formPivot p k (u t)) 1 (timeMeasure a b) from
        ((formPivot p k).comp_memLp' hu).smul hdθ)
  have dual : Integrable (fun t => θ t • g t) (timeMeasure a b) :=
    memLp_one_iff_integrable.mp
      (show MemLp (fun t => θ t • g t) 1 (timeMeasure a b) from hg.smul hθ)
  have pivots : (fun t => deriv θ t • formPivot p k (heightPart p k (u t))) =
      fun t => heightDual p k (deriv θ t • formPivot p k (u t)) := by
    funext t
    rw [map_smul]
    congr 1
    ext w
    exact formPivot_heightPart p k (u t) w
  have duals : (fun t => θ t • heightDual p k (g t)) = fun t => heightDual p k (θ t • g t) := by
    funext t
    rw [map_smul]
  rw [pivots, duals, (heightDual p k).integral_comp_comm mass,
    (heightDual p k).integral_comp_comm dual,
    (FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff p k a b _ _).mp weak θ smooth compact
      support, map_neg]

/-- Height energy of a weak solution: its rate is the derivative tested on the height part. -/
private theorem height_energy_identity (p : Point) (k : Frequency) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p k} {g : ℝ → StrongDual ℝ (W p k)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u g)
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
    hab hPu hPg (weak_heightPart p k hu hg weak)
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

/-- Height energy under the coupled derivative: the height rate is the surface
velocity minus the discrepancy. -/
theorem coupled_height_square (p : Point) (k : Frequency) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p k} {F : ℝ → StrongDual ℝ (V p k)} {zeta : ℝ → PhaseVector}
    (hu : MemLp u 2 (timeMeasure a b)) (hF : MemLp F 2 (timeMeasure a b))
    (hzeta : MemLp zeta 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (coupledDerivative p k u F zeta))
    (U : ℝ → X p k) (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖physicalHeight p k (U t)‖ ^ 2 - ‖physicalHeight p k (U s)‖ ^ 2 =
        2 * ∫ x in s..t, inner ℝ (physicalHeight p k (U x))
          (normalTrace p k (velocity p k (U x)) - zeta x) := by
  have weight := restoringWeight_pos p k
  have identity := height_energy_identity p k hab hu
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

private theorem kinematic_inner (p : Point) (k : Frequency) (z : PhaseVector) (x : X p k) :
    inner ℝ (physicalKinematicInsert p k z) x =
      restoringWeight p k * inner ℝ z (physicalHeight p k x) := by
  conv_lhs => rw [← encodeState_decode p k x]
  rw [physicalKinematicInsert_apply, encodeState_inner, inner_zero_left, zero_add]

/-- Pointwise stored pairing: the derivative on the error plus `Hs` times the
height rate against the height. -/
private theorem stored_pairing (p : Point) (k : Frequency) {C₀ : ℝ} (positive : 0 < C₀)
    (trace : ∀ v : H p k, ‖normalTrace p k v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2)
    {Hs : ℝ} (Hc G β : ℝ) (floor : 0 < restoringWeight p k + Hs)
    (w : W p k) (r : StrongDual ℝ (V p k)) (h : H p k) (zeta : PhaseVector) :
    -‖formVelocity p k w‖ ^ 2 +
          (r + kineticLoad p k h + windLoad p k Hc G β w) (formVelocity p k w) -
        inner ℝ (physicalKinematicInsert p k zeta) (stateInclusion p k w) +
      Hs * inner ℝ (physicalHeight p k (stateInclusion p k w))
        (normalTrace p k (velocity p k (stateInclusion p k w)) - zeta) ≤
    ‖r‖ ^ 2 / 4 + (Real.sqrt (restoringWeight p k + Hs) * ‖zeta‖ + ‖h‖) *
        Real.sqrt (storedEnergy p k Hs (stateInclusion p k w)) +
      storedRate p k C₀ Hs Hc G β * storedEnergy p k Hs (stateInclusion p k w) := by
  have remainder := stored_work_le p k positive trace Hc G β floor w
  have stored := storedEnergy_eq p k Hs (stateInclusion p k w)
  have velocitySq := sq_nonneg ‖velocity p k (stateInclusion p k w)‖
  have heightSq := mul_nonneg floor.le (sq_nonneg ‖physicalHeight p k (stateInclusion p k w)‖)
  have velocityBound : ‖velocity p k (stateInclusion p k w)‖ ≤
      Real.sqrt (storedEnergy p k Hs (stateInclusion p k w)) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by rw [stored]; linarith))
  have heightBound : Real.sqrt (restoringWeight p k + Hs) *
      ‖physicalHeight p k (stateInclusion p k w)‖ ≤
        Real.sqrt (storedEnergy p k Hs (stateInclusion p k w)) := by
    apply (le_abs_self _).trans (Real.abs_le_sqrt _)
    rw [mul_pow, Real.sq_sqrt floor.le, stored]
    linarith
  have residual : r (formVelocity p k w) ≤ ‖r‖ * ‖formVelocity p k w‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using r.le_opNorm _)
  have young : -‖formVelocity p k w‖ ^ 2 + r (formVelocity p k w) ≤ ‖r‖ ^ 2 / 4 := by
    nlinarith [sq_nonneg (‖formVelocity p k w‖ - ‖r‖ / 2)]
  have kinetic : kineticLoad p k h (formVelocity p k w) ≤
      ‖h‖ * Real.sqrt (storedEnergy p k Hs (stateInclusion p k w)) := by
    rw [kineticLoad_apply, ← stateInclusion_velocity]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left velocityBound (norm_nonneg _)))
  have cross : -((restoringWeight p k + Hs) *
      inner ℝ zeta (physicalHeight p k (stateInclusion p k w))) ≤
        Real.sqrt (restoringWeight p k + Hs) * ‖zeta‖ *
          Real.sqrt (storedEnergy p k Hs (stateInclusion p k w)) := by
    have cauchy := (neg_le_abs (inner ℝ zeta (physicalHeight p k (stateInclusion p k w)))).trans
      (abs_real_inner_le_norm zeta (physicalHeight p k (stateInclusion p k w)))
    have root := Real.mul_self_sqrt floor.le
    calc
      -((restoringWeight p k + Hs) * inner ℝ zeta (physicalHeight p k (stateInclusion p k w))) =
          (restoringWeight p k + Hs) *
            -inner ℝ zeta (physicalHeight p k (stateInclusion p k w)) := by ring
      _ ≤ (restoringWeight p k + Hs) * (‖zeta‖ * ‖physicalHeight p k (stateInclusion p k w)‖) :=
          mul_le_mul_of_nonneg_left cauchy floor.le
      _ = Real.sqrt (restoringWeight p k + Hs) * ‖zeta‖ *
            (Real.sqrt (restoringWeight p k + Hs) *
              ‖physicalHeight p k (stateInclusion p k w)‖) := by
          linear_combination (‖zeta‖ * ‖physicalHeight p k (stateInclusion p k w)‖) * root.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left heightBound
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have shift := windLoad_shift p k Hs Hc G β w (formVelocity p k w)
  rw [normalVelocityTrace_inclusion, ← stateInclusion_velocity] at shift
  rw [add_apply, add_apply, shift, kinematic_inner, inner_sub_right,
    real_inner_comm zeta (physicalHeight p k (stateInclusion p k w))]
  linarith

/-- Port stability of the coupled derivative in the energy with the weight `Hs`
stored. The discrepancy is charged at `sqrt (R + Hs)`, the kinetic defect at one. -/
theorem stored_port_weak_stability (p : Point) (k : Frequency) {a b C₀ : ℝ} (hab : a < b)
    (positive : 0 < C₀) (trace : ∀ v : H p k, ‖normalTrace p k v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2)
    {Hs : ℝ} (Hc G β : ℝ) (floor : 0 < restoringWeight p k + Hs)
    (u : ℝ → W p k) (r : ℝ → StrongDual ℝ (V p k)) (h : ℝ → H p k) (zeta : ℝ → PhaseVector)
    (hu : MemLp u 2 (timeMeasure a b)) (hr : MemLp r 2 (timeMeasure a b))
    (hh : MemLp h 2 (timeMeasure a b)) (hzeta : MemLp zeta 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (coupledDerivative p k u (portForcing p k r h (fun t => windLoad p k Hc G β (u t))) zeta)) :
    ∃ U : ℝ → X p k, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        Real.sqrt (storedEnergy p k Hs (U t)) ≤
          Real.exp (storedRate p k C₀ Hs Hc G β * (t - s)) *
            (Real.sqrt (storedEnergy p k Hs (U s) + (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) +
              ∫ x in s..t, Real.exp (-(storedRate p k C₀ Hs Hc G β * (x - s))) *
                (Real.sqrt (restoringWeight p k + Hs) * ‖zeta x‖ + ‖h x‖))) ∧
      (∀ Q : ℝ → X p k, ContinuousOn Q (Icc a b) →
        (Q =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) → EqOn Q U (Icc a b)) := by
  have weight := restoringWeight_pos p k
  have rate := storedRate_nonneg p k C₀ Hs Hc G β
  have hWind : MemLp (fun t => windLoad p k Hc G β (u t)) 2 (timeMeasure a b) :=
    (windLoad p k Hc G β).comp_memLp' hu
  have forcing := portForcing_memL2 p k hr hh hWind
  have gLp := coupledDerivative_memL2 p k a b u _ zeta hu forcing hzeta
  obtain ⟨U, continuousU, aeU, energy, unique⟩ :=
    FreeSurfaceHilbertWeakEnergy.weak_energy_representative (stateInclusion p k) hab hu gLp weak
  refine ⟨U, continuousU, aeU, ?_, unique⟩
  have height := height_energy_identity p k hab hu gLp weak U continuousU aeU
  have actionIntegrable := FreeSurfaceHilbertWeakEnergy.dual_action_integrable (timeMeasure a b) u
    _ hu gLp
  have heightIntegrable := FreeSurfaceHilbertWeakEnergy.dual_action_integrable (timeMeasure a b)
    (fun t => heightPart p k (u t)) _ ((heightPart p k).comp_memLp' hu) gLp
  have rIntegrable := hr.norm.integrable_sq
  have channelIntegrable : Integrable
      (fun x => Real.sqrt (restoringWeight p k + Hs) * ‖zeta x‖ + ‖h x‖) (timeMeasure a b) :=
    ((hzeta.norm.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).const_mul _).add
      (hh.norm.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have nonnegativeS : ∀ x, 0 ≤ storedEnergy p k Hs (U x) := fun x =>
    (mul_nonneg (reactiveFloor_pos p k floor).le (sq_nonneg _)).trans
      (storedEnergy_lower p k floor (U x))
  have continuousN : ContinuousOn (fun x => Real.sqrt (storedEnergy p k Hs (U x))) (Icc a b) :=
    ((continuousU.norm.pow 2).add (continuousOn_const.mul
      (((physicalHeight p k).continuous.comp_continuousOn continuousU).norm.pow 2))).sqrt
  have split (y : ℝ) : storedEnergy p k Hs (U y) =
      ‖U y‖ ^ 2 + Hs / restoringWeight p k * ‖heightEnergy p k (U y)‖ ^ 2 := by
    rw [storedEnergy, ← physicalHeight_norm_sq]
    field_simp
  intro s hs t ht order
  have sub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have channelInterval :=
    FreeSurfaceModeKineticStability.intervalIntegrable_of_time channelIntegrable hs ht
  have rInterval := FreeSurfaceModeKineticStability.intervalIntegrable_of_time rIntegrable hs ht
  have nonnegativeR : 0 ≤ ∫ x in s..t, ‖r x‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall order (fun _ => sq_nonneg _)
  apply scalar_growth_comparison order rate (fun x => Real.sqrt (storedEnergy p k Hs (U x)))
    (fun x => Real.sqrt (restoringWeight p k + Hs) * ‖zeta x‖ + ‖h x‖) (continuousN.mono sub)
    (fun _ => Real.sqrt_nonneg _)
    (fun _ => add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    channelInterval (add_nonneg (nonnegativeS s) (mul_nonneg (by norm_num) nonnegativeR))
  intro x hx
  beta_reduce
  have inside : x ∈ Icc a b := sub hx
  have small : Icc s x ⊆ Icc a b := Icc_subset_Icc hs.1 inside.2
  have channelSmall :=
    FreeSurfaceModeKineticStability.intervalIntegrable_of_time channelIntegrable hs inside
  have rSmall := FreeSurfaceModeKineticStability.intervalIntegrable_of_time rIntegrable hs inside
  have actionSmall :=
    FreeSurfaceModeKineticStability.intervalIntegrable_of_time actionIntegrable hs inside
  have heightSmall :=
    FreeSurfaceModeKineticStability.intervalIntegrable_of_time heightIntegrable hs inside
  have continuousSmall : ContinuousOn (fun y => Real.sqrt (storedEnergy p k Hs (U y))) (uIcc s x) := by
    rw [uIcc_of_le hx.1]
    exact continuousN.mono small
  have channelProduct := channelSmall.mul_continuousOn continuousSmall
  have growth : IntervalIntegrable
      (fun y => storedRate p k C₀ Hs Hc G β * Real.sqrt (storedEnergy p k Hs (U y)) ^ 2)
        volume s x :=
    (continuousOn_const.mul (continuousSmall.pow 2)).intervalIntegrable
  have combined := actionSmall.add (heightSmall.const_mul (Hs / restoringWeight p k))
  have agree : U =ᵐ[volume.restrict (Icc s x)] fun y => stateInclusion p k (u y) :=
    ae_restrict_of_ae_restrict_of_subset small aeU
  have pointwise : (fun y =>
      coupledDerivative p k u (portForcing p k r h (fun t => windLoad p k Hc G β (u t))) zeta y
          (u y) +
        Hs / restoringWeight p k *
          coupledDerivative p k u (portForcing p k r h (fun t => windLoad p k Hc G β (u t))) zeta
            y (heightPart p k (u y)))
      ≤ᵐ[volume.restrict (Icc s x)] fun y => ‖r y‖ ^ 2 / 4 +
        (storedRate p k C₀ Hs Hc G β * Real.sqrt (storedEnergy p k Hs (U y)) ^ 2 +
          (Real.sqrt (restoringWeight p k + Hs) * ‖zeta y‖ + ‖h y‖) *
            Real.sqrt (storedEnergy p k Hs (U y))) := by
    filter_upwards [agree] with y hy
    have bound := stored_pairing p k positive trace Hc G β floor (u y) (r y) (h y) (zeta y)
    have cancel : Hs / restoringWeight p k * (restoringWeight p k *
        inner ℝ (physicalHeight p k (stateInclusion p k (u y)))
          (normalTrace p k (velocity p k (stateInclusion p k (u y))) - zeta y)) =
        Hs * inner ℝ (physicalHeight p k (stateInclusion p k (u y)))
          (normalTrace p k (velocity p k (stateInclusion p k (u y))) - zeta y) := by
      field_simp
    rw [Real.sq_sqrt (nonnegativeS y), hy, coupledDerivative_pairing,
      coupledDerivative_heightPart, cancel]
    exact bound.trans_eq (by ring)
  have comparison := intervalIntegral.integral_mono_ae_restrict hx.1 combined
    ((rSmall.div_const 4).add (growth.add channelProduct)) pointwise
  rw [intervalIntegral.integral_add (rSmall.div_const 4) (growth.add channelProduct),
    intervalIntegral.integral_div] at comparison
  have residualPrefix := intervalIntegral.integral_mono_interval (a := s) (b := x) (c := s) (d := t)
    le_rfl hx.1 hx.2 (ae_of_all _ (fun _ => sq_nonneg _)) rInterval
  have first := energy s hs x inside
  have second := height s hs x inside
  rw [intervalIntegral.integral_add actionSmall (heightSmall.const_mul (Hs / restoringWeight p k)),
    intervalIntegral.integral_const_mul] at comparison
  have scaled : Hs / restoringWeight p k * (‖heightEnergy p k (U x)‖ ^ 2 -
      ‖heightEnergy p k (U s)‖ ^ 2) = Hs / restoringWeight p k *
        (2 * ∫ y in s..x, coupledDerivative p k u
          (portForcing p k r h (fun t => windLoad p k Hc G β (u t))) zeta y (heightPart p k (u y))) := by
    rw [second]
  rw [Real.sq_sqrt (nonnegativeS x), split x]
  have start := split s
  linarith

end
end Navier.Semantics.FreeSurfaceModalStoredStability
