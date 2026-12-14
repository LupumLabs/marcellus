import Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope
import Navier.Semantics.FreeSurfaceModalMassStability

/-! Wind-coupled comparison of the decoded reference in the added-mass energy.

The true solution solves the paired problem under the three-term air law. Its
error against the decoded reference solves the paired coupled derivative; the
defect gains the air law on the reference and the reference's own added-mass
load `-μ a`, `a` the time derivative of the reference's surface velocity. Each
mode stores `Hs m` and `μ m` in `‖x‖ ^ 2 + Hs ‖η‖ ^ 2 + μ ‖τ‖ ^ 2`. The residual
charge `I` and the stored kinematic charge `storedK` are unchanged; the rate is
the stored rate of `massTrace C₀ μ`. The physical root is converted once at entry,
at `max (1 + μ C₀) ((R + Hs) / R)`, and once at readout, at the stored floor. -/

namespace Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope

open Set Filter MeasureTheory Finset
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.FreeSurfaceModeTraction
open Navier.Semantics.FreeSurfaceModeKineticTrace
open Navier.Semantics.FreeSurfaceModePortStability
open Navier.Semantics.FreeSurfaceModalPortStability
open Navier.Semantics.FreeSurfaceModePortCandidate
open Navier.Semantics.FreeSurfaceModeAirMass
open Navier.Semantics.FreeSurfaceModeAirPairing
open Navier.Semantics.FreeSurfaceModalMassStability
open Navier.Semantics.FreeSurfaceModalCandidateStability (coupledDerivative)
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open Navier.Semantics.FreeSurfaceModeKineticStability (intervalIntegrable_of_time)
open TensorCell PhysicalModeAdapter ModalCandidate ModalBounds ModalMoments EnergyHistory
open WindEnvelope StoredWindEnvelope

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section

/-- Surface acceleration of the decoded reference: the trace of its rate. -/
def acceleration (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) : PhaseVector :=
  surfaceTrace (point c hc) (frequency m) (rate c hc m start t)

/-- The acceleration is the time derivative of the reference's surface velocity. -/
theorem acceleration_hasDerivAt (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    HasDerivAt (fun s => surfaceTrace (point c hc) (frequency m) (form c hc m start s))
      (acceleration c hc m start t) t :=
  (surfaceTrace _ _).hasFDerivAt.comp_hasDerivAt t (form_derivative c hc m start t)

/-- The acceleration of the reference is continuous in time. -/
theorem acceleration_continuous (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ) :
    Continuous (acceleration c hc m start) :=
  (surfaceTrace _ _).continuous.comp (rate_continuous c hc m start)

/-- Paired balance of the reference: against the true load plus the reference's
own added-mass load, its error is the coupled derivative of the reference residual. -/
private theorem mass_reference_balance (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    {μ : ℝ} (mass : 0 ≤ μ) (F : ℝ → StrongDual ℝ (V (point c hc) (frequency m)))
    (u : ℝ → W (point c hc) (frequency m)) (t : ℝ) :
    evolutionRhs _ _ F u t - massPivot _ _ μ (rate c hc m start t) =
      coupledDerivative _ _ (u-form c hc m start)
        (ModalCandidate.residual c hc m start
          (fun t => F t+addedMassLoad (point c hc) (frequency m) μ (acceleration c hc m start) t))
        (discrepancy c hc m start) t := by
  have balance := reconstruction_balance _ _
    (F t+addedMassLoad (point c hc) (frequency m) μ (acceleration c hc m start) t)
    (form c hc m start t) (rate c hc m start t)
  rw [massPivot_eq _ _ mass, eq_sub_of_add_eq balance]
  simp only [evolutionRhs, coupledDerivative, ModalCandidate.residual, discrepancy, Pi.sub_apply,
    addedMassLoad, acceleration, map_sub, map_add, map_neg, map_smul, neg_smul]
  abel

/-- Error equation of the reference under the three-term air law, for a weak
solution of the paired problem. `L` is the true prescribed load, `n` the normal
defect by which `L`, the air law on the reference and the reference's added-mass
load exceed the reference's own load, almost everywhere on the cell. -/
theorem mass_error_derivative (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    {μ : ℝ} (mass : 0 ≤ μ) (Hc G β Γ : ℝ)
    (L : ℝ → StrongDual ℝ (V (point c hc) (frequency m))) (n : ℝ → PhaseVector)
    (hn : MemLp n 2 (timeMeasure start (start+(c.duration : ℝ))))
    (defect : ∀ᵐ t ∂timeMeasure start (start+(c.duration : ℝ)),
      L t+airLoad (point c hc) (frequency m) Hc G β Γ (form c hc m start t)+
        addedMassLoad (point c hc) (frequency m) μ (acceleration c hc m start) t=
          load c hc m start t+normalLoad (point c hc) (frequency m) (n t))
    (u : ℝ → W (point c hc) (frequency m))
    (hu : MemLp u 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : HasMassTimeDerivative _ _ μ start (start+(c.duration : ℝ)) u
      (evolutionRhs _ _ (fun t => L t+airLoad (point c hc) (frequency m) Hc G β Γ (u t)) u)) :
    HasMassTimeDerivative _ _ μ start (start+(c.duration : ℝ)) (u-form c hc m start)
      (coupledDerivative _ _ (u-form c hc m start)
        (portForcing _ _ (ModalCandidate.residual c hc m start (load c hc m start))
          (fun t => normalKineticInsert (point c hc) (frequency m) (n t))
          (fun t => airLoad (point c hc) (frequency m) Hc G β Γ ((u-form c hc m start) t)))
        (discrepancy c hc m start)) := by
  have order : start<start+(c.duration : ℝ) := lt_add_of_pos_right start (by exact_mod_cast hc.2)
  have hform := continuous_time_memLp (a := start) (b := start+(c.duration : ℝ))
    (form_continuous c hc m start)
  have hrate := continuous_time_memLp (a := start) (b := start+(c.duration : ℝ))
    (rate_continuous c hc m start)
  have hReference : MemLp (fun t => load c hc m start t+
      normalLoad (point c hc) (frequency m) (n t)-
        airLoad (point c hc) (frequency m) Hc G β Γ (form c hc m start t)-
          addedMassLoad (point c hc) (frequency m) μ (acceleration c hc m start) t) 2
      (timeMeasure start (start+(c.duration : ℝ))) :=
    (((continuous_time_memLp (load_continuous c hc m start)).add
      ((normalLoad (point c hc) (frequency m)).comp_memLp' hn)).sub
        ((airLoad (point c hc) (frequency m) Hc G β Γ).comp_memLp' hform)).sub
          (addedMassLoad_memL2 _ _ μ
            (continuous_time_memLp (acceleration_continuous c hc m start)))
  have hL : MemLp L 2 (timeMeasure start (start+(c.duration : ℝ))) := by
    refine hReference.ae_eq ?_
    filter_upwards [defect] with t ht
    rw [← ht]
    abel
  have hActual : MemLp (fun t => L t+airLoad (point c hc) (frequency m) Hc G β Γ (u t)) 2
      (timeMeasure start (start+(c.duration : ℝ))) :=
    hL.add ((airLoad (point c hc) (frequency m) Hc G β Γ).comp_memLp' hu)
  have weakC := mass_classical_weak_identity _ _ order μ (form c hc m start) (rate c hc m start)
    (form_derivative c hc m start) (rate_continuous c hc m start)
  have difference := mass_weak_sub _ _ μ start (start+(c.duration : ℝ)) hu hform
    (evolutionRhs_memL2 _ _ hActual hu) ((massPivot _ _ μ).comp_memLp' hrate) weak weakC
  apply mass_weak_congr_ae _ _ μ difference
  filter_upwards [defect] with t ht
  change evolutionRhs _ _ (fun t => L t+airLoad (point c hc) (frequency m) Hc G β Γ (u t)) u t-
    massPivot _ _ μ (rate c hc m start t)=_
  rw [mass_reference_balance c hc m start mass _ u t]
  have shifted : L t+airLoad (point c hc) (frequency m) Hc G β Γ (u t)+
      addedMassLoad (point c hc) (frequency m) μ (acceleration c hc m start) t=
        load c hc m start t+(normalLoad (point c hc) (frequency m) (n t)+
          airLoad (point c hc) (frequency m) Hc G β Γ (u t-form c hc m start t)) := by
    calc
      _ = (L t+airLoad (point c hc) (frequency m) Hc G β Γ (form c hc m start t)+
          addedMassLoad (point c hc) (frequency m) μ (acceleration c hc m start) t)+
            (airLoad (point c hc) (frequency m) Hc G β Γ (u t)-
              airLoad (point c hc) (frequency m) Hc G β Γ (form c hc m start t)) := by abel
      _ = _ := by
        rw [ht, map_sub]
        abel
  have forcing : ModalCandidate.residual c hc m start
      (fun t => L t+airLoad (point c hc) (frequency m) Hc G β Γ (u t)+
        addedMassLoad (point c hc) (frequency m) μ (acceleration c hc m start) t) t=
        portForcing _ _ (ModalCandidate.residual c hc m start (load c hc m start))
          (fun t => normalKineticInsert (point c hc) (frequency m) (n t))
          (fun t => airLoad (point c hc) (frequency m) Hc G β Γ ((u-form c hc m start) t)) t := by
    simp only [ModalCandidate.residual, portForcing, Pi.sub_apply]
    rw [shifted, actualResidual_add, normalLoad_eq_kineticLoad]
    abel
  simp only [coupledDerivative, forcing]

/-- Joint error root in the added-mass energies. -/
def massErrorRoot (c : CellData) (hc : c.Valid) (start : ℝ) (μ Hs : Fin 3 → ℝ)
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m)) (t : ℝ) : ℝ :=
  Real.sqrt (∑ m,massEnergy (point c hc) (frequency m) (μ m) (Hs m) (U m t-state c hc m start t)/2)

private theorem massErrorRoot_eq (c : CellData) (hc : c.Valid) (start : ℝ) (μ Hs : Fin 3 → ℝ)
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m)) (t : ℝ) :
    massErrorRoot c hc start μ Hs U t=
      Real.sqrt (∑ m,massEnergy (point c hc) (frequency m) (μ m) (Hs m)
        (U m t-state c hc m start t))/Real.sqrt 2 := by
  rw [massErrorRoot,← sum_div]
  exact Real.sqrt_div' _ (by norm_num)

/-- One mode in the added-mass energy. The defect is square integrable and its
identity holds almost everywhere on the cell. -/
theorem mass_wind_mode_cell_bound (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    {C₀ : ℝ} (positive : 0<C₀)
    (trace : ∀ v : H (point c hc) (frequency m),
      ‖normalTrace (point c hc) (frequency m) v‖^2 ≤ C₀*‖v‖^2)
    {μ Hs : ℝ} (Hc G β Γ : ℝ) (mass : 0 ≤ μ) (floor : 0<modeWeight c m+Hs)
    (L : ℝ → StrongDual ℝ (V (point c hc) (frequency m))) (n : ℝ → PhaseVector)
    (hn : MemLp n 2 (timeMeasure start (start+(c.duration : ℝ))))
    (defect : ∀ᵐ t ∂timeMeasure start (start+(c.duration : ℝ)),
      L t+airLoad (point c hc) (frequency m) Hc G β Γ (form c hc m start t)+
        addedMassLoad (point c hc) (frequency m) μ (acceleration c hc m start) t=
          load c hc m start t+normalLoad (point c hc) (frequency m) (n t))
    (u : ℝ → W (point c hc) (frequency m))
    (U : ℝ → X (point c hc) (frequency m))
    (hu : MemLp u 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : HasMassTimeDerivative _ _ μ start (start+(c.duration : ℝ)) u
      (evolutionRhs _ _ (fun t => L t+airLoad (point c hc) (frequency m) Hc G β Γ (u t)) u))
    (hU : ContinuousOn U (Icc start (start+(c.duration : ℝ))))
    (aeU : U =ᵐ[timeMeasure start (start+(c.duration : ℝ))] fun t => stateInclusion _ _ (u t))
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    Real.sqrt (massEnergy (point c hc) (frequency m) μ Hs (U t-state c hc m start t)) ≤
      Real.exp (storedRate (point c hc) (frequency m) (massTrace C₀ μ) Hs Hc G β*(t-start))*
        (Real.sqrt (massEnergy (point c hc) (frequency m) μ Hs
            (U start-state c hc m start start)+(modeI c m : ℝ)/2)+
          Real.sqrt (storedRatio c m Hs)*Real.sqrt ((c.duration : ℝ)*(modeK c m : ℝ))+
            Real.sqrt C₀*∫ x in start..t,‖n x‖) := by
  have weight := restoringWeight_pos (point c hc) (frequency m)
  have floor' : 0<restoringWeight (point c hc) (frequency m)+Hs := by
    rw [modeWeight_eq c hc m]
    exact floor
  have order : start<start+(c.duration : ℝ) := lt_add_of_pos_right start (by exact_mod_cast hc.2)
  have hs : start ∈ Icc start (start+(c.duration : ℝ)) := ⟨le_rfl,order.le⟩
  have hform := continuous_time_memLp (a := start) (b := start+(c.duration : ℝ))
    (form_continuous c hc m start)
  have hr := continuous_time_memLp (a := start) (b := start+(c.duration : ℝ))
    (residual_continuous c hc m start _ (load_continuous c hc m start))
  have hz := continuous_time_memLp (a := start) (b := start+(c.duration : ℝ))
    (discrepancy_continuous c hc m start)
  have hInsert : MemLp (fun t => normalKineticInsert (point c hc) (frequency m) (n t)) 2
      (timeMeasure start (start+(c.duration : ℝ))) :=
    (normalKineticInsert (point c hc) (frequency m)).comp_memLp' hn
  obtain ⟨E,hE,aeE,bound,unique⟩ := mass_port_weak_stability _ _ order positive trace Hc G β Γ
    mass floor' (u-form c hc m start) (ModalCandidate.residual c hc m start (load c hc m start))
    (fun t => normalKineticInsert (point c hc) (frequency m) (n t)) (discrepancy c hc m start)
    (hu.sub hform) hr hInsert hz
    (mass_error_derivative c hc m start mass Hc G β Γ L n hn defect u hu weak)
  have agree : EqOn (fun t => U t-state c hc m start t) E
      (Icc start (start+(c.duration : ℝ))) := by
    apply unique _ (hU.sub (state_continuous c hc m start).continuousOn)
    filter_upwards [aeU] with s hs
    simp only [hs,ModalCandidate.state,Pi.sub_apply,map_sub]
  have h := bound start hs t ht ht.1
  rw [← agree hs,← agree ht] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have residualPart : Real.sqrt (massEnergy (point c hc) (frequency m) μ Hs
        (U start-state c hc m start start)+
          (1/2 : ℝ)*∫ x in start..t,‖ModalCandidate.residual c hc m start (load c hc m start) x‖^2) ≤
      Real.sqrt (massEnergy (point c hc) (frequency m) μ Hs (U start-state c hc m start start)+
        (modeI c m : ℝ)/2) :=
    Real.sqrt_le_sqrt (by linarith [residual_prefix_charge c hc m start t ht])
  have ratio : Real.sqrt (restoringWeight (point c hc) (frequency m)+Hs)=
      Real.sqrt (storedRatio c m Hs)*Real.sqrt (restoringWeight (point c hc) (frequency m)) := by
    rw [storedRatio,← modeWeight_eq c hc m,← Real.sqrt_mul (div_nonneg floor'.le weight.le),
      div_mul_cancel₀ _ weight.ne']
  have kinematicNorm (x : ℝ) : Real.sqrt (restoringWeight (point c hc) (frequency m)+Hs)*
      ‖discrepancy c hc m start x‖=Real.sqrt (storedRatio c m Hs)*
        ‖physicalKinematicInsert (point c hc) (frequency m) (discrepancy c hc m start x)‖ := by
    rw [physicalKinematicInsert_norm,ratio,mul_assoc]
  have continuousScaled : Continuous (fun x => Real.sqrt (restoringWeight (point c hc) (frequency m)+Hs)*
      ‖discrepancy c hc m start x‖) :=
    continuous_const.mul (discrepancy_continuous c hc m start).norm
  have insertIntegrable : IntervalIntegrable
      (fun x => ‖normalKineticInsert (point c hc) (frequency m) (n x)‖) volume start t :=
    intervalIntegrable_of_time (hInsert.norm.integrable one_le_two) hs ht
  have defectIntegrable : IntervalIntegrable (fun x => ‖n x‖) volume start t :=
    intervalIntegrable_of_time (hn.norm.integrable one_le_two) hs ht
  have channel := (continuousScaled.intervalIntegrable start t).add insertIntegrable
  have continuousWeight : Continuous (fun x =>
      Real.exp (-(storedRate (point c hc) (frequency m) (massTrace C₀ μ) Hs Hc G β*(x-start)))) := by
    fun_prop
  have unweighted : (∫ x in start..t,
        Real.exp (-(storedRate (point c hc) (frequency m) (massTrace C₀ μ) Hs Hc G β*(x-start)))*
          (Real.sqrt (restoringWeight (point c hc) (frequency m)+Hs)*‖discrepancy c hc m start x‖+
            ‖normalKineticInsert (point c hc) (frequency m) (n x)‖)) ≤
      ∫ x in start..t,(Real.sqrt (restoringWeight (point c hc) (frequency m)+Hs)*
        ‖discrepancy c hc m start x‖+‖normalKineticInsert (point c hc) (frequency m) (n x)‖) := by
    apply intervalIntegral.integral_mono_on ht.1
      (channel.continuousOn_mul continuousWeight.continuousOn) channel
    intro x hx
    apply mul_le_of_le_one_left
      (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    rw [Real.exp_le_one_iff]
    have nonnegative := mul_nonneg
      (storedRate_nonneg (point c hc) (frequency m) (massTrace C₀ μ) Hs Hc G β)
      (sub_nonneg.mpr hx.1)
    linarith
  have kinematicPart : (∫ x in start..t,Real.sqrt (restoringWeight (point c hc) (frequency m)+Hs)*
      ‖discrepancy c hc m start x‖) ≤
        Real.sqrt (storedRatio c m Hs)*Real.sqrt ((c.duration : ℝ)*(modeK c m : ℝ)) := by
    simp_rw [kinematicNorm]
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (kinematic_prefix_charge c hc m start t ht) (Real.sqrt_nonneg _)
  have insertPart : (∫ x in start..t,‖normalKineticInsert (point c hc) (frequency m) (n x)‖) ≤
      Real.sqrt C₀*∫ x in start..t,‖n x‖ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht.1 insertIntegrable (defectIntegrable.const_mul _)
    intro x _
    exact normalKineticInsert_norm_le _ _ positive trace (n x)
  rw [intervalIntegral.integral_add (continuousScaled.intervalIntegrable _ _)
    insertIntegrable] at unweighted
  linarith

/-- The three modes in the added-mass joint root under one rate. -/
theorem mass_wind_cell_bound (c : CellData) (hc : c.Valid) (start : ℝ)
    (C₀ μ Hs Hc G β Γ : Fin 3 → ℝ) (positive : ∀ m,0<C₀ m)
    (trace : ∀ m,∀ v : H (point c hc) (frequency m),
      ‖normalTrace (point c hc) (frequency m) v‖^2 ≤ C₀ m*‖v‖^2)
    (mass : ∀ m,0 ≤ μ m) (floor : ∀ m,0<modeWeight c m+Hs m)
    (L : (m : Fin 3) → ℝ → StrongDual ℝ (V (point c hc) (frequency m)))
    (n : Fin 3 → ℝ → PhaseVector)
    (hn : ∀ m,MemLp (n m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (defect : ∀ m,∀ᵐ t ∂timeMeasure start (start+(c.duration : ℝ)),L m t+
        airLoad (point c hc) (frequency m) (Hc m) (G m) (β m) (Γ m) (form c hc m start t)+
          addedMassLoad (point c hc) (frequency m) (μ m) (acceleration c hc m start) t=
      load c hc m start t+normalLoad (point c hc) (frequency m) (n m t))
    (u : (m : Fin 3) → ℝ → W (point c hc) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m))
    (hu : ∀ m,MemLp (u m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : ∀ m,HasMassTimeDerivative _ _ (μ m) start (start+(c.duration : ℝ)) (u m)
      (evolutionRhs _ _
        (fun t => L m t+airLoad (point c hc) (frequency m) (Hc m) (G m) (β m) (Γ m) (u m t))
          (u m)))
    (hU : ∀ m,ContinuousOn (U m) (Icc start (start+(c.duration : ℝ))))
    (aeU : ∀ m,U m =ᵐ[timeMeasure start (start+(c.duration : ℝ))]
      fun t => stateInclusion _ _ (u m t))
    (κ : ℝ)
    (rate : ∀ m,storedRate (point c hc) (frequency m) (massTrace (C₀ m) (μ m)) (Hs m) (Hc m) (G m)
      (β m)≤κ)
    (allowance : Fin 3 → ℝ)
    (allowed : ∀ m,Real.sqrt (C₀ m)*∫ x in start..start+(c.duration : ℝ),‖n m x‖≤allowance m)
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    massErrorRoot c hc start μ Hs U t ≤ Real.exp (κ*(c.duration : ℝ))*
      (radiusStep (massErrorRoot c hc start μ Hs U start) (c.I : ℝ) (storedK c Hs)
          (c.duration : ℝ)+
        Real.sqrt (∑ m,allowance m^2)/Real.sqrt 2) := by
  have duration : 0≤(c.duration : ℝ) := by exact_mod_cast hc.2.le
  have order : start≤start+(c.duration : ℝ) := le_add_of_nonneg_right duration
  have elapsed : t-start≤(c.duration : ℝ) := by linarith [ht.2]
  have floor' (m : Fin 3) : 0<restoringWeight (point c hc) (frequency m)+Hs m := by
    rw [modeWeight_eq c hc m]
    exact floor m
  have nonnegativeS (m : Fin 3) (x : ℝ) :
      0≤massEnergy (point c hc) (frequency m) (μ m) (Hs m) (U m x-state c hc m start x) :=
    (mul_nonneg (reactiveFloor_pos _ _ (floor' m)).le (sq_nonneg _)).trans
      (massEnergy_lower _ _ (mass m) (floor' m) _)
  have ratioNonneg (m : Fin 3) : 0≤storedRatio c m (Hs m) :=
    (div_pos (floor m) (by rw [← modeWeight_eq c hc m]; exact restoringWeight_pos _ _)).le
  have defectIntegral (m : Fin 3) : 0≤∫ x in start..t,‖n m x‖ :=
    intervalIntegral.integral_nonneg_of_forall ht.1 (fun _ => norm_nonneg _)
  have defectPrefix (m : Fin 3) : (∫ x in start..t,‖n m x‖) ≤
      ∫ x in start..start+(c.duration : ℝ),‖n m x‖ :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_of_all _ (fun _ => norm_nonneg _))
      (intervalIntegrable_of_time ((hn m).norm.integrable one_le_two) ⟨le_rfl,order⟩ ⟨order,le_rfl⟩)
  have allowanceBound (m : Fin 3) : Real.sqrt (C₀ m)*(∫ x in start..t,‖n m x‖)≤allowance m :=
    (mul_le_mul_of_nonneg_left (defectPrefix m) (Real.sqrt_nonneg _)).trans (allowed m)
  have allowanceNonneg (m : Fin 3) : 0≤allowance m :=
    (mul_nonneg (Real.sqrt_nonneg _) (defectIntegral m)).trans (allowanceBound m)
  have mode (m : Fin 3) : Real.sqrt (massEnergy (point c hc) (frequency m) (μ m) (Hs m)
      (U m t-state c hc m start t)) ≤ Real.exp (κ*(c.duration : ℝ))*
        (Real.sqrt (massEnergy (point c hc) (frequency m) (μ m) (Hs m)
            (U m start-state c hc m start start)+(modeI c m : ℝ)/2)+
          Real.sqrt (storedRatio c m (Hs m))*Real.sqrt ((c.duration : ℝ)*(modeK c m : ℝ))+
            allowance m) := by
    have single := mass_wind_mode_cell_bound c hc m start (positive m) (trace m) (Hc m) (G m)
      (β m) (Γ m) (mass m) (floor m) (L m) (n m) (hn m) (defect m) (u m) (U m) (hu m) (weak m)
      (hU m) (aeU m) t ht
    have exponent : storedRate (point c hc) (frequency m) (massTrace (C₀ m) (μ m)) (Hs m) (Hc m)
        (G m) (β m)*(t-start) ≤ κ*(c.duration : ℝ) :=
      mul_le_mul (rate m) elapsed (sub_nonneg.mpr ht.1)
        ((storedRate_nonneg _ _ _ _ _ _ _).trans (rate m))
    exact single.trans (mul_le_mul (Real.exp_le_exp.mpr exponent)
      (by linarith [allowanceBound m])
      (add_nonneg (add_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        (mul_nonneg (Real.sqrt_nonneg _) (defectIntegral m)))
      (Real.exp_pos _).le)
  have h := scaled_aggregation
    (fun m => Real.sqrt (massEnergy (point c hc) (frequency m) (μ m) (Hs m)
      (U m t-state c hc m start t)))
    (fun m => Real.sqrt (massEnergy (point c hc) (frequency m) (μ m) (Hs m)
      (U m start-state c hc m start start)+(modeI c m : ℝ)/2))
    (fun m => Real.sqrt (storedRatio c m (Hs m))*Real.sqrt ((c.duration : ℝ)*(modeK c m : ℝ)))
    allowance (Real.exp_pos (κ*(c.duration : ℝ))).le
    (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    (fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) allowanceNonneg mode
  have squaresT : (∑ m,Real.sqrt (massEnergy (point c hc) (frequency m) (μ m) (Hs m)
      (U m t-state c hc m start t))^2)=
        ∑ m,massEnergy (point c hc) (frequency m) (μ m) (Hs m) (U m t-state c hc m start t) :=
    sum_congr rfl (fun m _ => Real.sq_sqrt (nonnegativeS m t))
  have squaresA : (∑ m,Real.sqrt (massEnergy (point c hc) (frequency m) (μ m) (Hs m)
      (U m start-state c hc m start start)+(modeI c m : ℝ)/2)^2)=
        (∑ m,massEnergy (point c hc) (frequency m) (μ m) (Hs m)
          (U m start-state c hc m start start))+(c.I : ℝ)/2 := by
    rw [sum_congr rfl (fun m _ => Real.sq_sqrt (add_nonneg (nonnegativeS m start)
      (div_nonneg (by exact_mod_cast modeI_nonneg c hc m) (by norm_num)))),
      sum_add_distrib,← sum_div]
    simp only [CellData.I,modeI,Rat.cast_sum]
  have squaresB : (∑ m,(Real.sqrt (storedRatio c m (Hs m))*
      Real.sqrt ((c.duration : ℝ)*(modeK c m : ℝ)))^2)=(c.duration : ℝ)*storedK c Hs := by
    rw [storedK,mul_sum]
    apply sum_congr rfl
    intro m _
    rw [mul_pow,Real.sq_sqrt (ratioNonneg m),
      Real.sq_sqrt (mul_nonneg duration (by exact_mod_cast modeK_nonneg c hc m))]
    ring
  rw [squaresT,squaresA,squaresB] at h
  have scaled := div_le_div_of_nonneg_right h (Real.sqrt_nonneg (2 : ℝ))
  rw [massErrorRoot_eq,massErrorRoot_eq]
  have hn' : 0≤∑ m,massEnergy (point c hc) (frequency m) (μ m) (Hs m)
      (U m start-state c hc m start start) := sum_nonneg (fun m _ => nonnegativeS m start)
  have half := physical_half_scaling (Real.sqrt (∑ m,massEnergy (point c hc) (frequency m) (μ m)
      (Hs m) (U m start-state c hc m start start))) (c.I : ℝ) (storedK c Hs) (c.duration : ℝ)
  rw [Real.sq_sqrt hn'] at half
  rw [← half]
  refine scaled.trans (le_of_eq ?_)
  ring

/-- The rate rows of an added-mass radius kernel at the rational restoring word
of the cell: `Zr` bounds the remainder response,
`Zr ^ 2 C₀ ≤ 4 κ (κ (1 + μ C₀) + β C₀) (R + Hs)` and `0 ≤ 2 κ (1 + μ C₀) + β C₀`. -/
theorem mass_cell_rate_le (c : CellData) (hc : c.Valid) (m : Fin 3)
    {C₀ μ Hs Hc G β Zr κ : ℝ} (positive : 0<C₀) (mass : 0 ≤ μ) (floor : 0<modeWeight c m+Hs)
    (response : (Hc-Hs)^2+G^2≤Zr^2) (shifted : 0≤2*κ*(1+μ*C₀)+β*C₀)
    (check : Zr^2*C₀≤4*κ*(κ*(1+μ*C₀)+β*C₀)*(modeWeight c m+Hs)) :
    storedRate (point c hc) (frequency m) (massTrace C₀ μ) Hs Hc G β≤κ := by
  have weight := modeWeight_eq c hc m
  exact massRate_le_of_check _ _ positive mass (by rw [weight]; exact floor) response shifted
    (by rw [weight]; exact check)

/-- The inequalities an added-mass radius kernel checks on exact words imply the
joint bound in the added-mass energies. Per mode: `Zr m` bounds the remainder
response and the two rate rows hold at the rational restoring word. `A`, `B` are
the two roots of the unforced step with `storedK` in place of `K`; `Ba` the
allowance, `g` the growth word, `Z` the result, again an added-mass joint root. -/
theorem mass_wind_outward_cell_bound (c : CellData) (hc : c.Valid) (start : ℝ)
    (C₀ μ Hs Hc G β Γ : Fin 3 → ℝ) (positive : ∀ m,0<C₀ m)
    (trace : ∀ m,∀ v : H (point c hc) (frequency m),
      ‖normalTrace (point c hc) (frequency m) v‖^2 ≤ C₀ m*‖v‖^2)
    (mass : ∀ m,0 ≤ μ m) (floor : ∀ m,0<modeWeight c m+Hs m)
    (L : (m : Fin 3) → ℝ → StrongDual ℝ (V (point c hc) (frequency m)))
    (n : Fin 3 → ℝ → PhaseVector)
    (hn : ∀ m,MemLp (n m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (defect : ∀ m,∀ᵐ t ∂timeMeasure start (start+(c.duration : ℝ)),L m t+
        airLoad (point c hc) (frequency m) (Hc m) (G m) (β m) (Γ m) (form c hc m start t)+
          addedMassLoad (point c hc) (frequency m) (μ m) (acceleration c hc m start) t=
      load c hc m start t+normalLoad (point c hc) (frequency m) (n m t))
    (u : (m : Fin 3) → ℝ → W (point c hc) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m))
    (hu : ∀ m,MemLp (u m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : ∀ m,HasMassTimeDerivative _ _ (μ m) start (start+(c.duration : ℝ)) (u m)
      (evolutionRhs _ _
        (fun t => L m t+airLoad (point c hc) (frequency m) (Hc m) (G m) (β m) (Γ m) (u m t))
          (u m)))
    (hU : ∀ m,ContinuousOn (U m) (Icc start (start+(c.duration : ℝ))))
    (aeU : ∀ m,U m =ᵐ[timeMeasure start (start+(c.duration : ℝ))]
      fun t => stateInclusion _ _ (u m t))
    (κ : ℝ) (Zr : Fin 3 → ℝ)
    (response : ∀ m,(Hc m-Hs m)^2+G m^2≤Zr m^2)
    (shifted : ∀ m,0≤2*κ*(1+μ m*C₀ m)+β m*C₀ m)
    (check : ∀ m,Zr m^2*C₀ m≤4*κ*(κ*(1+μ m*C₀ m)+β m*C₀ m)*(modeWeight c m+Hs m))
    (allowance : Fin 3 → ℝ)
    (allowed : ∀ m,Real.sqrt (C₀ m)*∫ x in start..start+(c.duration : ℝ),‖n m x‖≤allowance m)
    (X A B Ba g Z : ℝ) (hX : massErrorRoot c hc start μ Hs U start≤X)
    (hA : Real.sqrt (X^2+(c.I : ℝ)/4)≤A)
    (hB : Real.sqrt ((c.duration : ℝ)*storedK c Hs/2)≤B)
    (hBa : Real.sqrt (∑ m,allowance m^2)/Real.sqrt 2≤Ba)
    (range : κ*(c.duration : ℝ)≤1)
    (growth : 1+κ*(c.duration : ℝ)+(κ*(c.duration : ℝ))^2≤g)
    (step : g*(A+B+Ba)≤Z)
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    massErrorRoot c hc start μ Hs U t≤Z := by
  have duration : 0≤(c.duration : ℝ) := by exact_mod_cast hc.2.le
  have rate (m : Fin 3) :
      storedRate (point c hc) (frequency m) (massTrace (C₀ m) (μ m)) (Hs m) (Hc m) (G m)
        (β m)≤κ :=
    mass_cell_rate_le c hc m (positive m) (mass m) (floor m) (response m) (shifted m) (check m)
  have nonnegative : 0≤κ := (storedRate_nonneg _ _ _ _ _ _ _).trans (rate 0)
  have h := mass_wind_cell_bound c hc start C₀ μ Hs Hc G β Γ positive trace mass floor L n hn
    defect u U hu weak hU aeU κ rate allowance allowed t ht
  have chargeNonneg : 0≤storedK c Hs := sum_nonneg (fun m _ => mul_nonneg
    (div_pos (floor m) (by rw [← modeWeight_eq c hc m]; exact restoringWeight_pos _ _)).le
    (by exact_mod_cast modeK_nonneg c hc m))
  have hm : radiusStep (massErrorRoot c hc start μ Hs U start) (c.I : ℝ) (storedK c Hs)
      (c.duration : ℝ)≤radiusStep X (c.I : ℝ) (storedK c Hs) (c.duration : ℝ) :=
    radiusStep_mono (Real.sqrt_nonneg _) hX le_rfl chargeNonneg le_rfl duration le_rfl
  have unfolded : radiusStep X (c.I : ℝ) (storedK c Hs) (c.duration : ℝ)=
      Real.sqrt (X^2+(c.I : ℝ)/4)+Real.sqrt ((c.duration : ℝ)*storedK c Hs/2) := rfl
  have sum : radiusStep (massErrorRoot c hc start μ Hs U start) (c.I : ℝ) (storedK c Hs)
      (c.duration : ℝ)+Real.sqrt (∑ m,allowance m^2)/Real.sqrt 2≤A+B+Ba := by
    linarith
  have stored : 0≤radiusStep (massErrorRoot c hc start μ Hs U start) (c.I : ℝ) (storedK c Hs)
      (c.duration : ℝ)+Real.sqrt (∑ m,allowance m^2)/Real.sqrt 2 :=
    add_nonneg (radiusStep_nonneg _ _ _ _) (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have factor : 0≤g := by
    nlinarith [mul_nonneg nonnegative duration,sq_nonneg (κ*(c.duration : ℝ))]
  exact h.trans (port_step_of_checks nonnegative le_rfl duration range growth stored
    ((mul_le_mul_of_nonneg_left sum factor).trans step))

/-- Upper norm-equivalence constant of the three added-mass energies: the stored
ceiling and the kinetic factors `1 + μ C₀`. -/
def massCellCeiling (c : CellData) (C₀ μ Hs : Fin 3 → ℝ) : ℝ :=
  max (storedCeiling c Hs) (univ.sup' univ_nonempty fun m => 1+μ m*C₀ m)

/-- Entry conversion, once per history, at
`max 1 (max over modes of max (1 + μ C₀) ((R + Hs) / R))`. -/
theorem mass_entry (c : CellData) (hc : c.Valid) (start : ℝ) (C₀ μ Hs : Fin 3 → ℝ)
    (trace : ∀ m,∀ v : H (point c hc) (frequency m),
      ‖normalTrace (point c hc) (frequency m) v‖^2 ≤ C₀ m*‖v‖^2)
    (mass : ∀ m,0 ≤ μ m)
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m)) (t : ℝ) :
    massErrorRoot c hc start μ Hs U t≤
      Real.sqrt (massCellCeiling c C₀ μ Hs)*jointErrorRoot c hc start U t := by
  have ceiling (m : Fin 3) :
      massCeiling (point c hc) (frequency m) (C₀ m) (μ m) (Hs m)≤massCellCeiling c C₀ μ Hs := by
    rw [massCeiling,massCellCeiling,modeWeight_eq c hc m]
    apply max_le
    · exact (le_sup' (fun m => 1+μ m*C₀ m) (mem_univ m)).trans (le_max_right _ _)
    · exact ((le_sup' (fun m => storedRatio c m (Hs m)) (mem_univ m)).trans
        (le_max_right _ _)).trans (le_max_left _ _)
  have unit : 0≤massCellCeiling c C₀ μ Hs :=
    zero_le_one.trans ((le_max_left _ _).trans (le_max_left _ _))
  rw [massErrorRoot,jointErrorRoot,← Real.sqrt_mul unit,mul_sum]
  apply Real.sqrt_le_sqrt
  apply sum_le_sum
  intro m _
  rw [errorEnergy]
  have upper := massEnergy_upper (point c hc) (frequency m) (mass m) (trace m) (Hs m)
    (U m t-state c hc m start t)
  have scaled := mul_le_mul_of_nonneg_right (ceiling m) (sq_nonneg ‖U m t-state c hc m start t‖)
  linarith

/-- Readout conversion, once per history, at the stored floor: the added mass
only raises the energy. -/
theorem mass_readout (c : CellData) (hc : c.Valid) (start : ℝ) (μ Hs : Fin 3 → ℝ)
    (mass : ∀ m,0 ≤ μ m) (floor : ∀ m,0<modeWeight c m+Hs m)
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m)) (t : ℝ) :
    jointErrorRoot c hc start U t≤
      massErrorRoot c hc start μ Hs U t/Real.sqrt (storedFloor c Hs) := by
  have floor' (m : Fin 3) : 0<restoringWeight (point c hc) (frequency m)+Hs m := by
    rw [modeWeight_eq c hc m]
    exact floor m
  have positive : 0<storedFloor c Hs :=
    lt_min one_pos ((lt_inf'_iff univ_nonempty).mpr
      (fun m _ => div_pos (floor m) (by rw [← modeWeight_eq c hc m]; exact restoringWeight_pos _ _)))
  have lower (m : Fin 3) :
      storedFloor c Hs≤reactiveFloor (point c hc) (frequency m) (Hs m) := by
    rw [reactiveFloor,modeWeight_eq c hc m]
    exact min_le_min le_rfl (inf'_le (fun m => storedRatio c m (Hs m)) (mem_univ m))
  rw [le_div_iff₀ (Real.sqrt_pos.2 positive),jointErrorRoot,massErrorRoot,
    ← Real.sqrt_mul' _ positive.le]
  apply Real.sqrt_le_sqrt
  rw [sum_mul]
  apply sum_le_sum
  intro m _
  rw [errorEnergy]
  have bound := massEnergy_lower (point c hc) (frequency m) (mass m) (floor' m)
    (U m t-state c hc m start t)
  have scaled := mul_le_mul_of_nonneg_right (lower m) (sq_nonneg ‖U m t-state c hc m start t‖)
  linarith

end
end Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope
