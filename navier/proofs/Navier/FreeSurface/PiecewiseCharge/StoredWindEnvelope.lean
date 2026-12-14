import Navier.FreeSurface.PiecewiseCharge.WindEnvelope
import Navier.Semantics.FreeSurfaceModalStoredStability

/-! Wind-coupled comparison of the decoded reference in the stored energy.

Each mode stores a weight `Hs m` in its error energy `‖x‖ ^ 2 + Hs ‖η‖ ^ 2` and
pays the remainder `Hc - Hs` at the stored rate. The residual charge `I` is
unchanged; each mode's kinematic charge is scaled by `(R + Hs) / R`, with `R`
the rational restoring word of the cell. The step runs from cell to cell in the
stored joint root; the physical root is converted once at entry and once at
readout. -/

namespace Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope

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
open Navier.Semantics.FreeSurfaceModalStoredStability
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open Navier.Semantics.FreeSurfaceModeKineticStability (intervalIntegrable_of_time)
open TensorCell PhysicalModeAdapter ModalCandidate ModalBounds ModalMoments EnergyHistory
open WindEnvelope

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section

/-- Restoring weight of a mode as the rational word of the cell. -/
def modeWeight (c : CellData) (m : Fin 3) : ℝ := ((parameterScales c.parameters m).R : ℝ)

theorem modeWeight_eq (c : CellData) (hc : c.Valid) (m : Fin 3) :
    restoringWeight (point c hc) (frequency m)=modeWeight c m :=
  restoring_parameter c hc m

private theorem modeWeight_pos (c : CellData) (hc : c.Valid) (m : Fin 3) : 0<modeWeight c m := by
  rw [← modeWeight_eq c hc m]
  exact restoringWeight_pos _ _

/-- Stored over physical restoring weight of a mode. -/
def storedRatio (c : CellData) (m : Fin 3) (Hs : ℝ) : ℝ := (modeWeight c m+Hs)/modeWeight c m

/-- Kinematic charge in the stored energy: each mode's charge times its ratio. -/
def storedK (c : CellData) (Hs : Fin 3 → ℝ) : ℝ := ∑ m,storedRatio c m (Hs m)*(modeK c m : ℝ)

/-- Upper norm-equivalence constant of the three stored energies. -/
def storedCeiling (c : CellData) (Hs : Fin 3 → ℝ) : ℝ :=
  max 1 (univ.sup' univ_nonempty fun m => storedRatio c m (Hs m))

/-- Lower norm-equivalence constant of the three stored energies. -/
def storedFloor (c : CellData) (Hs : Fin 3 → ℝ) : ℝ :=
  min 1 (univ.inf' univ_nonempty fun m => storedRatio c m (Hs m))

/-- Joint error root in the stored energies. -/
def storedErrorRoot (c : CellData) (hc : c.Valid) (start : ℝ) (Hs : Fin 3 → ℝ)
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m)) (t : ℝ) : ℝ :=
  Real.sqrt (∑ m,storedEnergy (point c hc) (frequency m) (Hs m) (U m t-state c hc m start t)/2)

private theorem storedErrorRoot_eq (c : CellData) (hc : c.Valid) (start : ℝ) (Hs : Fin 3 → ℝ)
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m)) (t : ℝ) :
    storedErrorRoot c hc start Hs U t=
      Real.sqrt (∑ m,storedEnergy (point c hc) (frequency m) (Hs m) (U m t-state c hc m start t))/
        Real.sqrt 2 := by
  rw [storedErrorRoot,← sum_div]
  exact Real.sqrt_div' _ (by norm_num)

/-- One mode in the stored energy. The defect is square integrable and its
identity holds almost everywhere on the cell. -/
theorem stored_wind_mode_cell_bound (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    {C₀ : ℝ} (positive : 0<C₀)
    (trace : ∀ v : H (point c hc) (frequency m),
      ‖normalTrace (point c hc) (frequency m) v‖^2 ≤ C₀*‖v‖^2)
    {Hs : ℝ} (Hc G β : ℝ) (floor : 0<modeWeight c m+Hs)
    (L : ℝ → StrongDual ℝ (V (point c hc) (frequency m))) (n : ℝ → PhaseVector)
    (hn : MemLp n 2 (timeMeasure start (start+(c.duration : ℝ))))
    (defect : ∀ᵐ t ∂timeMeasure start (start+(c.duration : ℝ)),
      L t+windLoad (point c hc) (frequency m) Hc G β (form c hc m start t)=
        load c hc m start t+normalLoad (point c hc) (frequency m) (n t))
    (u : ℝ → W (point c hc) (frequency m))
    (U : ℝ → X (point c hc) (frequency m))
    (hu : MemLp u 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) u
      (evolutionRhs _ _ (fun t => L t+windLoad (point c hc) (frequency m) Hc G β (u t)) u))
    (hU : ContinuousOn U (Icc start (start+(c.duration : ℝ))))
    (aeU : U =ᵐ[timeMeasure start (start+(c.duration : ℝ))] fun t => stateInclusion _ _ (u t))
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    Real.sqrt (storedEnergy (point c hc) (frequency m) Hs (U t-state c hc m start t)) ≤
      Real.exp (storedRate (point c hc) (frequency m) C₀ Hs Hc G β*(t-start))*
        (Real.sqrt (storedEnergy (point c hc) (frequency m) Hs (U start-state c hc m start start)+
            (modeI c m : ℝ)/2)+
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
  obtain ⟨E,hE,aeE,bound,unique⟩ := stored_port_weak_stability _ _ order positive trace Hc G β
    floor' (u-form c hc m start) (ModalCandidate.residual c hc m start (load c hc m start))
    (fun t => normalKineticInsert (point c hc) (frequency m) (n t)) (discrepancy c hc m start)
    (hu.sub hform) hr hInsert hz (wind_error_derivative c hc m start Hc G β L n hn defect u hu weak)
  have agree : EqOn (fun t => U t-state c hc m start t) E
      (Icc start (start+(c.duration : ℝ))) := by
    apply unique _ (hU.sub (state_continuous c hc m start).continuousOn)
    filter_upwards [aeU] with s hs
    simp only [hs,ModalCandidate.state,Pi.sub_apply,map_sub]
  have h := bound start hs t ht ht.1
  rw [← agree hs,← agree ht] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have residualPart : Real.sqrt (storedEnergy (point c hc) (frequency m) Hs
        (U start-state c hc m start start)+
          (1/2 : ℝ)*∫ x in start..t,‖ModalCandidate.residual c hc m start (load c hc m start) x‖^2) ≤
      Real.sqrt (storedEnergy (point c hc) (frequency m) Hs (U start-state c hc m start start)+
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
  have continuousKinematic : Continuous
      (fun x => ‖physicalKinematicInsert (point c hc) (frequency m) (discrepancy c hc m start x)‖) :=
    ((physicalKinematicInsert _ _).continuous.comp (discrepancy_continuous c hc m start)).norm
  have continuousScaled : Continuous (fun x => Real.sqrt (restoringWeight (point c hc) (frequency m)+Hs)*
      ‖discrepancy c hc m start x‖) :=
    continuous_const.mul (discrepancy_continuous c hc m start).norm
  have insertIntegrable : IntervalIntegrable
      (fun x => ‖normalKineticInsert (point c hc) (frequency m) (n x)‖) volume start t :=
    intervalIntegrable_of_time (hInsert.norm.integrable one_le_two) hs ht
  have defectIntegrable : IntervalIntegrable (fun x => ‖n x‖) volume start t :=
    intervalIntegrable_of_time (hn.norm.integrable one_le_two) hs ht
  have channel := (continuousScaled.intervalIntegrable start t).add insertIntegrable
  have continuousWeight : Continuous
      (fun x => Real.exp (-(storedRate (point c hc) (frequency m) C₀ Hs Hc G β*(x-start)))) := by
    fun_prop
  have unweighted : (∫ x in start..t,
        Real.exp (-(storedRate (point c hc) (frequency m) C₀ Hs Hc G β*(x-start)))*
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
    have nonnegative := mul_nonneg (storedRate_nonneg (point c hc) (frequency m) C₀ Hs Hc G β)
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

/-- The three modes in the stored joint root under one rate. -/
theorem stored_wind_cell_bound (c : CellData) (hc : c.Valid) (start : ℝ)
    (C₀ Hs Hc G β : Fin 3 → ℝ) (positive : ∀ m,0<C₀ m)
    (trace : ∀ m,∀ v : H (point c hc) (frequency m),
      ‖normalTrace (point c hc) (frequency m) v‖^2 ≤ C₀ m*‖v‖^2)
    (floor : ∀ m,0<modeWeight c m+Hs m)
    (L : (m : Fin 3) → ℝ → StrongDual ℝ (V (point c hc) (frequency m)))
    (n : Fin 3 → ℝ → PhaseVector)
    (hn : ∀ m,MemLp (n m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (defect : ∀ m,∀ᵐ t ∂timeMeasure start (start+(c.duration : ℝ)),L m t+
        windLoad (point c hc) (frequency m) (Hc m) (G m) (β m) (form c hc m start t)=
      load c hc m start t+normalLoad (point c hc) (frequency m) (n m t))
    (u : (m : Fin 3) → ℝ → W (point c hc) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m))
    (hu : ∀ m,MemLp (u m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : ∀ m,HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) (u m)
      (evolutionRhs _ _
        (fun t => L m t+windLoad (point c hc) (frequency m) (Hc m) (G m) (β m) (u m t)) (u m)))
    (hU : ∀ m,ContinuousOn (U m) (Icc start (start+(c.duration : ℝ))))
    (aeU : ∀ m,U m =ᵐ[timeMeasure start (start+(c.duration : ℝ))]
      fun t => stateInclusion _ _ (u m t))
    (κ : ℝ)
    (rate : ∀ m,storedRate (point c hc) (frequency m) (C₀ m) (Hs m) (Hc m) (G m) (β m)≤κ)
    (allowance : Fin 3 → ℝ)
    (allowed : ∀ m,Real.sqrt (C₀ m)*∫ x in start..start+(c.duration : ℝ),‖n m x‖≤allowance m)
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    storedErrorRoot c hc start Hs U t ≤ Real.exp (κ*(c.duration : ℝ))*
      (radiusStep (storedErrorRoot c hc start Hs U start) (c.I : ℝ) (storedK c Hs)
          (c.duration : ℝ)+
        Real.sqrt (∑ m,allowance m^2)/Real.sqrt 2) := by
  have duration : 0≤(c.duration : ℝ) := by exact_mod_cast hc.2.le
  have order : start≤start+(c.duration : ℝ) := le_add_of_nonneg_right duration
  have elapsed : t-start≤(c.duration : ℝ) := by linarith [ht.2]
  have floor' (m : Fin 3) : 0<restoringWeight (point c hc) (frequency m)+Hs m := by
    rw [modeWeight_eq c hc m]
    exact floor m
  have nonnegativeS (m : Fin 3) (x : ℝ) :
      0≤storedEnergy (point c hc) (frequency m) (Hs m) (U m x-state c hc m start x) :=
    (mul_nonneg (reactiveFloor_pos _ _ (floor' m)).le (sq_nonneg _)).trans
      (storedEnergy_lower _ _ (floor' m) _)
  have ratioNonneg (m : Fin 3) : 0≤storedRatio c m (Hs m) :=
    (div_pos (floor m) (modeWeight_pos c hc m)).le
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
  have mode (m : Fin 3) : Real.sqrt (storedEnergy (point c hc) (frequency m) (Hs m)
      (U m t-state c hc m start t)) ≤ Real.exp (κ*(c.duration : ℝ))*
        (Real.sqrt (storedEnergy (point c hc) (frequency m) (Hs m)
            (U m start-state c hc m start start)+(modeI c m : ℝ)/2)+
          Real.sqrt (storedRatio c m (Hs m))*Real.sqrt ((c.duration : ℝ)*(modeK c m : ℝ))+
            allowance m) := by
    have single := stored_wind_mode_cell_bound c hc m start (positive m) (trace m) (Hc m) (G m)
      (β m) (floor m) (L m) (n m) (hn m) (defect m) (u m) (U m) (hu m) (weak m) (hU m) (aeU m) t ht
    have exponent : storedRate (point c hc) (frequency m) (C₀ m) (Hs m) (Hc m) (G m) (β m)*
        (t-start) ≤ κ*(c.duration : ℝ) :=
      mul_le_mul (rate m) elapsed (sub_nonneg.mpr ht.1)
        ((storedRate_nonneg _ _ _ _ _ _ _).trans (rate m))
    exact single.trans (mul_le_mul (Real.exp_le_exp.mpr exponent)
      (by linarith [allowanceBound m])
      (add_nonneg (add_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        (mul_nonneg (Real.sqrt_nonneg _) (defectIntegral m)))
      (Real.exp_pos _).le)
  have h := scaled_aggregation
    (fun m => Real.sqrt (storedEnergy (point c hc) (frequency m) (Hs m)
      (U m t-state c hc m start t)))
    (fun m => Real.sqrt (storedEnergy (point c hc) (frequency m) (Hs m)
      (U m start-state c hc m start start)+(modeI c m : ℝ)/2))
    (fun m => Real.sqrt (storedRatio c m (Hs m))*Real.sqrt ((c.duration : ℝ)*(modeK c m : ℝ)))
    allowance (Real.exp_pos (κ*(c.duration : ℝ))).le
    (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    (fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) allowanceNonneg mode
  have squaresT : (∑ m,Real.sqrt (storedEnergy (point c hc) (frequency m) (Hs m)
      (U m t-state c hc m start t))^2)=
        ∑ m,storedEnergy (point c hc) (frequency m) (Hs m) (U m t-state c hc m start t) :=
    sum_congr rfl (fun m _ => Real.sq_sqrt (nonnegativeS m t))
  have squaresA : (∑ m,Real.sqrt (storedEnergy (point c hc) (frequency m) (Hs m)
      (U m start-state c hc m start start)+(modeI c m : ℝ)/2)^2)=
        (∑ m,storedEnergy (point c hc) (frequency m) (Hs m)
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
  rw [storedErrorRoot_eq,storedErrorRoot_eq]
  have hn' : 0≤∑ m,storedEnergy (point c hc) (frequency m) (Hs m)
      (U m start-state c hc m start start) := sum_nonneg (fun m _ => nonnegativeS m start)
  have half := physical_half_scaling (Real.sqrt (∑ m,storedEnergy (point c hc) (frequency m) (Hs m)
      (U m start-state c hc m start start))) (c.I : ℝ) (storedK c Hs) (c.duration : ℝ)
  rw [Real.sq_sqrt hn'] at half
  rw [← half]
  refine scaled.trans (le_of_eq ?_)
  ring

/-- The inequalities a stored radius kernel checks on exact words imply the
stored joint bound. Per mode: `Zr m` bounds the remainder response and the
stored-rate check holds at the rational restoring word. `A`, `B` are the two
roots of the unforced step with `storedK` in place of `K`; `Ba` the allowance,
`g` the growth word, `Z` the result, again a stored joint root. -/
theorem stored_wind_outward_cell_bound (c : CellData) (hc : c.Valid) (start : ℝ)
    (C₀ Hs Hc G β : Fin 3 → ℝ) (positive : ∀ m,0<C₀ m)
    (trace : ∀ m,∀ v : H (point c hc) (frequency m),
      ‖normalTrace (point c hc) (frequency m) v‖^2 ≤ C₀ m*‖v‖^2)
    (floor : ∀ m,0<modeWeight c m+Hs m)
    (L : (m : Fin 3) → ℝ → StrongDual ℝ (V (point c hc) (frequency m)))
    (n : Fin 3 → ℝ → PhaseVector)
    (hn : ∀ m,MemLp (n m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (defect : ∀ m,∀ᵐ t ∂timeMeasure start (start+(c.duration : ℝ)),L m t+
        windLoad (point c hc) (frequency m) (Hc m) (G m) (β m) (form c hc m start t)=
      load c hc m start t+normalLoad (point c hc) (frequency m) (n m t))
    (u : (m : Fin 3) → ℝ → W (point c hc) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m))
    (hu : ∀ m,MemLp (u m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : ∀ m,HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) (u m)
      (evolutionRhs _ _
        (fun t => L m t+windLoad (point c hc) (frequency m) (Hc m) (G m) (β m) (u m t)) (u m)))
    (hU : ∀ m,ContinuousOn (U m) (Icc start (start+(c.duration : ℝ))))
    (aeU : ∀ m,U m =ᵐ[timeMeasure start (start+(c.duration : ℝ))]
      fun t => stateInclusion _ _ (u m t))
    (κ : ℝ) (Zr : Fin 3 → ℝ)
    (response : ∀ m,(Hc m-Hs m)^2+G m^2≤Zr m^2)
    (shifted : ∀ m,0≤2*κ+β m*C₀ m)
    (check : ∀ m,Zr m^2*C₀ m≤4*κ*(κ+β m*C₀ m)*(modeWeight c m+Hs m))
    (allowance : Fin 3 → ℝ)
    (allowed : ∀ m,Real.sqrt (C₀ m)*∫ x in start..start+(c.duration : ℝ),‖n m x‖≤allowance m)
    (X A B Ba g Z : ℝ) (hX : storedErrorRoot c hc start Hs U start≤X)
    (hA : Real.sqrt (X^2+(c.I : ℝ)/4)≤A)
    (hB : Real.sqrt ((c.duration : ℝ)*storedK c Hs/2)≤B)
    (hBa : Real.sqrt (∑ m,allowance m^2)/Real.sqrt 2≤Ba)
    (range : κ*(c.duration : ℝ)≤1)
    (growth : 1+κ*(c.duration : ℝ)+(κ*(c.duration : ℝ))^2≤g)
    (step : g*(A+B+Ba)≤Z)
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    storedErrorRoot c hc start Hs U t≤Z := by
  have duration : 0≤(c.duration : ℝ) := by exact_mod_cast hc.2.le
  have rate (m : Fin 3) :
      storedRate (point c hc) (frequency m) (C₀ m) (Hs m) (Hc m) (G m) (β m)≤κ := by
    have weight := modeWeight_eq c hc m
    exact storedRate_le_of_check _ _ (positive m) (by rw [weight]; exact floor m) (response m)
      (shifted m) (by rw [weight]; exact check m)
  have nonnegative : 0≤κ := (storedRate_nonneg _ _ _ _ _ _ _).trans (rate 0)
  have h := stored_wind_cell_bound c hc start C₀ Hs Hc G β positive trace floor L n hn defect u U
    hu weak hU aeU κ rate allowance allowed t ht
  have chargeNonneg : 0≤storedK c Hs := sum_nonneg (fun m _ => mul_nonneg
    (div_pos (floor m) (modeWeight_pos c hc m)).le (by exact_mod_cast modeK_nonneg c hc m))
  have hm : radiusStep (storedErrorRoot c hc start Hs U start) (c.I : ℝ) (storedK c Hs)
      (c.duration : ℝ)≤radiusStep X (c.I : ℝ) (storedK c Hs) (c.duration : ℝ) :=
    radiusStep_mono (Real.sqrt_nonneg _) hX le_rfl chargeNonneg le_rfl duration le_rfl
  have unfolded : radiusStep X (c.I : ℝ) (storedK c Hs) (c.duration : ℝ)=
      Real.sqrt (X^2+(c.I : ℝ)/4)+Real.sqrt ((c.duration : ℝ)*storedK c Hs/2) := rfl
  have sum : radiusStep (storedErrorRoot c hc start Hs U start) (c.I : ℝ) (storedK c Hs)
      (c.duration : ℝ)+Real.sqrt (∑ m,allowance m^2)/Real.sqrt 2≤A+B+Ba := by
    linarith
  have stored : 0≤radiusStep (storedErrorRoot c hc start Hs U start) (c.I : ℝ) (storedK c Hs)
      (c.duration : ℝ)+Real.sqrt (∑ m,allowance m^2)/Real.sqrt 2 :=
    add_nonneg (radiusStep_nonneg _ _ _ _) (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have factor : 0≤g := by
    nlinarith [mul_nonneg nonnegative duration,sq_nonneg (κ*(c.duration : ℝ))]
  exact h.trans (port_step_of_checks nonnegative le_rfl duration range growth stored
    ((mul_le_mul_of_nonneg_left sum factor).trans step))

/-- Entry conversion, once per history. -/
theorem stored_entry (c : CellData) (hc : c.Valid) (start : ℝ) (Hs : Fin 3 → ℝ)
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m)) (t : ℝ) :
    storedErrorRoot c hc start Hs U t≤
      Real.sqrt (storedCeiling c Hs)*jointErrorRoot c hc start U t := by
  have ceiling (m : Fin 3) :
      reactiveCeiling (point c hc) (frequency m) (Hs m)≤storedCeiling c Hs := by
    rw [reactiveCeiling,modeWeight_eq c hc m]
    exact max_le_max le_rfl (le_sup' (fun m => storedRatio c m (Hs m)) (mem_univ m))
  have unit : 0≤storedCeiling c Hs := zero_le_one.trans (le_max_left _ _)
  rw [storedErrorRoot,jointErrorRoot,← Real.sqrt_mul unit,mul_sum]
  apply Real.sqrt_le_sqrt
  apply sum_le_sum
  intro m _
  rw [errorEnergy]
  have upper := storedEnergy_upper (point c hc) (frequency m) (Hs m) (U m t-state c hc m start t)
  have scaled := mul_le_mul_of_nonneg_right (ceiling m) (sq_nonneg ‖U m t-state c hc m start t‖)
  linarith

/-- Readout conversion, once per history. -/
theorem stored_readout (c : CellData) (hc : c.Valid) (start : ℝ) (Hs : Fin 3 → ℝ)
    (floor : ∀ m,0<modeWeight c m+Hs m)
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m)) (t : ℝ) :
    jointErrorRoot c hc start U t≤
      storedErrorRoot c hc start Hs U t/Real.sqrt (storedFloor c Hs) := by
  have floor' (m : Fin 3) : 0<restoringWeight (point c hc) (frequency m)+Hs m := by
    rw [modeWeight_eq c hc m]
    exact floor m
  have positive : 0<storedFloor c Hs :=
    lt_min one_pos ((lt_inf'_iff univ_nonempty).mpr
      (fun m _ => div_pos (floor m) (modeWeight_pos c hc m)))
  have lower (m : Fin 3) :
      storedFloor c Hs≤reactiveFloor (point c hc) (frequency m) (Hs m) := by
    rw [reactiveFloor,modeWeight_eq c hc m]
    exact min_le_min le_rfl (inf'_le (fun m => storedRatio c m (Hs m)) (mem_univ m))
  rw [le_div_iff₀ (Real.sqrt_pos.2 positive),jointErrorRoot,storedErrorRoot,
    ← Real.sqrt_mul' _ positive.le]
  apply Real.sqrt_le_sqrt
  rw [sum_mul]
  apply sum_le_sum
  intro m _
  rw [errorEnergy]
  have bound := storedEnergy_lower (point c hc) (frequency m) (floor' m)
    (U m t-state c hc m start t)
  have scaled := mul_le_mul_of_nonneg_right (lower m) (sq_nonneg ‖U m t-state c hc m start t‖)
  linarith

end
end Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope
