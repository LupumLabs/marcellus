import Navier.FreeSurface.PiecewiseCharge.EnergyHistory
import Navier.Semantics.FreeSurfaceModalPortStability

/-! Wind-coupled comparison of the decoded piecewise reference.

The actual solution carries a wave-coherent port on its own state. The decoded
reference was certified against its own affine load. The true load plus the
feedback evaluated on the reference exceeds that load by a known normal defect.
The existing charges `I` and `K` are unchanged; the defect is an allowance and
the port multiplies the step by `exp (κ D)`. No coupled reference is solved. A
measured defect needs only square integrability, its identity almost everywhere. -/

namespace Navier.FreeSurface.PiecewiseCharge.WindEnvelope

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
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open Navier.Semantics.FreeSurfaceModeKineticStability (intervalIntegrable_of_time)
open TensorCell PhysicalModeAdapter ModalCandidate ModalBounds ModalMoments EnergyHistory

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section

theorem actualResidual_add (p : Point) (k : Frequency) (load extra : StrongDual ℝ (V p k))
    (u du : W p k) :
    actualResidual p k (load+extra) u du=actualResidual p k load u du+extra := by
  unfold actualResidual
  abel

private theorem weak_congr_ae {p : Point} {k : Frequency} {a b : ℝ} {u : ℝ → W p k}
    {g g' : ℝ → StrongDual ℝ (W p k)} (weak : HasWeakTimeDerivative p k a b u g)
    (same : g =ᵐ[timeMeasure a b] g') : HasWeakTimeDerivative p k a b u g' := by
  apply (hasWeakTimeDerivative_iff p k a b u g').mpr
  intro θ smooth compact support
  rw [(hasWeakTimeDerivative_iff p k a b u g).mp weak θ smooth compact support]
  congr 1
  apply integral_congr_ae
  filter_upwards [same] with t ht
  rw [ht]

/-- Error equation of the reference under the wind port. `L` is the true
prescribed load, `n` the normal defect by which `L` plus the feedback on the
reference exceeds the reference's own load, almost everywhere on the cell. -/
theorem wind_error_derivative (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (Hc G β : ℝ)
    (L : ℝ → StrongDual ℝ (V (point c hc) (frequency m))) (n : ℝ → PhaseVector)
    (hn : MemLp n 2 (timeMeasure start (start+(c.duration : ℝ))))
    (defect : ∀ᵐ t ∂timeMeasure start (start+(c.duration : ℝ)),
      L t+windLoad (point c hc) (frequency m) Hc G β (form c hc m start t)=
        load c hc m start t+normalLoad (point c hc) (frequency m) (n t))
    (u : ℝ → W (point c hc) (frequency m))
    (hu : MemLp u 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) u
      (evolutionRhs _ _ (fun t => L t+windLoad (point c hc) (frequency m) Hc G β (u t)) u)) :
    HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) (u-form c hc m start)
      (Navier.Semantics.FreeSurfaceModalCandidateStability.coupledDerivative _ _
        (u-form c hc m start)
        (portForcing _ _ (ModalCandidate.residual c hc m start (load c hc m start))
          (fun t => normalKineticInsert (point c hc) (frequency m) (n t))
          (fun t => windLoad (point c hc) (frequency m) Hc G β ((u-form c hc m start) t)))
        (discrepancy c hc m start)) := by
  have hform := continuous_time_memLp (a := start) (b := start+(c.duration : ℝ))
    (form_continuous c hc m start)
  have hReference : MemLp (fun t => load c hc m start t+
      normalLoad (point c hc) (frequency m) (n t)-
        windLoad (point c hc) (frequency m) Hc G β (form c hc m start t)) 2
      (timeMeasure start (start+(c.duration : ℝ))) :=
    ((continuous_time_memLp (load_continuous c hc m start)).add
      ((normalLoad (point c hc) (frequency m)).comp_memLp' hn)).sub
        ((windLoad (point c hc) (frequency m) Hc G β).comp_memLp' hform)
  have hL : MemLp L 2 (timeMeasure start (start+(c.duration : ℝ))) := by
    refine hReference.ae_eq ?_
    filter_upwards [defect] with t ht
    exact (eq_sub_of_add_eq ht).symm
  have hActual : MemLp (fun t => L t+windLoad (point c hc) (frequency m) Hc G β (u t)) 2
      (timeMeasure start (start+(c.duration : ℝ))) :=
    hL.add ((windLoad (point c hc) (frequency m) Hc G β).comp_memLp' hu)
  apply weak_congr_ae (reference_subtraction c hc m start _ u hActual hu weak)
  filter_upwards [defect] with t ht
  have shifted : L t+windLoad (point c hc) (frequency m) Hc G β (u t)=load c hc m start t+
      (normalLoad (point c hc) (frequency m) (n t)+
        windLoad (point c hc) (frequency m) Hc G β (u t-form c hc m start t)) := by
    rw [map_sub,eq_sub_of_add_eq ht]
    abel
  have forcing : ModalCandidate.residual c hc m start
      (fun t => L t+windLoad (point c hc) (frequency m) Hc G β (u t)) t=
        portForcing _ _ (ModalCandidate.residual c hc m start (load c hc m start))
          (fun t => normalKineticInsert (point c hc) (frequency m) (n t))
          (fun t => windLoad (point c hc) (frequency m) Hc G β ((u-form c hc m start) t)) t := by
    simp only [ModalCandidate.residual,portForcing,Pi.sub_apply]
    rw [shifted,actualResidual_add,normalLoad_eq_kineticLoad]
    abel
  simp only [Navier.Semantics.FreeSurfaceModalCandidateStability.coupledDerivative,forcing]

/-- One mode with a square integrable defect, the defect identity almost
everywhere on the cell. -/
theorem wind_mode_cell_bound_memLp (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    {C₀ : ℝ} (positive : 0<C₀)
    (trace : ∀ v : H (point c hc) (frequency m),
      ‖normalTrace (point c hc) (frequency m) v‖^2 ≤ C₀*‖v‖^2)
    (Hc G β : ℝ)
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
    ‖U t-state c hc m start t‖ ≤
      Real.exp (windRate (point c hc) (frequency m) C₀ Hc G β*(t-start))*
        (Real.sqrt (‖U start-state c hc m start start‖^2+(modeI c m : ℝ)/2)+
          Real.sqrt ((c.duration : ℝ)*(modeK c m : ℝ))+
            Real.sqrt C₀*∫ x in start..t,‖n x‖) := by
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
  have hWindError : MemLp
      (fun t => windLoad (point c hc) (frequency m) Hc G β ((u-form c hc m start) t)) 2
      (timeMeasure start (start+(c.duration : ℝ))) :=
    (windLoad (point c hc) (frequency m) Hc G β).comp_memLp' (hu.sub hform)
  obtain ⟨E,hE,aeE,bound,unique⟩ := port_weak_stability _ _ order
    (windRate_nonneg (point c hc) (frequency m) C₀ Hc G β) (u-form c hc m start)
    (ModalCandidate.residual c hc m start (load c hc m start)) _
    (fun t => normalKineticInsert (point c hc) (frequency m) (n t))
    (discrepancy c hc m start) (hu.sub hform) hr hInsert hWindError hz
    (windLoad_portBound _ _ positive trace Hc G β (u-form c hc m start))
    (wind_error_derivative c hc m start Hc G β L n hn defect u hu weak)
  have agree : EqOn (fun t => U t-state c hc m start t) E
      (Icc start (start+(c.duration : ℝ))) := by
    apply unique _ (hU.sub (state_continuous c hc m start).continuousOn)
    filter_upwards [aeU] with s hs
    simp only [hs,ModalCandidate.state,Pi.sub_apply,map_sub]
  have h := bound start hs t ht ht.1
  rw [← agree hs,← agree ht] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have residualPart : Real.sqrt (‖U start-state c hc m start start‖^2+
        (1/2 : ℝ)*∫ x in start..t,‖ModalCandidate.residual c hc m start (load c hc m start) x‖^2) ≤
      Real.sqrt (‖U start-state c hc m start start‖^2+(modeI c m : ℝ)/2) :=
    Real.sqrt_le_sqrt (by linarith [residual_prefix_charge c hc m start t ht])
  have continuousKinematic : Continuous
      (fun x => ‖physicalKinematicInsert (point c hc) (frequency m) (discrepancy c hc m start x)‖) :=
    ((physicalKinematicInsert _ _).continuous.comp (discrepancy_continuous c hc m start)).norm
  have insertIntegrable : IntervalIntegrable
      (fun x => ‖normalKineticInsert (point c hc) (frequency m) (n x)‖) volume start t :=
    intervalIntegrable_of_time (hInsert.norm.integrable one_le_two) hs ht
  have defectIntegrable : IntervalIntegrable (fun x => ‖n x‖) volume start t :=
    intervalIntegrable_of_time (hn.norm.integrable one_le_two) hs ht
  have channel := (continuousKinematic.intervalIntegrable start t).add insertIntegrable
  have continuousWeight : Continuous
      (fun x => Real.exp (-(windRate (point c hc) (frequency m) C₀ Hc G β*(x-start)))) := by
    fun_prop
  have unweighted : (∫ x in start..t,
        Real.exp (-(windRate (point c hc) (frequency m) C₀ Hc G β*(x-start)))*
          (‖physicalKinematicInsert (point c hc) (frequency m) (discrepancy c hc m start x)‖+
            ‖normalKineticInsert (point c hc) (frequency m) (n x)‖)) ≤
      ∫ x in start..t,(‖physicalKinematicInsert (point c hc) (frequency m)
        (discrepancy c hc m start x)‖+‖normalKineticInsert (point c hc) (frequency m) (n x)‖) := by
    apply intervalIntegral.integral_mono_on ht.1
      (channel.continuousOn_mul continuousWeight.continuousOn) channel
    intro x hx
    apply mul_le_of_le_one_left (add_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [Real.exp_le_one_iff]
    have nonnegative := mul_nonneg (windRate_nonneg (point c hc) (frequency m) C₀ Hc G β)
      (sub_nonneg.mpr hx.1)
    linarith
  have insertPart : (∫ x in start..t,‖normalKineticInsert (point c hc) (frequency m) (n x)‖) ≤
      Real.sqrt C₀*∫ x in start..t,‖n x‖ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht.1 insertIntegrable (defectIntegrable.const_mul _)
    intro x _
    exact normalKineticInsert_norm_le _ _ positive trace (n x)
  rw [intervalIntegral.integral_add (continuousKinematic.intervalIntegrable _ _)
    insertIntegrable] at unweighted
  linarith [kinematic_prefix_charge c hc m start t ht]

/-- One mode. `L` is the true prescribed load, `n` the normal defect by which
`L` plus the feedback on the reference exceeds the reference's own load. -/
theorem wind_mode_cell_bound (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ) {C₀ : ℝ}
    (positive : 0<C₀)
    (trace : ∀ v : H (point c hc) (frequency m),
      ‖normalTrace (point c hc) (frequency m) v‖^2 ≤ C₀*‖v‖^2)
    (Hc G β : ℝ)
    (L : ℝ → StrongDual ℝ (V (point c hc) (frequency m))) (n : ℝ → PhaseVector)
    (continuousN : Continuous n)
    (defect : ∀ t, L t+windLoad (point c hc) (frequency m) Hc G β (form c hc m start t)=
      load c hc m start t+normalLoad (point c hc) (frequency m) (n t))
    (u : ℝ → W (point c hc) (frequency m))
    (U : ℝ → X (point c hc) (frequency m))
    (hu : MemLp u 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) u
      (evolutionRhs _ _ (fun t => L t+windLoad (point c hc) (frequency m) Hc G β (u t)) u))
    (hU : ContinuousOn U (Icc start (start+(c.duration : ℝ))))
    (aeU : U =ᵐ[timeMeasure start (start+(c.duration : ℝ))] fun t => stateInclusion _ _ (u t))
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    ‖U t-state c hc m start t‖ ≤
      Real.exp (windRate (point c hc) (frequency m) C₀ Hc G β*(t-start))*
        (Real.sqrt (‖U start-state c hc m start start‖^2+(modeI c m : ℝ)/2)+
          Real.sqrt ((c.duration : ℝ)*(modeK c m : ℝ))+
            Real.sqrt C₀*∫ x in start..t,‖n x‖) :=
  wind_mode_cell_bound_memLp c hc m start positive trace Hc G β L n
    (continuous_time_memLp continuousN) (ae_of_all _ defect) u U hu weak hU aeU t ht

/-- Quadrature over modes of three per-mode channels under one factor. -/
theorem scaled_aggregation {ι : Type*} [Fintype ι] (x a b d : ι → ℝ) {e : ℝ} (he : 0≤e)
    (hx : ∀ i,0≤x i) (ha : ∀ i,0≤a i) (hb : ∀ i,0≤b i) (hd : ∀ i,0≤d i)
    (h : ∀ i,x i≤e*(a i+b i+d i)) :
    Real.sqrt (∑ i,x i^2) ≤
      e*(Real.sqrt (∑ i,a i^2)+Real.sqrt (∑ i,b i^2)+Real.sqrt (∑ i,d i^2)) := by
  have inner := sharp_aggregation (fun i => a i+b i) a b
    (fun i => add_nonneg (ha i) (hb i)) ha hb (fun _ => le_rfl)
  have outer := sharp_aggregation (fun i => a i+b i+d i) (fun i => a i+b i) d
    (fun i => add_nonneg (add_nonneg (ha i) (hb i)) (hd i))
    (fun i => add_nonneg (ha i) (hb i)) hd (fun _ => le_rfl)
  have scaled : Real.sqrt (∑ i,x i^2) ≤ e*Real.sqrt (∑ i,(a i+b i+d i)^2) := by
    rw [← Real.sqrt_sq he,← Real.sqrt_mul (sq_nonneg e)]
    apply Real.sqrt_le_sqrt
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [← mul_pow]
    exact (sq_le_sq₀ (hx i)
      (mul_nonneg he (add_nonneg (add_nonneg (ha i) (hb i)) (hd i)))).mpr (h i)
  exact scaled.trans (mul_le_mul_of_nonneg_left (by linarith) he)

/-- The three modes and both phases under one rate, with square integrable
defects and the defect identities almost everywhere on the cell. -/
theorem wind_cell_bound_memLp (c : CellData) (hc : c.Valid) (start : ℝ)
    (C₀ Hc G β : Fin 3 → ℝ) (positive : ∀ m,0<C₀ m)
    (trace : ∀ m,∀ v : H (point c hc) (frequency m),
      ‖normalTrace (point c hc) (frequency m) v‖^2 ≤ C₀ m*‖v‖^2)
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
    (κ : ℝ) (rate : ∀ m,windRate (point c hc) (frequency m) (C₀ m) (Hc m) (G m) (β m)≤κ)
    (allowance : Fin 3 → ℝ)
    (allowed : ∀ m,Real.sqrt (C₀ m)*∫ x in start..start+(c.duration : ℝ),‖n m x‖≤allowance m)
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    jointErrorRoot c hc start U t ≤ Real.exp (κ*(c.duration : ℝ))*
      (radiusStep (jointErrorRoot c hc start U start) (c.I : ℝ) (c.K : ℝ) (c.duration : ℝ)+
        Real.sqrt (∑ m,allowance m^2)/Real.sqrt 2) := by
  have duration : 0≤(c.duration : ℝ) := by exact_mod_cast hc.2.le
  have order : start≤start+(c.duration : ℝ) := le_add_of_nonneg_right duration
  have elapsed : t-start≤(c.duration : ℝ) := by linarith [ht.2]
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
  have mode (m : Fin 3) : ‖U m t-state c hc m start t‖ ≤ Real.exp (κ*(c.duration : ℝ))*
      (Real.sqrt (‖U m start-state c hc m start start‖^2+(modeI c m : ℝ)/2)+
        Real.sqrt ((c.duration : ℝ)*(modeK c m : ℝ))+allowance m) := by
    have single := wind_mode_cell_bound_memLp c hc m start (positive m) (trace m) (Hc m) (G m) (β m)
      (L m) (n m) (hn m) (defect m) (u m) (U m) (hu m) (weak m) (hU m) (aeU m) t ht
    have exponent : windRate (point c hc) (frequency m) (C₀ m) (Hc m) (G m) (β m)*(t-start) ≤
        κ*(c.duration : ℝ) :=
      mul_le_mul (rate m) elapsed (sub_nonneg.mpr ht.1)
        ((windRate_nonneg _ _ _ _ _ _).trans (rate m))
    exact single.trans (mul_le_mul (Real.exp_le_exp.mpr exponent)
      (by linarith [allowanceBound m])
      (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (defectIntegral m)))
      (Real.exp_pos _).le)
  have h := scaled_aggregation
    (fun m => ‖U m t-state c hc m start t‖)
    (fun m => Real.sqrt (‖U m start-state c hc m start start‖^2+(modeI c m : ℝ)/2))
    (fun m => Real.sqrt ((c.duration : ℝ)*(modeK c m : ℝ))) allowance
    (Real.exp_pos (κ*(c.duration : ℝ))).le
    (fun _ => norm_nonneg _) (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    allowanceNonneg mode
  have squaresI (m : Fin 3) :
      (Real.sqrt (‖U m start-state c hc m start start‖^2+(modeI c m : ℝ)/2))^2=
        ‖U m start-state c hc m start start‖^2+(modeI c m : ℝ)/2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _)
      (div_nonneg (by exact_mod_cast modeI_nonneg c hc m) (by norm_num)))
  have squaresK (m : Fin 3) : (Real.sqrt ((c.duration : ℝ)*(modeK c m : ℝ)))^2=
      (c.duration : ℝ)*(modeK c m : ℝ) :=
    Real.sq_sqrt (mul_nonneg duration (by exact_mod_cast modeK_nonneg c hc m))
  simp_rw [squaresI,squaresK] at h
  simp only [sum_add_distrib,← sum_div,← mul_sum,modeI,modeK,← Rat.cast_sum] at h
  change Real.sqrt (∑ m,‖U m t-state c hc m start t‖^2) ≤ Real.exp (κ*(c.duration : ℝ))*
    (Real.sqrt ((∑ m,‖U m start-state c hc m start start‖^2)+(c.I : ℝ)/2)+
      Real.sqrt ((c.duration : ℝ)*(c.K : ℝ))+Real.sqrt (∑ m,allowance m^2)) at h
  have scaled := div_le_div_of_nonneg_right h (Real.sqrt_nonneg (2 : ℝ))
  rw [jointErrorRoot_norm,jointErrorRoot_norm]
  have hn : 0≤∑ m,‖U m start-state c hc m start start‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have half := physical_half_scaling (Real.sqrt (∑ m,‖U m start-state c hc m start start‖^2))
    (c.I : ℝ) (c.K : ℝ) (c.duration : ℝ)
  rw [Real.sq_sqrt hn] at half
  rw [← half]
  refine scaled.trans (le_of_eq ?_)
  ring

/-- The three modes and both phases under one rate. The allowances add in
quadrature over modes, as the residual charges do. -/
theorem wind_cell_bound (c : CellData) (hc : c.Valid) (start : ℝ)
    (C₀ Hc G β : Fin 3 → ℝ) (positive : ∀ m,0<C₀ m)
    (trace : ∀ m,∀ v : H (point c hc) (frequency m),
      ‖normalTrace (point c hc) (frequency m) v‖^2 ≤ C₀ m*‖v‖^2)
    (L : (m : Fin 3) → ℝ → StrongDual ℝ (V (point c hc) (frequency m)))
    (n : Fin 3 → ℝ → PhaseVector) (continuousN : ∀ m,Continuous (n m))
    (defect : ∀ m t,L m t+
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
    (κ : ℝ) (rate : ∀ m,windRate (point c hc) (frequency m) (C₀ m) (Hc m) (G m) (β m)≤κ)
    (allowance : Fin 3 → ℝ)
    (allowed : ∀ m,Real.sqrt (C₀ m)*∫ x in start..start+(c.duration : ℝ),‖n m x‖≤allowance m)
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    jointErrorRoot c hc start U t ≤ Real.exp (κ*(c.duration : ℝ))*
      (radiusStep (jointErrorRoot c hc start U start) (c.I : ℝ) (c.K : ℝ) (c.duration : ℝ)+
        Real.sqrt (∑ m,allowance m^2)/Real.sqrt 2) :=
  wind_cell_bound_memLp c hc start C₀ Hc G β positive trace L n
    (fun m => continuous_time_memLp (continuousN m)) (fun m => ae_of_all _ (defect m)) u U hu weak
    hU aeU κ rate allowance allowed t ht

/-- The inequalities a port radius kernel checks imply the joint error bound.
`A`, `B` are the two roots of the unforced step, `Ba` the allowance, `g` the
growth word, `Z` the result. -/
theorem wind_outward_cell_bound (c : CellData) (hc : c.Valid) (start : ℝ)
    (C₀ Hc G β : Fin 3 → ℝ) (positive : ∀ m,0<C₀ m)
    (trace : ∀ m,∀ v : H (point c hc) (frequency m),
      ‖normalTrace (point c hc) (frequency m) v‖^2 ≤ C₀ m*‖v‖^2)
    (L : (m : Fin 3) → ℝ → StrongDual ℝ (V (point c hc) (frequency m)))
    (n : Fin 3 → ℝ → PhaseVector) (continuousN : ∀ m,Continuous (n m))
    (defect : ∀ m t,L m t+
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
    (κ : ℝ) (nonnegative : 0≤κ)
    (rate : ∀ m,windRate (point c hc) (frequency m) (C₀ m) (Hc m) (G m) (β m)≤κ)
    (allowance : Fin 3 → ℝ)
    (allowed : ∀ m,Real.sqrt (C₀ m)*∫ x in start..start+(c.duration : ℝ),‖n m x‖≤allowance m)
    (X A B Ba g Z : ℝ) (hX : jointErrorRoot c hc start U start≤X)
    (hA : Real.sqrt (X^2+(c.I : ℝ)/4)≤A)
    (hB : Real.sqrt ((c.duration : ℝ)*(c.K : ℝ)/2)≤B)
    (hBa : Real.sqrt (∑ m,allowance m^2)/Real.sqrt 2≤Ba)
    (range : κ*(c.duration : ℝ)≤1)
    (growth : 1+κ*(c.duration : ℝ)+(κ*(c.duration : ℝ))^2≤g)
    (step : g*(A+B+Ba)≤Z)
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    jointErrorRoot c hc start U t≤Z := by
  have duration : 0≤(c.duration : ℝ) := by exact_mod_cast hc.2.le
  have h := wind_cell_bound c hc start C₀ Hc G β positive trace L n continuousN defect u U hu
    weak hU aeU κ rate allowance allowed t ht
  have hm : radiusStep (jointErrorRoot c hc start U start) (c.I : ℝ) (c.K : ℝ) (c.duration : ℝ)≤
      radiusStep X (c.I : ℝ) (c.K : ℝ) (c.duration : ℝ) :=
    radiusStep_mono (Real.sqrt_nonneg _) hX le_rfl
      (by exact_mod_cast c.K_nonneg hc) le_rfl duration le_rfl
  have unfolded : radiusStep X (c.I : ℝ) (c.K : ℝ) (c.duration : ℝ)=
      Real.sqrt (X^2+(c.I : ℝ)/4)+Real.sqrt ((c.duration : ℝ)*(c.K : ℝ)/2) := rfl
  have sum : radiusStep (jointErrorRoot c hc start U start) (c.I : ℝ) (c.K : ℝ)
      (c.duration : ℝ)+Real.sqrt (∑ m,allowance m^2)/Real.sqrt 2≤A+B+Ba := by
    linarith
  have stored : 0≤radiusStep (jointErrorRoot c hc start U start) (c.I : ℝ) (c.K : ℝ)
      (c.duration : ℝ)+Real.sqrt (∑ m,allowance m^2)/Real.sqrt 2 :=
    add_nonneg (radiusStep_nonneg _ _ _ _) (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have factor : 0≤g := by
    nlinarith [mul_nonneg nonnegative duration,sq_nonneg (κ*(c.duration : ℝ))]
  exact h.trans (port_step_of_checks nonnegative le_rfl duration range growth stored
    ((mul_le_mul_of_nonneg_left sum factor).trans step))

end
end Navier.FreeSurface.PiecewiseCharge.WindEnvelope
