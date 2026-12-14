import Navier.FreeSurface.PiecewiseMixedCharge.ModalBounds
import Navier.FreeSurface.PiecewiseCharge.EnergyHistory

/-! Same-reference physical-half cell and arbitrary-prefix bounds. All mixed
forcing and remainder identities are derived from the actual weak equations. -/

namespace Navier.FreeSurface.PiecewiseMixedCharge.EnergyHistory

open Set Filter MeasureTheory Finset
open Navier.Semantics
open FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeWeakEnergy FreeSurfaceCellCertificate
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open Navier.FreeSurface.PiecewiseCharge
open TensorCell PhysicalModeAdapter ModalCandidate
open PiecewiseCharge.EnergyHistory

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem delta2_continuous (c : CellData) (hc : c.Valid) (m : Fin 3) :
    Continuous (ModalBounds.delta2 c hc m) := by
  unfold ModalBounds.delta2
  exact continuous_finsetSum _ (fun phase _ => blockDelta2_continuous _ (c.block_positive hc m phase))

theorem modeIMix_denotes (c : CellData) (hc : c.Valid) (m : Fin 3) :
    (modeIMix c m : ℝ)=(c.duration : ℝ)*∫ theta in (0 : ℝ)..1,ModalBounds.delta2 c hc m theta := by
  simp only [modeIMix,Rat.cast_sum,ModalBounds.delta2]
  rw [intervalIntegral.integral_finsetSum]
  · rw [mul_sum]
    apply sum_congr rfl
    intro phase _
    exact blockIMix_denotes _ (c.block_positive hc m phase)
  · intro phase _
    exact (blockDelta2_continuous _ (c.block_positive hc m phase)).intervalIntegrable _ _

theorem modeJ_denotes (c : CellData) (m : Fin 3) :
    (modeJ c m : ℝ)=(c.duration : ℝ)*∫ theta in (0 : ℝ)..1,
      ∑ phase,blockG2 (c.block m phase) theta := by
  simp only [modeJ,Rat.cast_sum]
  rw [intervalIntegral.integral_finsetSum]
  · rw [mul_sum]
    apply sum_congr rfl
    intro phase _
    exact blockJ_denotes _
  · intro phase _
    exact (blockG2_continuous _).intervalIntegrable _ _

theorem remainder_full_charge (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ) :
    (∫ t in start..start+(c.duration : ℝ),‖ModalBounds.remainder c hc m start t‖^2)≤
      (modeIMix c m : ℝ) := by
  rw [modeIMix_denotes c hc m,← ModalMoments.physical_time_integral _ _ start
    (ne_of_gt (by exact_mod_cast hc.2))]
  apply intervalIntegral.integral_mono_on (le_add_of_nonneg_right (by exact_mod_cast hc.2.le))
    (((ModalBounds.remainder_continuous c hc m start).norm.pow 2).intervalIntegrable _ _)
    (((delta2_continuous c hc m).comp (by fun_prop)).intervalIntegrable _ _)
  intro t _
  exact ModalBounds.remainder_norm_sq c hc m start t

theorem forcing_full_charge (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ) :
    (∫ t in start..start+(c.duration : ℝ),‖ModalBounds.forcing c hc m start t‖^2)≤
      (modeJ c m : ℝ) := by
  rw [modeJ_denotes,← ModalMoments.physical_time_integral _ _ start
    (ne_of_gt (by exact_mod_cast hc.2))]
  have continuousG : Continuous (fun theta => ∑ phase,blockG2 (c.block m phase) theta) := by
    exact continuous_finsetSum _ (fun phase _ => blockG2_continuous _)
  apply intervalIntegral.integral_mono_on (le_add_of_nonneg_right (by exact_mod_cast hc.2.le))
    (((ModalBounds.forcing_continuous c hc m start).norm.pow 2).intervalIntegrable _ _)
    ((continuousG.comp (by fun_prop)).intervalIntegrable _ _)
  intro t _
  exact ModalBounds.forcing_norm_sq c hc m start t

theorem remainder_prefix_charge (c : CellData) (hc : c.Valid) (m : Fin 3)
    (start t : ℝ) (ht : t∈Icc start (start+(c.duration : ℝ))) :
    (∫ s in start..t,‖ModalBounds.remainder c hc m start s‖^2)≤(modeIMix c m : ℝ) := by
  have shortIntegral := intervalIntegral.integral_mono_interval (μ := volume) (a := start) (b := t)
    (c := start) (d := start+(c.duration : ℝ)) le_rfl ht.1 ht.2
    (ae_of_all _ (fun _ => sq_nonneg _))
    (((ModalBounds.remainder_continuous c hc m start).norm.pow 2).intervalIntegrable _ _)
  exact shortIntegral.trans (remainder_full_charge c hc m start)

theorem forcing_prefix_charge (c : CellData) (hc : c.Valid) (m : Fin 3)
    (start t : ℝ) (ht : t∈Icc start (start+(c.duration : ℝ))) :
    (∫ s in start..t,‖ModalBounds.forcing c hc m start s‖)≤
      Real.sqrt ((c.duration : ℝ)*(modeJ c m : ℝ)) := by
  let f := ModalBounds.forcing c hc m start
  have hf : Continuous f := ModalBounds.forcing_continuous c hc m start
  have order : start≤start+(c.duration : ℝ) := le_add_of_nonneg_right (by exact_mod_cast hc.2.le)
  have whole := integral_norm_square_bound (continuous_time_memLp hf) order
  rw [show start+(c.duration : ℝ)-start=(c.duration : ℝ) by ring] at whole
  have squared : (∫ s in start..start+(c.duration : ℝ),‖f s‖)^2≤
      (c.duration : ℝ)*(modeJ c m : ℝ) := whole.trans
    (mul_le_mul_of_nonneg_left (forcing_full_charge c hc m start) (by exact_mod_cast hc.2.le))
  have wholeBound : (∫ s in start..start+(c.duration : ℝ),‖f s‖)≤
      Real.sqrt ((c.duration : ℝ)*(modeJ c m : ℝ)) :=
    (Real.le_sqrt (intervalIntegral.integral_nonneg_of_forall order (fun _ => norm_nonneg _))
      (mul_nonneg (by exact_mod_cast hc.2.le) (by exact_mod_cast modeJ_nonneg c hc m))).mpr squared
  exact (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (ae_of_all _ (fun _ => norm_nonneg _)) (hf.norm.intervalIntegrable _ _)).trans wholeBound

theorem mode_cell_bound (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (u : ℝ → W (point c hc) (frequency m))
    (U : ℝ → X (point c hc) (frequency m))
    (hu : MemLp u 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) u
      (evolutionRhs _ _ (load c hc m start) u))
    (hU : ContinuousOn U (Icc start (start+(c.duration : ℝ))))
    (aeU : U =ᵐ[timeMeasure start (start+(c.duration : ℝ))] fun t => stateInclusion _ _ (u t))
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    ‖U t-state c hc m start t‖ ≤
      Real.sqrt (‖U start-state c hc m start start‖^2+(modeIMix c m : ℝ)/2)+
        Real.sqrt ((c.duration : ℝ)*(modeJ c m : ℝ)) := by
  have order : start<start+(c.duration : ℝ) := lt_add_of_pos_right start (by exact_mod_cast hc.2)
  have hr := continuous_time_memLp (a := start) (b := start+(c.duration : ℝ))
    (ModalBounds.remainder_continuous c hc m start)
  have hz := continuous_time_memLp (a := start) (b := start+(c.duration : ℝ)) (ModalBounds.forcing_continuous c hc m start)
  obtain ⟨E,hE,aeE,bound,unique⟩ :=
    WeakStability.weak_stability _ _ order
      (u-form c hc m start) (ModalBounds.remainder c hc m start)
      (ModalBounds.forcing c hc m start)
      (hu.sub (continuous_time_memLp (form_continuous c hc m start))) hr hz
      (ModalBounds.actual_error_equation c hc m start u hu weak)
  have agree : EqOn (fun t => U t-state c hc m start t) E
      (Icc start (start+(c.duration : ℝ))) := by
    apply unique _ (hU.sub (state_continuous c hc m start).continuousOn)
    filter_upwards [aeU] with s hs
    simp only [hs,state,Pi.sub_apply,map_sub]
  have hs : start ∈ Icc start (start+(c.duration : ℝ)) := ⟨le_rfl,order.le⟩
  have h := bound start hs t ht ht.1
  rw [← agree hs,← agree ht] at h
  apply h.trans
  apply add_le_add
  · apply Real.sqrt_le_sqrt
    linarith [remainder_prefix_charge c hc m start t ht]
  · exact forcing_prefix_charge c hc m start t ht

/-- The three physical modes and both phases are combined before the final
energy bound. No factor depending on the number of modes is introduced. -/
theorem cell_bound (c : CellData) (hc : c.Valid) (start : ℝ)
    (u : (m : Fin 3) → ℝ → W (point c hc) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m))
    (hu : ∀ m,MemLp (u m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : ∀ m,HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) (u m)
      (evolutionRhs _ _ (load c hc m start) (u m)))
    (hU : ∀ m,ContinuousOn (U m) (Icc start (start+(c.duration : ℝ))))
    (aeU : ∀ m,U m =ᵐ[timeMeasure start (start+(c.duration : ℝ))]
      fun t => stateInclusion _ _ (u m t))
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    jointErrorRoot c hc start U t ≤
      radiusStep (jointErrorRoot c hc start U start) (cellIMix c : ℝ) (cellJ c : ℝ) (c.duration : ℝ) := by
  have h := sharp_aggregation
    (fun m => ‖U m t-state c hc m start t‖)
    (fun m => Real.sqrt (‖U m start-state c hc m start start‖^2+(modeIMix c m : ℝ)/2))
    (fun m => Real.sqrt ((c.duration : ℝ)*(modeJ c m : ℝ)))
    (fun _ => norm_nonneg _) (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    (fun m => mode_cell_bound c hc m start (u m) (U m) (hu m) (weak m) (hU m) (aeU m) t ht)
  have squaresI (m : Fin 3) :
      (Real.sqrt (‖U m start-state c hc m start start‖^2+(modeIMix c m : ℝ)/2))^2=
        ‖U m start-state c hc m start start‖^2+(modeIMix c m : ℝ)/2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (div_nonneg (by exact_mod_cast modeIMix_nonneg c hc m) (by norm_num)))
  have squaresK (m : Fin 3) : (Real.sqrt ((c.duration : ℝ)*(modeJ c m : ℝ)))^2=
      (c.duration : ℝ)*(modeJ c m : ℝ) :=
    Real.sq_sqrt (mul_nonneg (by exact_mod_cast hc.2.le) (by exact_mod_cast modeJ_nonneg c hc m))
  simp_rw [squaresI,squaresK] at h
  simp only [sum_add_distrib,← sum_div,← mul_sum,modeIMix,modeJ,← Rat.cast_sum] at h
  change Real.sqrt (∑ m,‖U m t-state c hc m start t‖^2) ≤
    Real.sqrt ((∑ m,‖U m start-state c hc m start start‖^2)+(cellIMix c : ℝ)/2)+
      Real.sqrt ((c.duration : ℝ)*(cellJ c : ℝ)) at h
  have scaled := div_le_div_of_nonneg_right h (Real.sqrt_nonneg (2 : ℝ))
  rw [jointErrorRoot_norm,jointErrorRoot_norm]
  have hn : 0≤∑ m,‖U m start-state c hc m start start‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have half := physical_half_scaling (Real.sqrt (∑ m,‖U m start-state c hc m start start‖^2))
    (cellIMix c : ℝ) (cellJ c : ℝ) (c.duration : ℝ)
  rw [Real.sq_sqrt hn] at half
  rw [← half]
  exact scaled

theorem outward_cell_bound (c : CellData) (hc : c.Valid) (start : ℝ)
    (u : (m : Fin 3) → ℝ → W (point c hc) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m))
    (hu : ∀ m,MemLp (u m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : ∀ m,HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) (u m)
      (evolutionRhs _ _ (load c hc m start) (u m)))
    (hU : ∀ m,ContinuousOn (U m) (Icc start (start+(c.duration : ℝ))))
    (aeU : ∀ m,U m =ᵐ[timeMeasure start (start+(c.duration : ℝ))]
      fun t => stateInclusion _ _ (u m t))
    (X A B Y Z : ℝ) (hX : jointErrorRoot c hc start U start≤X)
    (hA : Real.sqrt (X^2+(cellIMix c : ℝ)/4)≤A)
    (hB : Real.sqrt ((c.duration : ℝ)*(cellJ c : ℝ)/2)≤B)
    (hY : A+B≤Y) (hZ : Y≤Z)
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    jointErrorRoot c hc start U t≤Z := by
  have h := cell_bound c hc start u U hu weak hU aeU t ht
  have hm : radiusStep (jointErrorRoot c hc start U start) (cellIMix c : ℝ) (cellJ c : ℝ) (c.duration : ℝ)≤
      radiusStep X (cellIMix c : ℝ) (cellJ c : ℝ) (c.duration : ℝ) :=
    radiusStep_mono (Real.sqrt_nonneg _) hX le_rfl
      (by exact_mod_cast cellJ_nonneg c hc) le_rfl (by exact_mod_cast hc.2.le) le_rfl
  exact (h.trans hm).trans ((add_le_add hA hB).trans (hY.trans hZ))

end
end Navier.FreeSurface.PiecewiseMixedCharge.EnergyHistory
