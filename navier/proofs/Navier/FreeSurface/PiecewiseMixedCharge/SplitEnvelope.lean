import Navier.FreeSurface.PiecewiseMixedCharge.SplitModal
import Navier.FreeSurface.PiecewiseCharge.EnergyHistory

/-! The mixed cell bound for an arbitrary split row, from the actual weak
equation. The fixed state split is recovered as a corollary. -/

namespace Navier.FreeSurface.PiecewiseMixedCharge.Split

open Set Filter MeasureTheory Finset
open Navier.Semantics
open FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeTraction FreeSurfaceModeWeakEnergy FreeSurfaceCellCertificate
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open Navier.FreeSurface.PiecewiseCharge
open TensorCell PhysicalModeAdapter ModalCandidate
open PiecewiseCharge.EnergyHistory

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem splitDelta2Mode_continuous (c : CellData) (hc : c.Valid) (s : Row) (m : Fin 3) :
    Continuous (splitDelta2Mode c hc s m) := by
  unfold splitDelta2Mode
  exact continuous_finsetSum _
    (fun phase _ => splitDelta2_continuous _ (c.block_positive hc m phase) _)

theorem modeISplit_denotes (c : CellData) (hc : c.Valid) (s : Row) (m : Fin 3) :
    (modeISplit c s m : ℝ)=(c.duration : ℝ)*∫ theta in (0 : ℝ)..1,
      splitDelta2Mode c hc s m theta := by
  simp only [modeISplit,Rat.cast_sum,splitDelta2Mode]
  rw [intervalIntegral.integral_finsetSum]
  · rw [mul_sum]
    apply sum_congr rfl
    intro phase _
    exact splitI_denotes _ (c.block_positive hc m phase) _
  · intro phase _
    exact (splitDelta2_continuous _ (c.block_positive hc m phase) _).intervalIntegrable _ _

theorem modeJSplit_denotes (c : CellData) (s : Row) (m : Fin 3) :
    (modeJSplit c s m : ℝ)=(c.duration : ℝ)*∫ theta in (0 : ℝ)..1,
      ∑ phase,splitG2 (c.block m phase) (s m phase) theta := by
  simp only [modeJSplit,Rat.cast_sum]
  rw [intervalIntegral.integral_finsetSum]
  · rw [mul_sum]
    apply sum_congr rfl
    intro phase _
    exact splitJ_denotes _ _
  · intro phase _
    exact (splitG2_continuous _ _).intervalIntegrable _ _

theorem splitRemainder_full_charge (c : CellData) (hc : c.Valid) (s : Row) (m : Fin 3)
    (start : ℝ) :
    (∫ t in start..start+(c.duration : ℝ),‖splitRemainder c hc s m start t‖^2)≤
      (modeISplit c s m : ℝ) := by
  rw [modeISplit_denotes c hc s m,← ModalMoments.physical_time_integral _ _ start
    (ne_of_gt (by exact_mod_cast hc.2))]
  apply intervalIntegral.integral_mono_on (le_add_of_nonneg_right (by exact_mod_cast hc.2.le))
    (((splitRemainder_continuous c hc s m start).norm.pow 2).intervalIntegrable _ _)
    (((splitDelta2Mode_continuous c hc s m).comp (by fun_prop)).intervalIntegrable _ _)
  intro t _
  exact splitRemainder_norm_sq c hc s m start t

theorem splitForcing_full_charge (c : CellData) (hc : c.Valid) (s : Row) (m : Fin 3)
    (start : ℝ) :
    (∫ t in start..start+(c.duration : ℝ),‖splitForcing c hc s m start t‖^2)≤
      (modeJSplit c s m : ℝ) := by
  rw [modeJSplit_denotes,← ModalMoments.physical_time_integral _ _ start
    (ne_of_gt (by exact_mod_cast hc.2))]
  have continuousG : Continuous (fun theta => ∑ phase,splitG2 (c.block m phase) (s m phase) theta) :=
    continuous_finsetSum _ (fun phase _ => splitG2_continuous _ _)
  apply intervalIntegral.integral_mono_on (le_add_of_nonneg_right (by exact_mod_cast hc.2.le))
    (((splitForcing_continuous c hc s m start).norm.pow 2).intervalIntegrable _ _)
    ((continuousG.comp (by fun_prop)).intervalIntegrable _ _)
  intro t _
  exact splitForcing_norm_sq c hc s m start t

theorem splitRemainder_prefix_charge (c : CellData) (hc : c.Valid) (s : Row) (m : Fin 3)
    (start t : ℝ) (ht : t∈Icc start (start+(c.duration : ℝ))) :
    (∫ x in start..t,‖splitRemainder c hc s m start x‖^2)≤(modeISplit c s m : ℝ) := by
  have shortIntegral := intervalIntegral.integral_mono_interval (μ := volume) (a := start)
    (b := t) (c := start) (d := start+(c.duration : ℝ)) le_rfl ht.1 ht.2
    (ae_of_all _ (fun _ => sq_nonneg _))
    (((splitRemainder_continuous c hc s m start).norm.pow 2).intervalIntegrable _ _)
  exact shortIntegral.trans (splitRemainder_full_charge c hc s m start)

theorem splitForcing_prefix_charge (c : CellData) (hc : c.Valid) (s : Row) (m : Fin 3)
    (start t : ℝ) (ht : t∈Icc start (start+(c.duration : ℝ))) :
    (∫ x in start..t,‖splitForcing c hc s m start x‖)≤
      Real.sqrt ((c.duration : ℝ)*(modeJSplit c s m : ℝ)) := by
  let f := splitForcing c hc s m start
  have hf : Continuous f := splitForcing_continuous c hc s m start
  have order : start≤start+(c.duration : ℝ) := le_add_of_nonneg_right (by exact_mod_cast hc.2.le)
  have whole := integral_norm_square_bound (continuous_time_memLp hf) order
  rw [show start+(c.duration : ℝ)-start=(c.duration : ℝ) by ring] at whole
  have squared : (∫ x in start..start+(c.duration : ℝ),‖f x‖)^2≤
      (c.duration : ℝ)*(modeJSplit c s m : ℝ) := whole.trans
    (mul_le_mul_of_nonneg_left (splitForcing_full_charge c hc s m start)
      (by exact_mod_cast hc.2.le))
  have wholeBound : (∫ x in start..start+(c.duration : ℝ),‖f x‖)≤
      Real.sqrt ((c.duration : ℝ)*(modeJSplit c s m : ℝ)) :=
    (Real.le_sqrt (intervalIntegral.integral_nonneg_of_forall order (fun _ => norm_nonneg _))
      (mul_nonneg (by exact_mod_cast hc.2.le) (by exact_mod_cast modeJSplit_nonneg c hc s m))).mpr
      squared
  exact (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (ae_of_all _ (fun _ => norm_nonneg _)) (hf.norm.intervalIntegrable _ _)).trans wholeBound

theorem split_mode_cell_bound (c : CellData) (hc : c.Valid) (s : Row) (m : Fin 3)
    (start : ℝ) (u : ℝ → W (point c hc) (frequency m))
    (U : ℝ → X (point c hc) (frequency m))
    (hu : MemLp u 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) u
      (evolutionRhs _ _ (load c hc m start) u))
    (hU : ContinuousOn U (Icc start (start+(c.duration : ℝ))))
    (aeU : U =ᵐ[timeMeasure start (start+(c.duration : ℝ))] fun t => stateInclusion _ _ (u t))
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    ‖U t-state c hc m start t‖ ≤
      Real.sqrt (‖U start-state c hc m start start‖^2+(modeISplit c s m : ℝ)/2)+
        Real.sqrt ((c.duration : ℝ)*(modeJSplit c s m : ℝ)) := by
  have order : start<start+(c.duration : ℝ) := lt_add_of_pos_right start (by exact_mod_cast hc.2)
  have hr := continuous_time_memLp (a := start) (b := start+(c.duration : ℝ))
    (splitRemainder_continuous c hc s m start)
  have hz := continuous_time_memLp (a := start) (b := start+(c.duration : ℝ))
    (splitForcing_continuous c hc s m start)
  obtain ⟨E,_,_,bound,unique⟩ :=
    WeakStability.weak_stability _ _ order
      (u-form c hc m start) (splitRemainder c hc s m start)
      (splitForcing c hc s m start)
      (hu.sub (continuous_time_memLp (form_continuous c hc m start))) hr hz
      (split_error_equation c hc s m start u hu weak)
  have agree : EqOn (fun t => U t-state c hc m start t) E
      (Icc start (start+(c.duration : ℝ))) := by
    apply unique _ (hU.sub (state_continuous c hc m start).continuousOn)
    filter_upwards [aeU] with x hx
    simp only [hx,state,Pi.sub_apply,map_sub]
  have hs : start ∈ Icc start (start+(c.duration : ℝ)) := ⟨le_rfl,order.le⟩
  have h := bound start hs t ht ht.1
  rw [← agree hs,← agree ht] at h
  apply h.trans
  apply add_le_add
  · apply Real.sqrt_le_sqrt
    linarith [splitRemainder_prefix_charge c hc s m start t ht]
  · exact splitForcing_prefix_charge c hc s m start t ht

/-- The mixed cell bound for an arbitrary split row. -/
theorem split_cell_bound (c : CellData) (hc : c.Valid) (s : Row) (start : ℝ)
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
      radiusStep (jointErrorRoot c hc start U start) (cellISplit c s : ℝ) (cellJSplit c s : ℝ)
        (c.duration : ℝ) := by
  have h := sharp_aggregation
    (fun m => ‖U m t-state c hc m start t‖)
    (fun m => Real.sqrt (‖U m start-state c hc m start start‖^2+(modeISplit c s m : ℝ)/2))
    (fun m => Real.sqrt ((c.duration : ℝ)*(modeJSplit c s m : ℝ)))
    (fun _ => norm_nonneg _) (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    (fun m => split_mode_cell_bound c hc s m start (u m) (U m) (hu m) (weak m) (hU m) (aeU m)
      t ht)
  have squaresI (m : Fin 3) :
      (Real.sqrt (‖U m start-state c hc m start start‖^2+(modeISplit c s m : ℝ)/2))^2=
        ‖U m start-state c hc m start start‖^2+(modeISplit c s m : ℝ)/2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _)
      (div_nonneg (by exact_mod_cast modeISplit_nonneg c hc s m) (by norm_num)))
  have squaresK (m : Fin 3) : (Real.sqrt ((c.duration : ℝ)*(modeJSplit c s m : ℝ)))^2=
      (c.duration : ℝ)*(modeJSplit c s m : ℝ) :=
    Real.sq_sqrt (mul_nonneg (by exact_mod_cast hc.2.le)
      (by exact_mod_cast modeJSplit_nonneg c hc s m))
  simp_rw [squaresI,squaresK] at h
  simp only [sum_add_distrib,← sum_div,← mul_sum,modeISplit,modeJSplit,← Rat.cast_sum] at h
  change Real.sqrt (∑ m,‖U m t-state c hc m start t‖^2) ≤
    Real.sqrt ((∑ m,‖U m start-state c hc m start start‖^2)+(cellISplit c s : ℝ)/2)+
      Real.sqrt ((c.duration : ℝ)*(cellJSplit c s : ℝ)) at h
  have scaled := div_le_div_of_nonneg_right h (Real.sqrt_nonneg (2 : ℝ))
  rw [jointErrorRoot_norm,jointErrorRoot_norm]
  have hn : 0≤∑ m,‖U m start-state c hc m start start‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have half := physical_half_scaling (Real.sqrt (∑ m,‖U m start-state c hc m start start‖^2))
    (cellISplit c s : ℝ) (cellJSplit c s : ℝ) (c.duration : ℝ)
  rw [Real.sq_sqrt hn] at half
  rw [← half]
  exact scaled

theorem split_outward_cell_bound (c : CellData) (hc : c.Valid) (s : Row) (start : ℝ)
    (u : (m : Fin 3) → ℝ → W (point c hc) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m))
    (hu : ∀ m,MemLp (u m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : ∀ m,HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) (u m)
      (evolutionRhs _ _ (load c hc m start) (u m)))
    (hU : ∀ m,ContinuousOn (U m) (Icc start (start+(c.duration : ℝ))))
    (aeU : ∀ m,U m =ᵐ[timeMeasure start (start+(c.duration : ℝ))]
      fun t => stateInclusion _ _ (u m t))
    (X A B Y Z : ℝ) (hX : jointErrorRoot c hc start U start≤X)
    (hA : Real.sqrt (X^2+(cellISplit c s : ℝ)/4)≤A)
    (hB : Real.sqrt ((c.duration : ℝ)*(cellJSplit c s : ℝ)/2)≤B)
    (hY : A+B≤Y) (hZ : Y≤Z)
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    jointErrorRoot c hc start U t≤Z := by
  have h := split_cell_bound c hc s start u U hu weak hU aeU t ht
  have hm : radiusStep (jointErrorRoot c hc start U start) (cellISplit c s : ℝ)
      (cellJSplit c s : ℝ) (c.duration : ℝ)≤
      radiusStep X (cellISplit c s : ℝ) (cellJSplit c s : ℝ) (c.duration : ℝ) :=
    radiusStep_mono (Real.sqrt_nonneg _) hX le_rfl
      (by exact_mod_cast cellJSplit_nonneg c hc s) le_rfl (by exact_mod_cast hc.2.le) le_rfl
  exact (h.trans hm).trans ((add_le_add hA hB).trans (hY.trans hZ))

/-- Corollary: the existing state mixed cell bound, recovered from the split. -/
theorem state_cell_bound (c : CellData) (hc : c.Valid) (start : ℝ)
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
      radiusStep (jointErrorRoot c hc start U start) (cellIMix c : ℝ) (cellJ c : ℝ)
        (c.duration : ℝ) :=
  split_cell_bound c hc (stateRow c) start u U hu weak hU aeU t ht

end
end Navier.FreeSurface.PiecewiseMixedCharge.Split
