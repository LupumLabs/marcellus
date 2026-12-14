import Navier.FreeSurface.PiecewiseCharge.ModalMoments

/-! A rational kinetic trace bound and its existing adjoint insertion.
No form-domain membership for a Riesz representative is needed. -/

namespace Navier.FreeSurface.PiecewiseMixedCharge.NormalKinetic

open Set Filter MeasureTheory Finset
open Navier.Semantics
open FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeTraction FreeSurfaceCellCertificate
open Navier.FreeSurface.PiecewiseCharge
open PhysicalModeAdapter ModalCandidate

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def traceWeight (p : Point) (k : Frequency) : ℝ :=
  waveNumber k^2*p.1.depth/p.1.density

theorem traceWeight_pos (p : Point) (k : Frequency) : 0<traceWeight p k := by
  unfold traceWeight
  positivity [waveNumber_pos k,p.2.depth,p.2.density]

theorem scalar_trace_norm_sq (p : Point) (k : Frequency) (u : ScalarH p k) :
    (scalarTrace p k u)^2≤traceWeight p k*‖u‖^2 := by
  let d := (massCoordinates p k).symm u
  have htrace : (trace (d 0))^2≤‖d 0‖^2 := by
    have h := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (trace_bound (d 0))
    simpa only [sq_abs] using h
  have mass : (p.1.density/(waveNumber k^2*p.1.depth))*‖d 0‖^2≤‖massMap p k d‖^2 := by
    rw [massMap_norm_sq]
    have h := mul_nonneg (mul_pos p.2.density p.2.depth).le (sq_nonneg ‖K (d 0)‖)
    have h' := mul_nonneg (mul_pos p.2.density p.2.depth).le (sq_nonneg ‖d 1‖)
    linarith
  have cancel : traceWeight p k*(p.1.density/(waveNumber k^2*p.1.depth))=1 := by
    unfold traceWeight
    field_simp [ne_of_gt p.2.depth,ne_of_gt p.2.density,ne_of_gt (waveNumber_pos k)]
  have slope := mul_le_mul_of_nonneg_left mass (traceWeight_pos p k).le
  rw [← mul_assoc,cancel,one_mul] at slope
  have result : (scalarTrace p k (massCoordinates p k d))^2≤
      traceWeight p k*‖massCoordinates p k d‖^2 := by
    rw [scalarTrace_coordinates,massCoordinates_norm]
    exact htrace.trans slope
  simpa only [d,ContinuousLinearEquiv.apply_symm_apply] using result

theorem normal_trace_norm_sq (p : Point) (k : Frequency) (u : H p k) :
    ‖normalTrace p k u‖^2≤traceWeight p k*‖u‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,mul_sum]
  apply sum_le_sum
  intro phase _
  change ‖scalarTrace p k (u phase)‖^2≤traceWeight p k*‖u phase‖^2
  simpa only [Real.norm_eq_abs,sq_abs] using scalar_trace_norm_sq p k (u phase)

theorem normal_kinetic_norm_sq (p : Point) (k : Frequency) (n : PhaseVector) :
    ‖normalKineticInsert p k n‖^2≤traceWeight p k*‖n‖^2 := by
  let u := normalKineticInsert p k n
  have pairing : ‖u‖^2=inner ℝ n (normalTrace p k u) := by
    rw [← real_inner_self_eq_norm_sq]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  have cauchy := abs_real_inner_le_norm n (normalTrace p k u)
  have traceBound := normal_trace_norm_sq p k u
  have bound : ‖u‖^4≤‖n‖^2*(traceWeight p k*‖u‖^2) := by
    have first : (‖u‖^2)^2≤(‖n‖*‖normalTrace p k u‖)^2 := by
      rw [pairing,← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr cauchy
    have second := mul_le_mul_of_nonneg_left traceBound (sq_nonneg ‖n‖)
    nlinarith
  change ‖u‖^2≤traceWeight p k*‖n‖^2
  by_cases zero : ‖u‖=0
  · calc
      ‖u‖^2=0 := by rw [zero]; norm_num
      _≤traceWeight p k*‖n‖^2 :=
        mul_nonneg (traceWeight_pos p k).le (sq_nonneg _)
  · have positive : 0<‖u‖^2 := sq_pos_of_ne_zero zero
    have product : (‖u‖^2)*(‖u‖^2)≤(‖u‖^2)*(traceWeight p k*‖n‖^2) := by
      nlinarith [bound]
    exact (mul_le_mul_iff_right₀ positive).mp product

theorem normal_momentum_pivot (p : Point) (k : Frequency) (n : PhaseVector) :
    momentumInsert p k (normalLoad p k n)=
      pivot p k (encodeState p k (normalKineticInsert p k n) 0) := by
  ext w
  rw [momentumInsert_apply,normalLoad_kinetic_apply,pivot_apply,state_inner,
    encodeState_velocity,encodeState_heightEnergy,stateInclusion_velocity]
  simp only [smul_zero,inner_zero_left,add_zero]

theorem traceWeight_original (c : CellData) (hc : c.Valid) (m : Fin 3) :
    traceWeight (point c hc) (frequency m)=
      ((parameterScales c.parameters m).q2*(parameterScales c.parameters m).h/
        (parameterScales c.parameters m).rho : ℝ) := by
  have hk0 : (c.parameters 5 : ℝ)≠0 := by exact_mod_cast (hc.1 5).ne'
  have hrho : (c.parameters 1 : ℝ)≠0 := by exact_mod_cast (hc.1 1).ne'
  simp only [traceWeight,point,scaledPoint,originalPoint,parameterScales,waveNumber_sq,
    Rat.cast_mul,Rat.cast_pow,Rat.cast_add,Rat.cast_intCast]
  simp only [waveSquare,frequency,Matrix.cons_val_zero,Matrix.cons_val_one]
  field_simp [hk0,hrho]

end
end Navier.FreeSurface.PiecewiseMixedCharge.NormalKinetic
