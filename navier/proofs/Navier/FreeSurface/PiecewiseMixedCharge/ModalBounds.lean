import Navier.FreeSurface.PiecewiseMixedCharge.Charges
import Navier.FreeSurface.PiecewiseMixedCharge.NormalKinetic
import Navier.FreeSurface.PiecewiseMixedCharge.WeakStability

/-! The actual reference residual is split into a strain-dual remainder and
full-state kinetic forcing. Every test is covered, with no stage-zero premise. -/

namespace Navier.FreeSurface.PiecewiseMixedCharge.ModalBounds

open Set Filter MeasureTheory Finset
open Navier.Semantics
open FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeTraction FreeSurfaceModeWeakEnergy FreeSurfaceCellCertificate
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open Navier.FreeSurface.PiecewiseCharge
open TensorCell PhysicalModeAdapter ModalCandidate

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def normalVector (c : CellData) (m : Fin 3) (theta : ℝ) : PhaseVector :=
  WithLp.toLp 2 (fun phase => scalarCurve (lambdaPowers (c.block m phase)) theta)

theorem normalVector_continuous (c : CellData) (m : Fin 3) : Continuous (normalVector c m) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun _ => scalarCurve_continuous _))

def remainder (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    StrongDual ℝ (V (point c hc) (frequency m)) :=
  ModalCandidate.residual c hc m start (load c hc m start) t-
    normalLoad (point c hc) (frequency m) (normalVector c m ((t-start)/(c.duration : ℝ)))

def forcing (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    X (point c hc) (frequency m) :=
  encodeState (point c hc) (frequency m)
    (normalKineticInsert (point c hc) (frequency m)
      (normalVector c m ((t-start)/(c.duration : ℝ))))
    (-discrepancy c hc m start t)

theorem remainder_continuous (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ) :
    Continuous (remainder c hc m start) :=
  (residual_continuous c hc m start _ (ModalMoments.load_continuous c hc m start)).sub
    ((normalLoad _ _).continuous.comp ((normalVector_continuous c m).comp (by fun_prop)))

theorem forcing_continuous (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ) :
    Continuous (forcing c hc m start) := by
  have kinetic : Continuous (fun t => normalKineticInsert (point c hc) (frequency m)
      (normalVector c m ((t-start)/(c.duration : ℝ)))) :=
    (normalKineticInsert _ _).continuous.comp ((normalVector_continuous c m).comp (by fun_prop))
  have height : Continuous (fun t => heightScale (point c hc) (frequency m) •
      (-discrepancy c hc m start t)) :=
    continuous_const.smul (discrepancy_continuous c hc m start).neg
  unfold forcing encodeState energyState
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro component
  cases component
  · exact kinetic
  · exact height

theorem forcing_split (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    forcing c hc m start t=
      encodeState (point c hc) (frequency m)
        (normalKineticInsert (point c hc) (frequency m)
          (normalVector c m ((t-start)/(c.duration : ℝ)))) 0-
      physicalKinematicInsert (point c hc) (frequency m) (discrepancy c hc m start t) := by
  rw [physicalKinematicInsert_apply]
  apply state_ext
  · simp only [forcing,map_sub,encodeState_velocity,sub_zero]
  · simp only [forcing,map_sub,encodeState_heightEnergy,smul_zero,zero_sub,smul_neg]

theorem actual_error_equation (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (u : ℝ → W (point c hc) (frequency m))
    (hu : MemLp u 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) u
      (evolutionRhs _ _ (load c hc m start) u)) :
    HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) (u-form c hc m start)
      (WeakStability.mixedDerivative _ _ (u-form c hc m start)
        (remainder c hc m start) (forcing c hc m start)) := by
  have actual := reference_subtraction c hc m start _ u
    (continuous_time_memLp (ModalMoments.load_continuous c hc m start)) hu weak
  have equation : Navier.Semantics.FreeSurfaceModalCandidateStability.coupledDerivative _ _
      (u-form c hc m start)
      (ModalCandidate.residual c hc m start (load c hc m start))
      (discrepancy c hc m start)=
      WeakStability.mixedDerivative _ _ (u-form c hc m start)
        (remainder c hc m start) (forcing c hc m start) := by
    funext t
    rw [Navier.Semantics.FreeSurfaceModalCandidateStability.coupledDerivative,
      WeakStability.mixedDerivative,forcing_split,map_sub,← NormalKinetic.normal_momentum_pivot]
    simp only [remainder,map_sub]
    abel
  rwa [equation] at actual

theorem remainder_apply_test (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ)
    (x y : Fin 2 → L2) :
    remainder c hc m start t (testVelocity c hc m x y)=
      ∑ phase, (
        poloidalResidual ((c.block m phase).physical.real (c.block_positive hc m phase))
          (powerValue (c.block m phase).c ((t-start)/(c.duration : ℝ)))
          (powerValue (c.block m phase).ct ((t-start)/(c.duration : ℝ)))
          (scalarCurve (scalarPowers (c.block m phase).eta) ((t-start)/(c.duration : ℝ)))
          (scalarCurve (affinePowers (c.block m phase).N) ((t-start)/(c.duration : ℝ))-
            scalarCurve (lambdaPowers (c.block m phase)) ((t-start)/(c.duration : ℝ)))
          (scalarCurve (affinePowers (c.block m phase).S) ((t-start)/(c.duration : ℝ))) (x phase)+
        transverseResidual ((c.block m phase).physical.real (c.block_positive hc m phase))
          (powerValue (c.block m phase).d ((t-start)/(c.duration : ℝ)))
          (powerValue (c.block m phase).dt ((t-start)/(c.duration : ℝ)))
          (scalarCurve (affinePowers (c.block m phase).gt) ((t-start)/(c.duration : ℝ))) (y phase)) := by
  unfold remainder
  rw [sub_apply,PiecewiseCharge.ModalBounds.residual_apply_test,normalLoad_apply,normal_test]
  simp only [normalVector,traceVector,PiLp.inner_apply,RCLike.inner_apply,
    conj_trivial,← sum_sub_distrib]
  apply sum_congr rfl
  intro phase _
  unfold poloidalResidual
  ring

def delta2 (c : CellData) (hc : c.Valid) (m : Fin 3) (theta : ℝ) : ℝ :=
  ∑ p,blockDelta2 (c.block m p) (c.block_positive hc m p) theta

theorem delta2_nonneg (c : CellData) (hc : c.Valid) (m : Fin 3) (theta : ℝ) :
    0 ≤ delta2 c hc m theta := by
  apply sum_nonneg
  intro p _
  exact blockDelta2_nonneg _ _ _

theorem remainder_test_bound (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ)
    (x y : Fin 2 → L2) :
    (remainder c hc m start t (testVelocity c hc m x y))^2 ≤
      delta2 c hc m ((t-start)/(c.duration : ℝ))*‖testVelocity c hc m x y‖^2 := by
  rw [remainder_apply_test,test_norm]
  let theta := (t-start)/(c.duration : ℝ)
  let p := (parameterScales c.parameters m).real (parameterScales_positive c.parameters hc.1 m)
  let rw := fun i : Fin 2 => poloidalResidual p
    (powerValue (c.block m i).c theta) (powerValue (c.block m i).ct theta)
    (scalarCurve (scalarPowers (c.block m i).eta) theta)
    (scalarCurve (affinePowers (c.block m i).N) theta-scalarCurve (lambdaPowers (c.block m i)) theta)
    (scalarCurve (affinePowers (c.block m i).S) theta) (x i)
  let rb := fun i : Fin 2 => transverseResidual p
    (powerValue (c.block m i).d theta) (powerValue (c.block m i).dt theta)
    (scalarCurve (affinePowers (c.block m i).gt) theta) (y i)
  let dw := fun i : Fin 2 => deltaW2 p
    (powerValue (c.block m i).c theta) (powerValue (c.block m i).ct theta)
    (powerValue (c.block m i).z theta) (scalarCurve (scalarPowers (c.block m i).eta) theta)
    (scalarCurve (affinePowers (c.block m i).N) theta-scalarCurve (lambdaPowers (c.block m i)) theta) (scalarCurve (affinePowers (c.block m i).S) theta)
  let db := fun i : Fin 2 => deltaB2 p
    (powerValue (c.block m i).d theta) (powerValue (c.block m i).dt theta)
    (powerValue (c.block m i).zB theta) (scalarCurve (affinePowers (c.block m i).gt) theta)
  have each (i : Fin 2) : (rw i+rb i)^2 ≤
      (dw i+db i)*(poloidalDissipation p (x i)+transverseDissipation p (y i)) := by
    have h := sum_dual_bound
      ![rw i,rb i] ![dw i,db i] ![poloidalDissipation p (x i),transverseDissipation p (y i)]
      (by intro j; fin_cases j; exact deltaW2_nonneg _ _ _ _ _ _ _; exact deltaB2_nonneg _ _ _ _ _)
      (by intro j; fin_cases j; exact poloidalDissipation_nonneg _ _; exact transverseDissipation_nonneg _ _)
      (by intro j; fin_cases j; exact poloidal_dual_bound _ _ _ _ _ _ _ _;
          exact transverse_dual_bound _ _ _ _ _ _)
    simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using h
  have h := sum_dual_bound (fun i => rw i+rb i) (fun i => dw i+db i)
    (fun i => poloidalDissipation p (x i)+transverseDissipation p (y i))
    (fun i => add_nonneg (deltaW2_nonneg _ _ _ _ _ _ _) (deltaB2_nonneg _ _ _ _ _))
    (fun i => add_nonneg (poloidalDissipation_nonneg _ _) (transverseDissipation_nonneg _ _)) each
  exact h

theorem remainder_norm_sq (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    ‖remainder c hc m start t‖^2 ≤
      delta2 c hc m ((t-start)/(c.duration : ℝ)) := by
  have hd := delta2_nonneg c hc m ((t-start)/(c.duration : ℝ))
  have bound : ‖remainder c hc m start t‖ ≤
      Real.sqrt (delta2 c hc m ((t-start)/(c.duration : ℝ))) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    obtain ⟨x,y,rfl⟩ := testVelocity_surjective c hc m v
    have h := remainder_test_bound c hc m start t x y
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simpa only [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt hd] using h
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr bound |>.trans_eq (Real.sq_sqrt hd)

theorem forcing_norm_sq (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    ‖forcing c hc m start t‖^2≤
      ∑ phase,blockG2 (c.block m phase) ((t-start)/(c.duration : ℝ)) := by
  have kinetic := NormalKinetic.normal_kinetic_norm_sq (point c hc) (frequency m)
    (normalVector c m ((t-start)/(c.duration : ℝ)))
  rw [NormalKinetic.traceWeight_original] at kinetic
  have kinetic' : ‖normalKineticInsert (point c hc) (frequency m)
      (normalVector c m ((t-start)/(c.duration : ℝ)))‖^2≤
      ∑ phase,(Cbar2 (c.block m phase) : ℝ)*
        (scalarCurve (lambdaPowers (c.block m phase)) ((t-start)/(c.duration : ℝ)))^2 := by
    simpa only [normalVector,PiLp.norm_sq_eq_of_L2,PiLp.toLp_apply,
      Real.norm_eq_abs,sq_abs,mul_sum,Cbar2,CellData.block,Rat.cast_div,Rat.cast_mul] using kinetic
  have height := ModalMoments.kinematic_square c hc m start t
  rw [physicalKinematicInsert_norm,mul_pow,
    Real.sq_sqrt (restoringWeight_pos _ _).le] at height
  rw [forcing,encodeState_norm_sq,norm_neg,height]
  simpa only [blockG2,sum_add_distrib] using add_le_add kinetic'
    (le_refl (∑ phase,((c.block m phase).physical.R : ℝ)*
      (scalarCurve (c.block m phase).kappa ((t-start)/(c.duration : ℝ)))^2))

end
end Navier.FreeSurface.PiecewiseMixedCharge.ModalBounds
