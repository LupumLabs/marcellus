import Navier.FreeSurface.PiecewiseCharge.ModalCandidate

/-! The computed flux moments majorize the actual modal residual functional.
All test velocities are covered by the proved coordinate surjectivity.
-/

namespace Navier.FreeSurface.PiecewiseCharge.ModalBounds

open Set Filter MeasureTheory Finset
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeTraction
open Navier.Semantics.FreeSurfaceCellCertificate
open TensorCell PhysicalModeAdapter ModalCandidate

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

theorem test_strain_pair (c : CellData) (hc : c.Valid) (m : Fin 3)
    (a b x y : Fin 2 → L2) :
    inner ℝ (testVelocity c hc m a b) (testVelocity c hc m x y) =
      ∑ p, ((c.parameters 2 : ℝ)/(c.parameters 0 : ℝ)*
        (4*inner ℝ (K (a p)) (K (x p))+
          inner ℝ (a p+((parameterScales c.parameters m).Q : ℝ) • K (K (a p)))
            (x p+((parameterScales c.parameters m).Q : ℝ) • K (K (x p))) /
              ((parameterScales c.parameters m).Q : ℝ)+
          ((parameterScales c.parameters m).q2 : ℝ)*
            (inner ℝ (b p) (y p)+((parameterScales c.parameters m).Q : ℝ)*inner ℝ (K (b p)) (K (y p))))) := by
  rw [PiLp.inner_apply]
  apply sum_congr rfl
  intro p _
  have h := strain_pair (originalPoint c hc) (c.parameters 5) (by exact_mod_cast hc.1 5)
    (frequency m) (a p) (b p) (x p) (y p)
  convert h using 1
  all_goals first
    | rfl
    | simp only [← scales_eq c hc m,RationalScales.real,parameterScales,
        Scales.Q,RationalScales.Q,Rat.cast_mul,Rat.cast_pow]

theorem restoring_parameter (c : CellData) (hc : c.Valid) (m : Fin 3) :
    restoringWeight (point c hc) (frequency m)=((parameterScales c.parameters m).R : ℝ) := by
  have h := restoring (originalPoint c hc) (c.parameters 5) (by exact_mod_cast hc.1 5) (frequency m)
  rw [← scales_eq c hc m] at h
  exact h

theorem residual_apply_test (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ)
    (x y : Fin 2 → L2) :
    residual c hc m start (load c hc m start) t (testVelocity c hc m x y)=
      ∑ p, (
        poloidalResidual ((c.block m p).physical.real (c.block_positive hc m p))
          (powerValue (c.block m p).c ((t-start)/(c.duration : ℝ)))
          (powerValue (c.block m p).ct ((t-start)/(c.duration : ℝ)))
          (scalarCurve (scalarPowers (c.block m p).eta) ((t-start)/(c.duration : ℝ)))
          (scalarCurve (affinePowers (c.block m p).N) ((t-start)/(c.duration : ℝ)))
          (scalarCurve (affinePowers (c.block m p).S) ((t-start)/(c.duration : ℝ))) (x p)+
        transverseResidual ((c.block m p).physical.real (c.block_positive hc m p))
          (powerValue (c.block m p).d ((t-start)/(c.duration : ℝ)))
          (powerValue (c.block m p).dt ((t-start)/(c.duration : ℝ)))
          (scalarCurve (affinePowers (c.block m p).gt) ((t-start)/(c.duration : ℝ))) (y p)) := by
  simp only [ModalCandidate.residual,actualResidual,sub_apply,massDual,ContinuousLinearMap.comp_apply,
    innerSL_apply_apply]
  rw [load_apply_test,velocity_form_test,velocity_rate_test,test_mass_pair,test_strain_pair]
  rw [normalLoad_apply,normalVelocityTrace_inclusion,← normalVelocityTrace_inclusion,
    normal_test,restoring_parameter]
  simp only [PiLp.inner_apply,traceVector,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  simp only [PiLp.smul_apply,real_inner_smul_left,height_form]
  simp only [poloidalResidual,transverseResidual,RationalScales.real,CellData.block,
    RationalScales.Q,Scales.Q,parameterScales,Rat.cast_mul,Rat.cast_pow,Rat.cast_add,
    RCLike.inner_apply,conj_trivial]
  ring

def delta2 (c : CellData) (hc : c.Valid) (m : Fin 3) (theta : ℝ) : ℝ :=
  ∑ p,(c.block m p).delta2 (c.block_positive hc m p) theta

theorem delta2_nonneg (c : CellData) (hc : c.Valid) (m : Fin 3) (theta : ℝ) :
    0 ≤ delta2 c hc m theta := by
  apply sum_nonneg
  intro p _
  exact add_nonneg (deltaW2_nonneg _ _ _ _ _ _ _) (deltaB2_nonneg _ _ _ _ _)

theorem residual_test_bound (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ)
    (x y : Fin 2 → L2) :
    (residual c hc m start (load c hc m start) t (testVelocity c hc m x y))^2 ≤
      delta2 c hc m ((t-start)/(c.duration : ℝ))*‖testVelocity c hc m x y‖^2 := by
  rw [residual_apply_test,test_norm]
  let theta := (t-start)/(c.duration : ℝ)
  let p := (parameterScales c.parameters m).real (parameterScales_positive c.parameters hc.1 m)
  let rw := fun i : Fin 2 => poloidalResidual p
    (powerValue (c.block m i).c theta) (powerValue (c.block m i).ct theta)
    (scalarCurve (scalarPowers (c.block m i).eta) theta)
    (scalarCurve (affinePowers (c.block m i).N) theta)
    (scalarCurve (affinePowers (c.block m i).S) theta) (x i)
  let rb := fun i : Fin 2 => transverseResidual p
    (powerValue (c.block m i).d theta) (powerValue (c.block m i).dt theta)
    (scalarCurve (affinePowers (c.block m i).gt) theta) (y i)
  let dw := fun i : Fin 2 => deltaW2 p
    (powerValue (c.block m i).c theta) (powerValue (c.block m i).ct theta)
    (powerValue (c.block m i).z theta) (scalarCurve (scalarPowers (c.block m i).eta) theta)
    (scalarCurve (affinePowers (c.block m i).N) theta) (scalarCurve (affinePowers (c.block m i).S) theta)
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

theorem residual_norm_sq (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    ‖residual c hc m start (load c hc m start) t‖^2 ≤
      delta2 c hc m ((t-start)/(c.duration : ℝ)) := by
  have hd := delta2_nonneg c hc m ((t-start)/(c.duration : ℝ))
  have bound : ‖residual c hc m start (load c hc m start) t‖ ≤
      Real.sqrt (delta2 c hc m ((t-start)/(c.duration : ℝ))) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    obtain ⟨x,y,rfl⟩ := testVelocity_surjective c hc m v
    have h := residual_test_bound c hc m start t x y
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simpa only [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt hd] using h
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr bound |>.trans_eq (Real.sq_sqrt hd)

end
end Navier.FreeSurface.PiecewiseCharge.ModalBounds
