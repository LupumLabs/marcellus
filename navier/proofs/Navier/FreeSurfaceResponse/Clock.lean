import Navier.FreeSurfaceResponse.Temporal

/-! Physical-time rescaling of the exact quadratic interpolation. The native
recorded clock words must be related to this exact map separately; a zero
stage kinematic row alone does not establish the interstage identity. -/

namespace Navier.FreeSurfaceResponse.Temporal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

theorem physical_defect_square_integral (dt c : ℝ) (positive : 0 < dt) :
    (∫ time in (0 : ℝ)..dt, ((3/2)*c*(time/dt-1/3)*(time/dt-1))^2) = dt*c^2/30 := by
  have rescale := intervalIntegral.integral_comp_div
    (fun theta : ℝ => ((3/2)*c*(theta-1/3)*(theta-1))^2)
    (a := 0) (b := dt) positive.ne'
  simpa only [zero_div, div_self positive.ne', kinematic_defect_square_integral,
    smul_eq_mul, mul_div_assoc] using rescale

theorem zero_stage_kinematic_interstage (dt oldEta firstEta lastEta oldE firstE lastE theta : ℝ)
    (positive : 0 < dt)
    (first : stageRate dt oldEta firstEta lastEta 0 = firstE)
    (last : stageRate dt oldEta firstEta lastEta 1 = lastE) :
    quadraticRate dt oldEta firstEta lastEta theta - quadratic oldE firstE lastE theta =
      (3/2)*(3*firstE-lastE-2*oldE)*(theta-1/3)*(theta-1) := by
  rw [kinematic_defect _ _ _ _ _ _ _ _ positive.ne', first, last]
  ring

theorem zero_stage_kinematic_physical_integral
    (dt oldEta firstEta lastEta oldE firstE lastE : ℝ) (positive : 0 < dt)
    (first : stageRate dt oldEta firstEta lastEta 0 = firstE)
    (last : stageRate dt oldEta firstEta lastEta 1 = lastE) :
    (∫ time in (0 : ℝ)..dt,
      (quadraticRate dt oldEta firstEta lastEta (time/dt) -
        quadratic oldE firstE lastE (time/dt))^2) = dt*(3*firstE-lastE-2*oldE)^2/30 := by
  simp_rw [zero_stage_kinematic_interstage _ _ _ _ _ _ _ _ positive first last]
  exact physical_defect_square_integral dt _ positive

end
end Navier.FreeSurfaceResponse.Temporal
