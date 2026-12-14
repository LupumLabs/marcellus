import Navier.Semantics.FreeSurfaceSurfaceActiveHistory
import Navier.Semantics.FreeSurfaceSurfaceActiveRegressions

/-! The same nondegenerate mixed from-rest history has exact reference
kinematics and a nonzero moving-graph defect. In particular the horizontal
advection term is tested away from the symmetry point where it vanishes. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics
open FreeSurfaceSurfaceActiveAlgebra FreeSurfaceSurfaceActiveMoments FreeSurfaceSurfaceActiveHistory
open FreeSurfacePoloidalTriadMoments (series)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

def mixedRate : Coeff := fun i =>
  if i.val=0 then 3 else if i.val=1 then 3 else if i.val=2 then 3 else
    if i.val=3 then -210/317 else if i.val=4 then 225/317 else 15/8
theorem mixed_rate_contact : mixedFromRest.rate=mixedRate := by
  funext i
  rw [mixedFromRest_rate]
  fin_cases i <;> norm_num [mixedRate,Fin.ext_iff]
theorem mixed_velocity (t : ℝ) : velocityAt mixedFromRest t=t • mixedRate := by
  funext i
  simp only [velocityAt,show mixedFromRest.initial=0 from rfl,
    show mixedFromRest.anchor=0 from rfl,mixed_rate_contact,Pi.zero_apply,zero_add,sub_zero,
    Pi.smul_apply,smul_eq_mul]

/-- A height-sum coefficient only. Its separate kinetic projection/capture
interpretation requires the physical-to-modal contact proof. -/
def heightSumCoefficient : ℝ := 6555/5072
theorem mixed_height_sum (t : ℝ) :
    heightAt mixedFromRest t 0+heightAt mixedFromRest t 1=heightSumCoefficient*t^2 := by
  rw [mixedFromRest_heights]
  norm_num [heightSumCoefficient]
  ring

theorem mixed_origin_graph_defect (t : ℝ) :
    movingGraphDefect (velocityAt mixedFromRest t) (heightAt mixedFromRest t) 0 0=
      (210/317-4*heightSumCoefficient)*heightSumCoefficient*t^3+
        (420/317-2*heightSumCoefficient)*heightSumCoefficient^2*t^5+
          (210/317)*heightSumCoefficient^3*t^7 := by
  rw [movingGraphDefect_origin,mixed_velocity,mixedFromRest_heights]
  norm_num [mixedRate,heightSumCoefficient,FreeSurfacePoloidalTriadAlgebra.f]
  ring

theorem mixed_origin_seventh_order {t : ℝ} (positive : 0<t) :
    0<movingGraphDefect (velocityAt mixedFromRest t) (heightAt mixedFromRest t) 0 0-
      ((210/317-4*heightSumCoefficient)*heightSumCoefficient*t^3+
        (420/317-2*heightSumCoefficient)*heightSumCoefficient^2*t^5) := by
  rw [mixed_origin_graph_defect]
  have same :
      (210/317-4*heightSumCoefficient)*heightSumCoefficient*t^3+
        (420/317-2*heightSumCoefficient)*heightSumCoefficient^2*t^5+
          (210/317)*heightSumCoefficient^3*t^7-
      ((210/317-4*heightSumCoefficient)*heightSumCoefficient*t^3+
        (420/317-2*heightSumCoefficient)*heightSumCoefficient^2*t^5)=
          (210/317)*heightSumCoefficient^3*t^7 := by ring
  rw [same]
  unfold heightSumCoefficient
  positivity

def horizontalGraphAdvection (a : Coeff) (z : Height) (x y : ℝ) : ℝ :=
  ∑ j : Fin 2,velocity a x y (1+height z x y) j.castSucc*heightGradient z x y j

theorem mixed_advection_off_axis (t : ℝ) :
    horizontalGraphAdvection (velocityAt mixedFromRest t) (heightAt mixedFromRest t) (Real.pi/2) 0=
      (225/634)*t^3*(2142/317+(1512/317)*(15*t^2/16)-(630/317)*(15*t^2/16)^2) := by
  unfold horizontalGraphAdvection
  rw [mixed_velocity,mixedFromRest_heights]
  simp_rw [velocity_series]
  norm_num [height,heightGradient,series,velocityCos,velocitySin,mixedRate,
    FreeSurfacePoloidalTriadConvection.wave,FreeSurfacePoloidalTriadConvection.phase,
    FreeSurfacePoloidalTriadAlgebra.f,FreeSurfacePoloidalTriadAlgebra.fp,Fin.sum_univ_succ]
  ring

theorem mixed_graph_defect_off_axis (t : ℝ) :
    movingGraphDefect (velocityAt mixedFromRest t) (heightAt mixedFromRest t) (Real.pi/2) 0=
      -(15/8)*t*(2*(15*t^2/16)+(15*t^2/16)^2)+
        (225/634)*t^3*(2142/317+(1512/317)*(15*t^2/16)-(630/317)*(15*t^2/16)^2) := by
  change topNormal (velocityAt mixedFromRest t) (Real.pi/2) 0-
    (velocity (velocityAt mixedFromRest t) (Real.pi/2) 0
      (1+height (heightAt mixedFromRest t) (Real.pi/2) 0) 2-
      horizontalGraphAdvection (velocityAt mixedFromRest t) (heightAt mixedFromRest t) (Real.pi/2) 0)=_
  rw [mixed_advection_off_axis,mixed_velocity,mixedFromRest_heights,vertical_velocity]
  norm_num [height,topNormal,mixedRate]
  ring

theorem mixed_small_time_advection :
    0<horizontalGraphAdvection (velocityAt mixedFromRest (1/100))
      (heightAt mixedFromRest (1/100)) (Real.pi/2) 0 := by
  rw [mixed_advection_off_axis]
  norm_num
theorem mixed_small_time_graph_defect :
    movingGraphDefect (velocityAt mixedFromRest (1/100))
      (heightAt mixedFromRest (1/100)) (Real.pi/2) 0<0 := by
  rw [mixed_graph_defect_off_axis]
  norm_num

theorem reference_does_not_give_graph_kinematics :
    HasDerivAt (fun t => height (heightAt mixedFromRest t) (Real.pi/2) 0)
      (topNormal (velocityAt mixedFromRest (1/100)) (Real.pi/2) 0) (1/100) ∧
    0<heightAt mixedFromRest (1/100) 0 ∧ 0<heightAt mixedFromRest (1/100) 1 ∧
    0<horizontalGraphAdvection (velocityAt mixedFromRest (1/100))
      (heightAt mixedFromRest (1/100)) (Real.pi/2) 0 ∧
    movingGraphDefect (velocityAt mixedFromRest (1/100))
      (heightAt mixedFromRest (1/100)) (Real.pi/2) 0≠0 := by
  have positive := mixedFromRest_both_heights_positive (by norm_num : (0:ℝ)<1/100)
  exact ⟨exact_reference_kinematics _ _ _ _,positive.1,positive.2,mixed_small_time_advection,
    ne_of_lt mixed_small_time_graph_defect⟩

end
end Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics
