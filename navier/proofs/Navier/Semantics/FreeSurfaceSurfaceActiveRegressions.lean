import Navier.Semantics.FreeSurfaceSurfaceActiveMoments

/-! Nonzero mixed controls. The off-origin graph control detects omission of
horizontal surface advection as well as evaluating the vertical trace at the
wrong height. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveRegressions
open FreeSurfaceSurfaceActiveAlgebra
open FreeSurfacePoloidalTriadAlgebra (f fp)
open scoped BigOperators
set_option autoImplicit false
noncomputable section

def graphHorizontalAdvection (a : Coeff) (z : Height) (x y : ℝ) : ℝ :=
  ∑ j : Fin 2,velocity a x y (1+height z x y) j.castSucc*heightGradient z x y j

theorem off_origin_height : height raised (Real.pi/2) 0=1/10 := by
  norm_num [height,raised]

theorem off_origin_horizontal_advection :
    graphHorizontalAdvection mixed raised (Real.pi/2) 0=583/1000 := by
  unfold graphHorizontalAdvection
  simp_rw [FreeSurfaceSurfaceActiveMoments.velocity_series]
  norm_num [height,heightGradient,mixed,raised,FreeSurfacePoloidalTriadMoments.series,
    FreeSurfaceSurfaceActiveMoments.velocitySin,FreeSurfaceSurfaceActiveMoments.velocityCos,
    FreeSurfacePoloidalTriadConvection.wave,FreeSurfacePoloidalTriadConvection.phase,
    Fin.sum_univ_succ,Matrix.cons_val_two,f,fp]

theorem off_origin_horizontal_advection_nonzero :
    graphHorizontalAdvection mixed raised (Real.pi/2) 0≠0 := by
  rw [off_origin_horizontal_advection]
  norm_num

theorem off_origin_moving_graph_defect :
    movingGraphDefect mixed raised (Real.pi/2) 0=373/1000 := by
  unfold movingGraphDefect
  change topNormal mixed (Real.pi/2) 0-
    (velocity mixed (Real.pi/2) 0 (1+height raised (Real.pi/2) 0) 2-
      graphHorizontalAdvection mixed raised (Real.pi/2) 0)=373/1000
  rw [off_origin_horizontal_advection,off_origin_height]
  rw [FreeSurfaceSurfaceActiveMoments.velocity_series]
  norm_num [topNormal,mixed,FreeSurfacePoloidalTriadMoments.series,
    FreeSurfaceSurfaceActiveMoments.velocitySin,FreeSurfaceSurfaceActiveMoments.velocityCos,
    FreeSurfacePoloidalTriadConvection.wave,FreeSurfacePoloidalTriadConvection.phase,
    Fin.sum_univ_succ,Matrix.cons_val_two,f,fp]

end
end Navier.Semantics.FreeSurfaceSurfaceActiveRegressions
