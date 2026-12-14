import Navier.Semantics.FreeSurfaceTriadFixtureMoment00
import Navier.Semantics.FreeSurfaceTriadFixtureMoment01
import Navier.Semantics.FreeSurfaceTriadFixtureMoment02
import Navier.Semantics.FreeSurfaceTriadFixtureMoment11
import Navier.Semantics.FreeSurfaceTriadFixtureMoment12
import Navier.Semantics.FreeSurfaceTriadFixtureMoment22

namespace Navier.Semantics.FreeSurfaceTriadFixture
open FreeSurfaceTriadAlgebra FreeSurfaceTriadPolynomial
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
noncomputable section

def initial : Coeff := ![1/10,1/10,0]

theorem nonlinear_euler_rate : rate initial= ![-2/5,-7/10,-9/2000] := by
  funext i
  fin_cases i
  · change -4*(1/10:ℝ)-3*(1/10)*0/4= -2/5
    norm_num
  · change -7*(1/10:ℝ)+3*(1/10)*0/4= -7/10
    norm_num
  · change -8*(0:ℝ)-9*(1/10)*(1/10)/20= -9/2000
    norm_num

theorem third_endpoint : endpoint initial (1/10) 2= -9/20000 := by
  change (0:ℝ)+(1/10)*(-8*0-9*(1/10)*(1/10)/20)= -9/20000
  norm_num

private def rationalInitial : FreeSurfaceTriadRational.Coeff := FreeSurfaceTriadFixtureRational.initial

private theorem rationalInitial_cast : FreeSurfaceTriadRational.castCoeff rationalInitial=initial := by
  funext i
  fin_cases i <;> norm_num [rationalInitial,initial,FreeSurfaceTriadRational.castCoeff,FreeSurfaceTriadFixtureRational.initial]

private theorem rational_budget :
    FreeSurfaceTriadRational.cellBudget rationalInitial
      (FreeSurfaceTriadRational.rate rationalInitial) (1/10)=
        (1088555910938063/113400000000000000:ℚ) := by
  change FreeSurfaceTriadRational.cellBudget FreeSurfaceTriadFixtureRational.initial
    (FreeSurfaceTriadRational.rate FreeSurfaceTriadFixtureRational.initial) (1/10)=_
  rw [FreeSurfaceTriadFixtureRational.rate_initial]
  let C (i j : Fin 3) : ℚ := FreeSurfaceTriadRational.sumFin (fun m =>
    FreeSurfaceTriadRational.squareMoment (FreeSurfaceTriadRational.cosinePolynomial
      FreeSurfaceTriadFixtureRational.initial FreeSurfaceTriadFixtureRational.derivative (1/10) i j m)+
    FreeSurfaceTriadRational.squareMoment (FreeSurfaceTriadRational.sinePolynomial
      FreeSurfaceTriadFixtureRational.initial FreeSurfaceTriadFixtureRational.derivative (1/10) i j m))
  have c00 : C 0 0=9/25000000 := FreeSurfaceTriadFixtureMoment00.component_moment
  have c01 : C 0 1=96800729/3600000000 := FreeSurfaceTriadFixtureMoment01.component_moment
  have c02 : C 0 2=4161653992463/26250000000000 := FreeSurfaceTriadFixtureMoment02.component_moment
  have c11 : C 1 1=9/25000000 := FreeSurfaceTriadFixtureMoment11.component_moment
  have c12 : C 1 2=1374972365029/210000000000000 := FreeSurfaceTriadFixtureMoment12.component_moment
  have c22 : C 2 2=914380987/50625000000000 := FreeSurfaceTriadFixtureMoment22.component_moment
  have c10 : C 1 0=C 0 1 := FreeSurfaceTriadFixtureRational.component_symmetric 1 0
  have c20 : C 2 0=C 0 2 := FreeSurfaceTriadFixtureRational.component_symmetric 2 0
  have c21 : C 2 1=C 1 2 := FreeSurfaceTriadFixtureRational.component_symmetric 2 1
  change (1/10:ℚ)/4*((C 0 0+(C 0 1+(C 0 2+0)))+
    ((C 1 0+(C 1 1+(C 1 2+0)))+((C 2 0+(C 2 1+(C 2 2+0)))+0)))=_
  rw [c10,c20,c21,c00,c01,c02,c11,c12,c22]
  decide +kernel

theorem exact_cell_budget :
    cellBudget initial (rate initial) (1/10)=1088555910938063/113400000000000000 := by
  have cast_eq := FreeSurfaceTriadRational.cellBudget_cast rationalInitial
    (FreeSurfaceTriadRational.rate rationalInitial) (1/10)
  simp only [FreeSurfaceTriadRational.rate_cast,rationalInitial_cast,rational_budget] at cast_eq
  norm_num at cast_eq
  exact cast_eq.symm

theorem below_work_tolerance : cellBudget initial (rate initial) (1/10)<96/10000 := by
  rw [exact_cell_budget]
  norm_num

theorem leading_vertical_coefficient :
    cosinePolynomial initial (rate initial) (1/10) 2 2 5 2 4= -21/2000000 := by
  have exact_rat : FreeSurfaceTriadRational.cosinePolynomial rationalInitial
      (FreeSurfaceTriadRational.rate rationalInitial) (1/10) 2 2 5 2 4=
        (-21/2000000:ℚ) := by decide +kernel
  have cast_eq := FreeSurfaceTriadRational.cosinePolynomial_cast rationalInitial
    (FreeSurfaceTriadRational.rate rationalInitial) (1/10) 2 2 5 2 4
  simp only [FreeSurfaceTriadRational.rate_cast,rationalInitial_cast,exact_rat] at cast_eq
  norm_num at cast_eq
  simpa only [neg_div] using cast_eq.symm

theorem leading_cross_coefficient :
    sinePolynomial initial (rate initial) (1/10) 1 2 5 2 3=21/2000000 := by
  have exact_rat : FreeSurfaceTriadRational.sinePolynomial rationalInitial
      (FreeSurfaceTriadRational.rate rationalInitial) (1/10) 1 2 5 2 3=
        (21/2000000:ℚ) := by decide +kernel
  have cast_eq := FreeSurfaceTriadRational.sinePolynomial_cast rationalInitial
    (FreeSurfaceTriadRational.rate rationalInitial) (1/10) 1 2 5 2 3
  simp only [FreeSurfaceTriadRational.rate_cast,rationalInitial_cast,exact_rat] at cast_eq
  norm_num at cast_eq
  exact cast_eq.symm

end
end Navier.Semantics.FreeSurfaceTriadFixture
