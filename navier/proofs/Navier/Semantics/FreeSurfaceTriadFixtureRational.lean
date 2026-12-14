import Navier.Semantics.FreeSurfaceTriadRational

/-! Exact coefficient data for the fixed regression fixture. Each later
component is independently reduced in Lean; generated preparation is not
arithmetic authority. -/
namespace Navier.Semantics.FreeSurfaceTriadFixtureRational
open FreeSurfaceTriadRational
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def initial : Coeff := ![1/10,1/10,0]
def derivative : Coeff := ![-2/5,-7/10,-9/2000]

theorem rate_initial : rate initial=derivative := by
  funext i
  fin_cases i <;> decide +kernel

theorem cosine_symmetric (i j : Fin 3) (m : Fin 6) :
    cosinePolynomial initial derivative (1/10) i j m=
      cosinePolynomial initial derivative (1/10) j i m := by
  funext t d
  fin_cases i <;> fin_cases j <;>
    simp [cosinePolynomial,add_comm]

theorem sine_symmetric (i j : Fin 3) (m : Fin 6) :
    sinePolynomial initial derivative (1/10) i j m=
      sinePolynomial initial derivative (1/10) j i m := by
  funext t d
  fin_cases i <;> fin_cases j <;>
    simp [sinePolynomial]

theorem component_symmetric (i j : Fin 3) :
    sumFin (fun m => squareMoment (cosinePolynomial initial derivative (1/10) i j m)+
      squareMoment (sinePolynomial initial derivative (1/10) i j m))=
    sumFin (fun m => squareMoment (cosinePolynomial initial derivative (1/10) j i m)+
      squareMoment (sinePolynomial initial derivative (1/10) j i m)) := by
  simp_rw [cosine_symmetric i j,sine_symmetric i j]

end Navier.Semantics.FreeSurfaceTriadFixtureRational
