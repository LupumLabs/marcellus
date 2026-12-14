import Navier.Semantics.FreeSurfaceTriadFixtureRational

namespace Navier.Semantics.FreeSurfaceTriadFixtureMoment01
open FreeSurfaceTriadRational FreeSurfaceTriadFixtureRational
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

private def table : Fin 6 → Polynomial := ![![![0/1,1/10,0/1,0/1,0/1],![0/1,-1/25,0/1,0/1,0/1],![0/1,0,0/1,0/1,0/1]],![![0/1,-2/5,0/1,0/1,0/1],![0/1,7/25,0/1,0/1,0/1],![0/1,0,0/1,0/1,0/1]],![![0/1,0,0/1,0/1,0/1],![0/1,27/20000,0/1,0/1,0/1],![0/1,0,0/1,0/1,0/1]],![![0/1,0,0/1,0/1,0/1],![0/1,0,0/1,0/1,0/1],![0/1,0,0/1,0/1,0/1]],![![0/1,0,0/1,0/1,0/1],![0/1,0,0/1,0/1,0/1],![0/1,0,0/1,0/1,0/1]],![![0/1,0,0/1,0/1,0/1],![0/1,0,0/1,0/1,0/1],![0/1,0,0/1,0/1,0/1]]]

private theorem primary_eq (m : Fin 6) :
    cosinePolynomial initial derivative (1/10) 0 1 m=table m := by
  fin_cases m <;> funext t d <;> fin_cases t <;> fin_cases d <;> decide +kernel

private theorem secondary_zero (m : Fin 6) :
    sinePolynomial initial derivative (1/10) 0 1 m=(0:Polynomial) := by
  funext t d
  simp [sinePolynomial]

private theorem moment_0 : squareMoment (table 0)=49/22500 := by
  decide +kernel

private theorem moment_1 : squareMoment (table 1)=139/5625 := by
  decide +kernel

private theorem moment_2 : squareMoment (table 2)=81/400000000 := by
  decide +kernel

private theorem moment_3 : squareMoment (table 3)=0/1 := by
  decide +kernel

private theorem moment_4 : squareMoment (table 4)=0/1 := by
  decide +kernel

private theorem moment_5 : squareMoment (table 5)=0/1 := by
  decide +kernel

theorem component_moment :
    sumFin (fun m => squareMoment (cosinePolynomial initial derivative (1/10) 0 1 m)+
      squareMoment (sinePolynomial initial derivative (1/10) 0 1 m))=96800729/3600000000 := by
  have zero_moment : squareMoment (0:Polynomial)=0 := by decide +kernel
  simp_rw [primary_eq,secondary_zero,zero_moment]
  simp only [add_zero]
  change squareMoment (table 0)+(squareMoment (table 1)+(squareMoment (table 2)+
    (squareMoment (table 3)+(squareMoment (table 4)+(squareMoment (table 5)+0)))))=96800729/3600000000
  rw [moment_0,moment_1,moment_2,moment_3,moment_4,moment_5]
  decide +kernel

end Navier.Semantics.FreeSurfaceTriadFixtureMoment01
