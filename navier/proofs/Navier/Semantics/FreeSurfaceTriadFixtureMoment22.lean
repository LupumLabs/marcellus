import Navier.Semantics.FreeSurfaceTriadFixtureRational

namespace Navier.Semantics.FreeSurfaceTriadFixtureMoment22
open FreeSurfaceTriadRational FreeSurfaceTriadFixtureRational
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

private def table : Fin 6 → Polynomial := ![![![0/1,0/1,0/1,0/1,0/1],![9/200000,-3/50000,0/1,0/1,3/200000],![-63/2000000,21/500000,0/1,0/1,-21/2000000]],![![0/1,0/1,0/1,0/1,0/1],![9/200000,-3/50000,0/1,0/1,3/200000],![-9/500000,3/125000,0/1,0/1,-3/500000]],![![-1/100,1/75,0/1,0/1,-1/300],![11/1000,-11/750,0/1,0/1,11/3000],![-7/2500,7/1875,0/1,0/1,-7/7500]],![![-1/100,1/75,0/1,0/1,-1/300],![11/1000,-11/750,0/1,0/1,11/3000],![-7/2500,7/1875,0/1,0/1,-7/7500]],![![0/1,0/1,0/1,0/1,0/1],![9/200000,-3/50000,0/1,0/1,3/200000],![-9/500000,3/125000,0/1,0/1,-3/500000]],![![0/1,0/1,0/1,0/1,0/1],![9/200000,-3/50000,0/1,0/1,3/200000],![-63/2000000,21/500000,0/1,0/1,-21/2000000]]]

private theorem primary_eq (m : Fin 6) :
    cosinePolynomial initial derivative (1/10) 2 2 m=table m := by
  fin_cases m <;> funext t d <;> fin_cases t <;> fin_cases d <;> decide +kernel

private theorem secondary_zero (m : Fin 6) :
    sinePolynomial initial derivative (1/10) 2 2 m=(0:Polynomial) := by
  funext t d
  simp [sinePolynomial]

private theorem moment_0 : squareMoment (table 0)=793/18750000000000 := by
  decide +kernel

private theorem moment_1 : squareMoment (table 1)=403/4687500000000 := by
  decide +kernel

private theorem moment_2 : squareMoment (table 2)=14287/1582031250 := by
  decide +kernel

private theorem moment_3 : squareMoment (table 3)=14287/1582031250 := by
  decide +kernel

private theorem moment_4 : squareMoment (table 4)=403/4687500000000 := by
  decide +kernel

private theorem moment_5 : squareMoment (table 5)=793/18750000000000 := by
  decide +kernel

theorem component_moment :
    sumFin (fun m => squareMoment (cosinePolynomial initial derivative (1/10) 2 2 m)+
      squareMoment (sinePolynomial initial derivative (1/10) 2 2 m))=914380987/50625000000000 := by
  have zero_moment : squareMoment (0:Polynomial)=0 := by decide +kernel
  simp_rw [primary_eq,secondary_zero,zero_moment]
  simp only [add_zero]
  change squareMoment (table 0)+(squareMoment (table 1)+(squareMoment (table 2)+
    (squareMoment (table 3)+(squareMoment (table 4)+(squareMoment (table 5)+0)))))=914380987/50625000000000
  rw [moment_0,moment_1,moment_2,moment_3,moment_4,moment_5]
  decide +kernel

end Navier.Semantics.FreeSurfaceTriadFixtureMoment22
