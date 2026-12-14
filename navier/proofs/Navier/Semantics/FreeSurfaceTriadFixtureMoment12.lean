import Navier.Semantics.FreeSurfaceTriadFixtureRational

namespace Navier.Semantics.FreeSurfaceTriadFixtureMoment12
open FreeSurfaceTriadRational FreeSurfaceTriadFixtureRational
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

private def table : Fin 6 → Polynomial := ![![![-1/10,0/1,1/5,0/1,0/1],![-8003/200000,0/1,0/1,3/200000,0/1],![21/2000000,0/1,0/1,-21/2000000,0/1]],![![0/1,0/1,0,0/1,0/1],![3/100000,0/1,0/1,-3/100000,0/1],![-3/250000,0/1,0/1,3/250000,0/1]],![![-67/12000,0/1,9/4000,1/300,0/1],![193/60000,0/1,0/1,-11/3000,0/1],![-7/7500,0/1,0/1,7/7500,0/1]],![![1/300,0/1,0,-1/300,0/1],![-11/3000,0/1,0/1,11/3000,0/1],![7/7500,0/1,0/1,-7/7500,0/1]],![![0,0/1,0,0,0/1],![0,0/1,0/1,0,0/1],![0,0/1,0/1,0,0/1]],![![0/1,0/1,0,0/1,0/1],![3/200000,0/1,0/1,-3/200000,0/1],![-21/2000000,0/1,0/1,21/2000000,0/1]]]

private theorem primary_eq (m : Fin 6) :
    sinePolynomial initial derivative (1/10) 1 2 m=table m := by
  fin_cases m <;> funext t d <;> fin_cases t <;> fin_cases d <;> decide +kernel

private theorem secondary_zero (m : Fin 6) :
    cosinePolynomial initial derivative (1/10) 1 2 m=(0:Polynomial) := by
  funext t d
  simp [cosinePolynomial]

private theorem moment_0 : squareMoment (table 0)=2744199854941/420000000000000 := by
  decide +kernel

private theorem moment_1 : squareMoment (table 1)=837/8750000000000 := by
  decide +kernel

private theorem moment_2 : squareMoment (table 2)=66997/6000000000 := by
  decide +kernel

private theorem moment_3 : squareMoment (table 3)=157/62500000 := by
  decide +kernel

private theorem moment_4 : squareMoment (table 4)=0/1 := by
  decide +kernel

private theorem moment_5 : squareMoment (table 5)=1647/140000000000000 := by
  decide +kernel

theorem component_moment :
    sumFin (fun m => squareMoment (cosinePolynomial initial derivative (1/10) 1 2 m)+
      squareMoment (sinePolynomial initial derivative (1/10) 1 2 m))=1374972365029/210000000000000 := by
  have zero_moment : squareMoment (0:Polynomial)=0 := by decide +kernel
  simp_rw [primary_eq,secondary_zero,zero_moment]
  simp only [zero_add]
  change squareMoment (table 0)+(squareMoment (table 1)+(squareMoment (table 2)+
    (squareMoment (table 3)+(squareMoment (table 4)+(squareMoment (table 5)+0)))))=1374972365029/210000000000000
  rw [moment_0,moment_1,moment_2,moment_3,moment_4,moment_5]
  decide +kernel

end Navier.Semantics.FreeSurfaceTriadFixtureMoment12
