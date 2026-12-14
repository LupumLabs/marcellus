import Navier.Semantics.FreeSurfaceSurfaceActiveProjection

/-! Actual mixed top convective kinetic flux. Its equality with nonlinear bulk
energy work is derived from two physical integral identities, not zeroed by an
impermeable-boundary assumption. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveFlux
open FreeSurfaceSurfaceActiveAlgebra FreeSurfaceSurfaceActiveConvection
open FreeSurfaceSurfaceActiveSpectrum FreeSurfaceSurfaceActiveFourier FreeSurfaceSurfaceActiveProjection
open FreeSurfaceSurfaceActiveHistory FreeSurfaceTriadGreen
open FreeSurfacePoloidalTriadAlgebra (f fp)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

theorem sum_series {ι : Type} [Fintype ι] (c s : ι → Fin 9 → ℝ) (p : ℝ×ℝ) :
    (∑ i,series (c i) (s i) p)=series (fun m => ∑ i,c i m) (fun m => ∑ i,s i m) p := by
  unfold series
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Finset.sum_add_distrib,Finset.sum_mul]

theorem series_div (c s : Fin 9 → ℝ) (d : ℝ) (p : ℝ×ℝ) :
    series c s p/d=series (fun m => c m/d) (fun m => s m/d) p := by
  unfold series
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  ring

def kineticMean (a : Coeff) (r : ℝ) : ℝ :=
  (∑ i,meanProduct (velocityC a r i) (velocityS a r i) (velocityC a r i) (velocityS a r i))/2
def kineticCosine (a : Coeff) (r : ℝ) (m : Fin 9) : ℝ :=
  (∑ i,cosineProduct (velocityC a r i) (velocityS a r i) (velocityC a r i) (velocityS a r i) m)/2
def kineticSine (a : Coeff) (r : ℝ) (m : Fin 9) : ℝ :=
  (∑ i,sineProduct (velocityC a r i) (velocityS a r i) (velocityC a r i) (velocityS a r i) m)/2

theorem kinetic_series (a : Coeff) (x y r : ℝ) :
    (∑ i,velocity a x y r i^2)/2=kineticMean a r+series (kineticCosine a r) (kineticSine a r) (x,y) := by
  unfold kineticMean kineticCosine kineticSine
  simp_rw [velocity_primary,pow_two,series_product]
  rw [Finset.sum_add_distrib,add_div]
  congr 1
  change (∑ i,series
    (cosineProduct (velocityC a r i) (velocityS a r i) (velocityC a r i) (velocityS a r i))
    (sineProduct (velocityC a r i) (velocityS a r i) (velocityC a r i) (velocityS a r i)) (x,y))/2=_
  rw [sum_series,series_div]

def normalCosine (a : Coeff) (m : Fin 9) : ℝ :=
  if m.val=0 then a 4 else if m.val=1 then a 5 else 0

theorem normal_series (a : Coeff) (x y : ℝ) :
    topNormal a x y=series (normalCosine a) 0 (x,y) := by
  simp [topNormal,normalCosine,series,phase,wave,Fin.sum_univ_succ]

def topFlux (a : Coeff) : ℝ :=
  a 2*(a 4*a 1+a 3*a 5/2+a 0*a 5/4+3*a 4*a 5/4)

theorem physical_top_flux (a : Coeff) :
    horizontalIntegral (fun p => velocity a p.1 p.2 1 2*(∑ i,velocity a p.1 p.2 1 i^2)/2)=topFlux a := by
  have integrand : (fun p : ℝ×ℝ => velocity a p.1 p.2 1 2*(∑ i,velocity a p.1 p.2 1 i^2)/2)=
      fun p => (kineticMean a 1+series (kineticCosine a 1) (kineticSine a 1) p)*series (normalCosine a) 0 p := by
    funext p
    calc
      _ = ((∑ i,velocity a p.1 p.2 1 i^2)/2)*topNormal a p.1 p.2 := by
        rw [top_normal]
        ring
      _ = _ := by rw [kinetic_series,normal_series]
  rw [integrand,horizontal_mean_bilinear]
  simp only [Pi.zero_apply,mul_zero,add_zero]
  norm_num [normalCosine,kineticCosine,cosineProduct,cosineCosine,sineSine,plus,minus,
    velocityC,velocityS,embed,FreeSurfaceSurfaceActiveMoments.velocityCos,
    FreeSurfaceSurfaceActiveMoments.velocitySin,Fintype.sum_prod_type,Fin.sum_univ_succ,f,fp,topFlux]
  ring

theorem nonlinear_energy_flux (a : Coeff) : nonlinearWork a a=topFlux a := by
  simp [nonlinearWork,projectedConvection,topFlux,Fin.sum_univ_succ]
  ring

theorem physical_bulk_energy_flux (a : Coeff) :
    slabIntegral (fun p => ∑ i,convection a p.1.1 p.1.2 p.2 i*velocity a p.1.1 p.1.2 p.2 i)=
      horizontalIntegral (fun p => velocity a p.1 p.2 1 2*(∑ i,velocity a p.1 p.2 1 i^2)/2) := by
  rw [physical_projected_convection,physical_top_flux]
  exact nonlinear_energy_flux a

theorem mixed_flux : topFlux mixed=5/2 := by norm_num [topFlux,mixed]
theorem topFlux_smul (a : Coeff) (t : ℝ) : topFlux (fun i => t*a i)=t^3*topFlux a := by
  unfold topFlux
  ring

theorem mixedFromRest_flux (t : ℝ) : topFlux (velocityAt mixedFromRest t)=59535/5072*t^3 := by
  have initial : mixedFromRest.initial=0 := rfl
  have anchor : mixedFromRest.anchor=0 := rfl
  have path : velocityAt mixedFromRest t=fun i => t*mixedFromRest.rate i := by
    funext i
    simp [velocityAt,initial,anchor]
  rw [path,topFlux_smul]
  have coefficient : topFlux mixedFromRest.rate=59535/5072 := by
    unfold topFlux
    simp only [mixedFromRest_rate]
    norm_num [Fin.ext_iff]
  rw [coefficient]
  ring

theorem mixedFromRest_flux_positive {t : ℝ} (positive : 0<t) : 0<topFlux (velocityAt mixedFromRest t) := by
  rw [mixedFromRest_flux]
  positivity

end
end Navier.Semantics.FreeSurfaceSurfaceActiveFlux
