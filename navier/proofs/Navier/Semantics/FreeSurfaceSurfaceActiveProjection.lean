import Navier.Semantics.FreeSurfaceSurfaceActiveConvection
import Navier.Semantics.FreeSurfaceSurfaceActiveCoefficients
import Navier.Semantics.FreeSurfaceSurfaceActiveFourier
import Navier.Semantics.FreeSurfaceSurfaceActiveHistory

/-! Exact physical nonlinear projected work and the full mass solve. These
nonlinear rates are distinct from the coupled-linear-reference rates. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveProjection
open Set MeasureTheory FreeSurfaceSurfaceActiveAlgebra FreeSurfaceSurfaceActiveConvection
open FreeSurfaceSurfaceActiveSpectrum FreeSurfaceSurfaceActiveFourier
open FreeSurfaceSurfaceActiveCoefficients
open FreeSurfaceSurfaceActiveMoments (mass massApply massInverse massApply_represents massApply_inverse stiffness)
open FreeSurfaceSurfaceActiveWork
open FreeSurfaceTriadGreen
open FreeSurfacePoloidalTriadMoments (horizontal_sum polynomial_integral)
open FreeSurfaceTriadMoments (slabIntegral_fiber)
open FreeSurfacePoloidalTriadAlgebra (f fp fpp)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

def velocityCos (a : Coeff) (r : ℝ) (m : Fin 9) (i : Fin 3) : ℝ :=
  if h : m.val<3 then velocityC a r i ⟨m.val,h⟩ else 0
def velocitySin (a : Coeff) (r : ℝ) (m : Fin 9) (i : Fin 3) : ℝ :=
  if h : m.val<3 then velocityS a r i ⟨m.val,h⟩ else 0

theorem velocity_series (a : Coeff) (x y r : ℝ) (i : Fin 3) :
    velocity a x y r i=series (fun m => velocityCos a r m i) (fun m => velocitySin a r m i) (x,y) := by
  rw [velocity_primary]
  simp [primarySeries,series,primary,phase,wave,velocityCos,velocitySin,Fin.sum_univ_succ]

theorem convection_series (a : Coeff) (x y r : ℝ) (i : Fin 3) :
    convection a x y r i=mean a r i+series (fun m => cosine a r m i) (fun m => sine a r m i) (x,y) := by
  rw [full_convection_eq]
  rfl

@[fun_prop] theorem horizontal_velocity_continuous (a : Coeff) (r : ℝ) (i : Fin 3) :
    Continuous (fun p : ℝ×ℝ => velocity a p.1 p.2 r i) := by
  simp_rw [velocity_series]
  exact series_continuous _ _
@[fun_prop] theorem horizontal_convection_continuous (a : Coeff) (r : ℝ) (i : Fin 3) :
    Continuous (fun p : ℝ×ℝ => convection a p.1 p.2 r i) := by
  simp_rw [convection_series]
  exact continuous_const.add (series_continuous _ _)

def projectionPolynomial (a : Coeff) (i : Fin 6) : Fin 7 → ℝ :=
  if i.val=0 then ![0,0,0,a 2*a 5/4+a 1*a 2/2,0,0,0] else
  if i.val=1 then ![0,0,0,a 2*a 4-a 2*a 3-2*a 0*a 2,a 2*a 3,0,0] else
  if i.val=2 then ![0,0,0,
    3*a 4*a 5/4-3*a 3*a 5/4-a 1*a 4+a 1*a 3-a 0*a 5/4+3*a 0*a 1/2,
    11*a 3*a 5/4-2*a 1*a 3,0,0] else
  if i.val=3 then ![0,0,0,-3*a 2*a 5-4*a 1*a 2,
    9*a 2*a 5/2+6*a 1*a 2,a 2*a 5/2,-a 2*a 5/2] else
  if i.val=4 then ![0,0,0,3*a 2*a 5+4*a 1*a 2,0,-a 2*a 5/2,0] else
    ![0,0,0,-3*a 2*a 4/4+3*a 2*a 3/4+a 0*a 2,-a 2*a 3,
      a 2*a 4/2-a 2*a 3/2,a 2*a 3/2]
def projectionProfile (a : Coeff) (r : ℝ) (i : Fin 6) : ℝ :=
  ∑ d,projectionPolynomial a i d*r^d.val
def projectedConvection (a : Coeff) (i : Fin 6) : ℝ :=
  if i.val=0 then a 2*a 5/16+a 1*a 2/8 else
  if i.val=1 then a 2*a 4/4-a 2*a 3/20-a 0*a 2/2 else
  if i.val=2 then 3*a 4*a 5/16+29*a 3*a 5/80-a 1*a 4/4-3*a 1*a 3/20-a 0*a 5/16+3*a 0*a 1/8 else
  if i.val=3 then 17*a 2*a 5/105+a 1*a 2/5 else
  if i.val=4 then 2*a 2*a 5/3+a 1*a 2 else
    -5*a 2*a 4/48-41*a 2*a 3/1680+a 0*a 2/4

theorem selected_product (a b : Coeff) (r : ℝ) (i : Fin 3) (m : Fin 9) :
    (cosine a r m i*velocityCos b r m i+sine a r m i*velocitySin b r m i)/2=
      if h : m.val<3 then
        ((if i.val=2 then primaryCosine a r ⟨m.val,h⟩ else 0)*velocityC b r i ⟨m.val,h⟩+
          primarySine a r ⟨m.val,h⟩ i*velocityS b r i ⟨m.val,h⟩)/2 else 0 := by
  by_cases h : m.val<3
  · simp only [velocityCos,velocitySin,dif_pos h]
    have ci : cosine a r m i=if i.val=2 then primaryCosine a r ⟨m.val,h⟩ else 0 := by
      fin_cases i
      · simpa using cosine_horizontal a r m 0
      · simpa using cosine_horizontal a r m 1
      · exact cosine_primary_vertical a r ⟨m.val,h⟩
    have si : sine a r m i=primarySine a r ⟨m.val,h⟩ i := sine_primary a r ⟨m.val,h⟩ i
    rw [ci,si]
  · simp [velocityCos,velocitySin,h]

theorem projection_horizontal (a b : Coeff) (r : ℝ) :
    horizontalIntegral (fun p => ∑ i,convection a p.1 p.2 r i*velocity b p.1 p.2 r i)=
      ∑ i,projectionProfile a r i*b i := by
  rw [horizontal_sum (fun i p => convection a p.1 p.2 r i*velocity b p.1 p.2 r i)
    (fun i => (horizontal_convection_continuous a r i).mul (horizontal_velocity_continuous b r i))]
  simp_rw [convection_series,velocity_series,horizontal_mean_bilinear]
  simp_rw [selected_product]
  simp [projectionProfile,projectionPolynomial,
    primarySine,primaryCosine,velocityC,velocityS,embed,
    FreeSurfaceSurfaceActiveMoments.velocityCos,FreeSurfaceSurfaceActiveMoments.velocitySin,
    Fin.sum_univ_succ,f,fp]
  ring

theorem projectionProfile_integral (a : Coeff) (i : Fin 6) :
    (∫ r in Icc (0:ℝ) 1,projectionProfile a r i)=projectedConvection a i := by
  unfold projectionProfile
  rw [polynomial_integral]
  fin_cases i <;> simp [projectionPolynomial,projectedConvection,Fin.sum_univ_succ] <;> ring

theorem physical_projected_convection (a b : Coeff) :
    slabIntegral (fun p => ∑ i,convection a p.1.1 p.1.2 p.2 i*velocity b p.1.1 p.1.2 p.2 i)=
      ∑ i,projectedConvection a i*b i := by
  rw [slabIntegral_fiber (fun p => ∑ i,convection a p.1.1 p.1.2 p.2 i*velocity b p.1.1 p.1.2 p.2 i)
    (continuous_finsetSum _ (fun i _ =>
      (FreeSurfaceSurfaceActiveMoments.convection_continuous a i).mul
        (FreeSurfaceSurfaceActiveMoments.velocity_continuous b i)))]
  simp_rw [projection_horizontal]
  rw [integral_finsetSum _ (by intro i _; unfold projectionProfile; exact
    (show Continuous _ by fun_prop).continuousOn.integrableOn_compact isCompact_Icc)]
  simp_rw [integral_mul_const,projectionProfile_integral]

def nonlinearWork (a b : Coeff) : ℝ := ∑ i,projectedConvection a i*b i
def fullRhs (a : Coeff) (z n : Height) (s : Shear) (i : Fin 6) : ℝ :=
  linearRhs a z n s i-projectedConvection a i
def fullRate (a : Coeff) (z n : Height) (s : Shear) : Coeff := massInverse (fullRhs a z n s)

theorem projected_full_equation (a b : Coeff) (z n : Height) (s : Shear) :
    mass (fullRate a z n s) b+stiffness a b+nonlinearWork a b+restoringWork z b=work n s b := by
  unfold fullRate nonlinearWork
  rw [←massApply_represents,massApply_inverse]
  unfold fullRhs linearRhs
  simp only [sub_mul,Finset.sum_sub_distrib]
  rw [loadApply_represents,stiffnessApply_represents,restoringApply_represents]
  ring

theorem from_rest_rates (n : Height) (s : Shear) : fullRate 0 0 n s=linearRate 0 0 n s := by
  unfold fullRate fullRhs linearRate
  congr 1
  funext i
  fin_cases i <;> simp [projectedConvection]

end
end Navier.Semantics.FreeSurfaceSurfaceActiveProjection
