import Navier.Semantics.FreeSurfaceSurfaceActiveCoefficients
import Navier.Semantics.FreeSurfaceSurfaceActiveWeak
import Navier.Semantics.FreeSurfacePoloidalTriadStress

/-! Exact depth coefficients of every retained acceleration harmonic. The
finite profiles are checked against the actual Cartesian convolution. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveProfiles
open FreeSurfaceSurfaceActiveAlgebra FreeSurfaceSurfaceActiveSpectrum
open FreeSurfaceSurfaceActiveConvection FreeSurfaceSurfaceActiveCoefficients
open FreeSurfaceSurfaceActiveWeak
open FreeSurfacePoloidalTriadAlgebra (f fp fpp)
open FreeSurfacePoloidalTriadStress (Profile evaluate primitive doublePrimitive)
open FreeSurfaceTriadGreen (Point)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

def tailSine (a : Coeff) (r : ℝ) (m : Fin 5) : Vector :=
  if m.val=0 then
    ![(-a 4*a 5+a 3*a 5-a 1*a 4+a 1*a 3-2*a 0*a 1)*r^2+
        (-3*a 3*a 5-2*a 1*a 3)*r^3,
      (a 4*a 5/2-a 3*a 5/2-a 0*a 5/2+a 0*a 1)*r^2+a 3*a 5*r^3/2,0] else
  if m.val=1 then
    ![(3*a 2*a 4-3*a 2*a 3-2*a 0*a 2)*r^2+5*a 2*a 3*r^3,
      (-a 2*a 4/2+a 2*a 3/2)*r^2-a 2*a 3*r^3,0] else
  if m.val=2 then ![a 2*a 5*r^2,(-3*a 2*a 5/2-a 1*a 2)*r^2,0] else
  if m.val=3 then
    ![(a 4^2-2*a 3*a 4+a 3^2)*r^2+(2*a 3*a 4-2*a 3^2)*r^3+3*a 3^2*r^4/2,
      (-a 0*a 4/2+a 0*a 3/2)*r^2-a 0*a 3*r^3,0] else
    ![a 1*a 5*r^2,a 5^2*r^2/2,0]

theorem sine_tail (a : Coeff) (r : ℝ) (m : Fin 5) (i : Fin 3) :
    sine a r ⟨m.val+3,by omega⟩ i=tailSine a r m i := by
  fin_cases m <;> fin_cases i <;>
    norm_num [tailSine,sine,sineProduct,sineCosine,plus,minus,minusSign,
      velocityC,velocityS,gradientC,gradientS,embed,
      FreeSurfaceSurfaceActiveMoments.velocityCos,FreeSurfaceSurfaceActiveMoments.velocitySin,
      FreeSurfaceSurfaceActiveMoments.depthCos,FreeSurfaceSurfaceActiveMoments.depthSin,
      FreeSurfacePoloidalTriadConvection.wave,Fintype.sum_prod_type,Fin.sum_univ_succ,f,fp,fpp] <;> ring

def tailCosine (a : Coeff) (r : ℝ) (m : Fin 5) : ℝ :=
  if m.val=0 then
    (2*a 4*a 5-2*a 3*a 5+a 1*a 4-a 1*a 3-a 0*a 5)*r^3+
      (5*a 3*a 5/2+a 1*a 3)*r^4 else
  if m.val=1 then (-a 2*a 4+a 2*a 3)*r^3-a 2*a 3*r^4 else
  if m.val=2 then a 2*a 5*r^3 else 0

theorem cosine_tail_vertical (a : Coeff) (r : ℝ) (m : Fin 5) :
    cosine a r ⟨m.val+3,by omega⟩ 2=tailCosine a r m := by
  fin_cases m <;>
    norm_num [tailCosine,cosine,cosineProduct,cosineCosine,sineSine,plus,minus,
      velocityC,velocityS,gradientC,gradientS,embed,
      FreeSurfaceSurfaceActiveMoments.velocityCos,FreeSurfaceSurfaceActiveMoments.velocitySin,
      FreeSurfaceSurfaceActiveMoments.depthCos,FreeSurfaceSurfaceActiveMoments.depthSin,
      FreeSurfacePoloidalTriadConvection.wave,Fintype.sum_prod_type,Fin.sum_univ_succ,f,fp,fpp,
      Matrix.cons_val_two] <;> ring

def nonlinearSine (a : Coeff) (r : ℝ) (m : Fin 8) : Vector :=
  match m.val with
  | 0 => primarySine a r 0
  | 1 => primarySine a r 1
  | 2 => primarySine a r 2
  | 3 => tailSine a r 0
  | 4 => tailSine a r 1
  | 5 => tailSine a r 2
  | 6 => tailSine a r 3
  | _ => tailSine a r 4
def nonlinearCosine (a : Coeff) (r : ℝ) (m : Fin 8) : ℝ :=
  match m.val with
  | 0 => primaryCosine a r 0
  | 1 => primaryCosine a r 1
  | 2 => primaryCosine a r 2
  | 3 => tailCosine a r 0
  | 4 => tailCosine a r 1
  | 5 => tailCosine a r 2
  | 6 => tailCosine a r 3
  | _ => tailCosine a r 4

theorem sine_closed (a : Coeff) (r : ℝ) (m : Fin 8) (i : Fin 3) :
    sine a r m.castSucc i=nonlinearSine a r m i := by
  fin_cases m
  · exact sine_primary a r 0 i
  · exact sine_primary a r 1 i
  · exact sine_primary a r 2 i
  · exact sine_tail a r 0 i
  · exact sine_tail a r 1 i
  · exact sine_tail a r 2 i
  · exact sine_tail a r 3 i
  · exact sine_tail a r 4 i
theorem cosine_closed_vertical (a : Coeff) (r : ℝ) (m : Fin 8) :
    cosine a r m.castSucc 2=nonlinearCosine a r m := by
  fin_cases m
  · exact cosine_primary_vertical a r 0
  · exact cosine_primary_vertical a r 1
  · exact cosine_primary_vertical a r 2
  · exact cosine_tail_vertical a r 0
  · exact cosine_tail_vertical a r 1
  · exact cosine_tail_vertical a r 2
  · exact cosine_tail_vertical a r 3
  · exact cosine_tail_vertical a r 4

def velocitySine (b : Coeff) (r : ℝ) (m : Fin 8) : Vector :=
  if m.val=0 then ![b 3*fp r-2*b 4*r,b 0*r,0] else
  if m.val=1 then ![-2*b 1*r,-b 5*r,0] else
  if m.val=2 then ![-2*b 2*r,b 2*r,0] else 0
def velocityCosine (b : Coeff) (r : ℝ) (m : Fin 8) : ℝ :=
  if m.val=0 then -b 3*f r+b 4*r^2 else if m.val=1 then b 5*r^2 else 0

theorem velocity_synthesis (b : Coeff) (p : Point) (i : Fin 3) :
    velocity b p.1.1 p.1.2 p.2 i=
      ∑ m : Fin 8,((if i.val=2 then velocityCosine b p.2 m else 0)*
        Real.cos (phase m.castSucc p.1.1 p.1.2)+
          velocitySine b p.2 m i*Real.sin (phase m.castSucc p.1.1 p.1.2)) := by
  rw [velocity_primary]
  fin_cases i <;>
    simp [primarySeries,velocityC,velocityS,embed,
      FreeSurfaceSurfaceActiveMoments.velocityCos,FreeSurfaceSurfaceActiveMoments.velocitySin,
      velocitySine,velocityCosine,phase,wave,primary,Fin.sum_univ_succ,f,fp]

def horizontalCoefficients (a b : Coeff) (m : Fin 8) (i : Fin 3) : Profile :=
  if i.val=2 then 0 else
  if m.val=0 then
    if i.val=0 then ![0,2*b 3-2*b 4,-3*b 3-3*a 2*a 5-4*a 1*a 2,0,0]
    else ![0,b 0,a 2*a 5/2+a 1*a 2,0,0] else
  if m.val=1 then
    if i.val=0 then ![0,-2*b 1,-a 2*a 4+a 2*a 3+2*a 0*a 2,-a 2*a 3,0]
    else ![0,-b 5,3*a 2*a 4/2-3*a 2*a 3/2-2*a 0*a 2,2*a 2*a 3,0] else
  if m.val=2 then
    if i.val=0 then ![0,-2*b 2,-a 4*a 5+a 3*a 5+a 1*a 4-a 1*a 3-2*a 0*a 1,
      -3*a 3*a 5+2*a 1*a 3,0]
    else ![0,b 2,-a 4*a 5/2+a 3*a 5/2-a 0*a 5/2-a 0*a 1,-a 3*a 5/2,0] else
  if m.val=3 then
    if i.val=0 then ![0,0,-a 4*a 5+a 3*a 5-a 1*a 4+a 1*a 3-2*a 0*a 1,
      -3*a 3*a 5-2*a 1*a 3,0]
    else ![0,0,a 4*a 5/2-a 3*a 5/2-a 0*a 5/2+a 0*a 1,a 3*a 5/2,0] else
  if m.val=4 then
    if i.val=0 then ![0,0,3*a 2*a 4-3*a 2*a 3-2*a 0*a 2,5*a 2*a 3,0]
    else ![0,0,-a 2*a 4/2+a 2*a 3/2,-a 2*a 3,0] else
  if m.val=5 then
    if i.val=0 then ![0,0,a 2*a 5,0,0] else ![0,0,-3*a 2*a 5/2-a 1*a 2,0,0] else
  if m.val=6 then
    if i.val=0 then ![0,0,a 4^2-2*a 3*a 4+a 3^2,2*a 3*a 4-2*a 3^2,3*a 3^2/2]
    else ![0,0,-a 0*a 4/2+a 0*a 3/2,-a 0*a 3,0] else
    if i.val=0 then ![0,0,a 1*a 5,0,0] else ![0,0,a 5^2/2,0,0]

def verticalCoefficients (a b : Coeff) (m : Fin 8) : Profile :=
  if m.val=0 then ![0,0,-b 3+b 4,b 3-a 2*a 5,0] else
  if m.val=1 then ![0,0,b 5,a 2*a 4-a 2*a 3,a 2*a 3] else
  if m.val=2 then ![0,0,0,2*a 4*a 5-2*a 3*a 5-a 1*a 4+a 1*a 3+a 0*a 5,
    5*a 3*a 5/2-a 1*a 3] else
  if m.val=3 then ![0,0,0,2*a 4*a 5-2*a 3*a 5+a 1*a 4-a 1*a 3-a 0*a 5,
    5*a 3*a 5/2+a 1*a 3] else
  if m.val=4 then ![0,0,0,-a 2*a 4+a 2*a 3,-a 2*a 3] else
  if m.val=5 then ![0,0,0,a 2*a 5,0] else 0

@[simp] theorem horizontalCoefficients_vertical_zero (a b : Coeff) (m : Fin 8) :
    horizontalCoefficients a b m 2=0 := rfl

theorem horizontal_evaluation (a b : Coeff) (m : Fin 8) (i : Fin 3) (r : ℝ) :
    evaluate (horizontalCoefficients a b m i) r=
      velocitySine b r m i+sine a r m.castSucc i := by
  rw [sine_closed]
  fin_cases m <;> fin_cases i <;>
    simp [horizontalCoefficients,velocitySine,evaluate,Fin.sum_univ_succ,
      nonlinearSine,primarySine,tailSine,fp] <;> ring

theorem vertical_evaluation (a b : Coeff) (m : Fin 8) (r : ℝ) :
    evaluate (verticalCoefficients a b m) r=
      velocityCosine b r m+cosine a r m.castSucc 2 := by
  rw [cosine_closed_vertical]
  fin_cases m <;>
    simp [verticalCoefficients,velocityCosine,evaluate,Fin.sum_univ_succ,
      nonlinearCosine,primaryCosine,tailCosine,f] <;> ring

theorem acceleration_synthesis (a b : Coeff) (p : Point) (i : Fin 3) :
    acceleration a b p i=mean a p.2 i+
      ∑ m : Fin 8,((if i.val=2 then evaluate (verticalCoefficients a b m) p.2 else 0)*
        Real.cos (phase m.castSucc p.1.1 p.1.2)+
          evaluate (horizontalCoefficients a b m i) p.2*Real.sin (phase m.castSucc p.1.1 p.1.2)) := by
  have vertical (m : Fin 8) : (if i.val=2 then evaluate (verticalCoefficients a b m) p.2 else 0)=
      (if i.val=2 then velocityCosine b p.2 m else 0)+cosine a p.2 m.castSucc i := by
    fin_cases i
    · change 0=0+cosine a p.2 m.castSucc 0
      have h := cosine_horizontal a p.2 m.castSucc 0
      change cosine a p.2 m.castSucc 0=0 at h
      rw [zero_add,h]
    · change 0=0+cosine a p.2 m.castSucc 1
      have h := cosine_horizontal a p.2 m.castSucc 1
      change cosine a p.2 m.castSucc 1=0 at h
      rw [zero_add,h]
    · exact vertical_evaluation a b m p.2
  unfold acceleration
  rw [velocity_synthesis,eight_wave_convection_eq]
  unfold closedConvection
  simp_rw [horizontal_evaluation,vertical]
  simp only [add_mul,Finset.sum_add_distrib]
  ring

end
end Navier.Semantics.FreeSurfaceSurfaceActiveProfiles
