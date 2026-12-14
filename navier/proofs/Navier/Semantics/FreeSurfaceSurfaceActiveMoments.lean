import Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra
import Navier.Semantics.FreeSurfacePoloidalTriadMoments

/-! Physical full velocity Gram and strain matrices. The inherited seven-mode
orthogonality is used only for the three primary velocity waves, not convection. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveMoments
open Set MeasureTheory FreeSurfaceSurfaceActiveAlgebra FreeSurfaceTriadGreen
open FreeSurfacePoloidalTriadAlgebra (f fp fpp)
open FreeSurfacePoloidalTriadConvection (wave phase)
open FreeSurfacePoloidalTriadMoments (series horizontal_bilinear horizontal_sum polynomial_integral)
open FreeSurfaceTriadMoments (slabIntegral_fiber)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

def velocitySin (a : Coeff) (r : ℝ) (m : Fin 7) : Vector :=
  ![![a 3*fp r-2*a 4*r,a 0*r,0],![-2*a 1*r,-a 5*r,0],![-2*a 2*r,a 2*r,0],
    ![0,0,0],![0,0,0],![0,0,0],![0,0,0]] m
def velocityCos (a : Coeff) (r : ℝ) (m : Fin 7) : Vector :=
  ![![0,0,-a 3*f r+a 4*r^2],![0,0,a 5*r^2],![0,0,0],
    ![0,0,0],![0,0,0],![0,0,0],![0,0,0]] m
def depthSin (a : Coeff) (r : ℝ) (m : Fin 7) : Vector :=
  ![![a 3*fpp r-2*a 4,a 0,0],![-2*a 1,-a 5,0],![-2*a 2,a 2,0],
    ![0,0,0],![0,0,0],![0,0,0],![0,0,0]] m
def depthCos (a : Coeff) (r : ℝ) (m : Fin 7) : Vector :=
  ![![0,0,-a 3*fp r+2*a 4*r],![0,0,2*a 5*r],![0,0,0],
    ![0,0,0],![0,0,0],![0,0,0],![0,0,0]] m
def gradientSin (a : Coeff) (r : ℝ) (i j : Fin 3) (m : Fin 7) : ℝ :=
  if j=2 then depthSin a r m i else
    -(if j=0 then (wave m 0:ℝ) else (wave m 1:ℝ))*velocityCos a r m i
def gradientCos (a : Coeff) (r : ℝ) (i j : Fin 3) (m : Fin 7) : ℝ :=
  if j=2 then depthCos a r m i else
    (if j=0 then (wave m 0:ℝ) else (wave m 1:ℝ))*velocitySin a r m i
def strainSin (a : Coeff) (r : ℝ) (i j : Fin 3) (m : Fin 7) : ℝ :=
  (gradientSin a r i j m+gradientSin a r j i m)/2
def strainCos (a : Coeff) (r : ℝ) (i j : Fin 3) (m : Fin 7) : ℝ :=
  (gradientCos a r i j m+gradientCos a r j i m)/2

theorem velocity_series (a : Coeff) (x y r : ℝ) (i : Fin 3) :
    velocity a x y r i=series (fun m => velocityCos a r m i) (fun m => velocitySin a r m i) (x,y) := by
  fin_cases i <;>
    simp [velocity,FreeSurfaceSurfaceActiveAlgebra.interior,first,second,series,velocitySin,velocityCos,wave,phase,
      FreeSurfacePoloidalTriadAlgebra.velocity,FreeSurfacePoloidalTriadAlgebra.base,
      FreeSurfacePoloidalTriadAlgebra.poloidal,
      FreeSurfaceTriadAlgebra.velocity,FreeSurfaceTriadAlgebra.amplitude,
      FreeSurfaceTriadAlgebra.wave,FreeSurfaceTriadAlgebra.phase,Fin.sum_univ_succ] <;> ring

theorem gradient_series (a : Coeff) (x y r : ℝ) (i j : Fin 3) :
    velocityGradient a x y r i j=series (gradientCos a r i j) (gradientSin a r i j) (x,y) := by
  fin_cases i <;> fin_cases j <;>
    simp [velocityGradient,FreeSurfaceSurfaceActiveAlgebra.interior,firstGradient,secondGradient,series,velocitySin,velocityCos,depthSin,depthCos,
      gradientCos,gradientSin,wave,phase,
      FreeSurfacePoloidalTriadAlgebra.velocityGradient,FreeSurfacePoloidalTriadAlgebra.base,
      FreeSurfacePoloidalTriadAlgebra.poloidalGradient,
      FreeSurfaceTriadAlgebra.velocityGradient,FreeSurfaceTriadAlgebra.horizontalWave,
      FreeSurfaceTriadAlgebra.amplitude,FreeSurfaceTriadAlgebra.wave,FreeSurfaceTriadAlgebra.phase,
      Fin.sum_univ_succ] <;> ring

theorem strain_series (a : Coeff) (x y r : ℝ) (i j : Fin 3) :
    strain a x y r i j=series (strainCos a r i j) (strainSin a r i j) (x,y) := by
  rw [FreeSurfaceSurfaceActiveAlgebra.strain,gradient_series,gradient_series]
  simp only [series,strainCos,strainSin,Fin.sum_univ_succ]
  ring

@[fun_prop] theorem velocity_continuous (a : Coeff) (i : Fin 3) :
    Continuous (fun p : Point => velocity a p.1.1 p.1.2 p.2 i) := by
  have first_cont : Continuous (fun p : Point => first p.1.1 p.1.2 p.2 i) := by
    fin_cases i <;> unfold first <;> fun_prop
  have second_cont : Continuous (fun p : Point => second p.1.1 p.1.2 p.2 i) := by
    fin_cases i <;> unfold second <;> fun_prop
  exact ((FreeSurfacePoloidalTriadMoments.velocity_continuous (interior a) i).add
    (first_cont.const_mul (a 4))).add (second_cont.const_mul (a 5))

@[fun_prop] theorem gradient_continuous (a : Coeff) (i j : Fin 3) :
    Continuous (fun p : Point => velocityGradient a p.1.1 p.1.2 p.2 i j) := by
  have first_cont : Continuous (fun p : Point => firstGradient p.1.1 p.1.2 p.2 i j) := by
    fin_cases i <;> fin_cases j <;> unfold firstGradient <;> fun_prop
  have second_cont : Continuous (fun p : Point => secondGradient p.1.1 p.1.2 p.2 i j) := by
    fin_cases i <;> fin_cases j <;> unfold secondGradient <;> fun_prop
  exact ((FreeSurfacePoloidalTriadMoments.gradient_continuous (interior a) i j).add
    (first_cont.const_mul (a 4))).add (second_cont.const_mul (a 5))

@[fun_prop] theorem strain_continuous (a : Coeff) (i j : Fin 3) :
    Continuous (fun p : Point => strain a p.1.1 p.1.2 p.2 i j) :=
  ((gradient_continuous a i j).add (gradient_continuous a j i)).div_const 2

@[fun_prop] theorem convection_continuous (a : Coeff) (i : Fin 3) :
    Continuous (fun p : Point => convection a p.1.1 p.1.2 p.2 i) := by
  unfold convection
  exact continuous_finsetSum _ (fun j _ => (velocity_continuous a j).mul (gradient_continuous a i j))

@[fun_prop] theorem horizontal_strain_continuous (a : Coeff) (r : ℝ) (i j : Fin 3) :
    Continuous (fun p : ℝ×ℝ => strain a p.1 p.2 r i j) := by
  simp_rw [strain_series]
  unfold series phase
  fun_prop

def cross (a b : Coeff) : ℝ := a 3*b 4+a 4*b 3
def massPolynomial (a b : Coeff) : Fin 7 → ℝ :=
  ![0,0,a 0*b 0/2+2*a 1*b 1+5*a 2*b 2/2+2*a 3*b 3-2*cross a b+2*a 4*b 4+a 5*b 5/2,
    -6*a 3*b 3+3*cross a b,
    5*a 3*b 3-cross a b/2+a 4*b 4/2+a 5*b 5/2,
    -a 3*b 3+cross a b/2,a 3*b 3/2]
def stiffnessPolynomial (a b : Coeff) : Fin 7 → ℝ :=
  ![a 0*b 0/2+2*a 1*b 1+5*a 2*b 2/2+2*a 3*b 3-2*cross a b+2*a 4*b 4+a 5*b 5/2,
    -12*a 3*b 3+6*cross a b,
    a 0*b 0/2+8*a 1*b 1+25*a 2*b 2/2+28*a 3*b 3-10*cross a b+10*a 4*b 4+10*a 5*b 5,
    -32*a 3*b 3+16*cross a b,
    49*a 3*b 3/2-cross a b/2+a 4*b 4/2+2*a 5*b 5,
    -a 3*b 3+cross a b/2,a 3*b 3/2]

def mass (a b : Coeff) : ℝ :=
  a 0*b 0/6+2*a 1*b 1/3+5*a 2*b 2/6+a 3*b 3/14+
    cross a b/15+23*a 4*b 4/30+4*a 5*b 5/15
def stiffness (a b : Coeff) : ℝ :=
  2*a 0*b 0/3+14*a 1*b 1/3+20*a 2*b 2/3+449*a 3*b 3/210+
    33*cross a b/20+163*a 4*b 4/30+127*a 5*b 5/30

theorem mass_horizontal (a b : Coeff) (r : ℝ) :
    horizontalIntegral (fun p => ∑ i,velocity a p.1 p.2 r i*velocity b p.1 p.2 r i)=
      ∑ d,massPolynomial a b d*r^d.val := by
  rw [horizontal_sum (fun i p => velocity a p.1 p.2 r i*velocity b p.1 p.2 r i)
    (fun i => ((velocity_continuous a i).comp (continuous_id.prodMk continuous_const)).mul
      ((velocity_continuous b i).comp (continuous_id.prodMk continuous_const)))]
  simp_rw [velocity_series,horizontal_bilinear]
  simp [velocitySin,velocityCos,massPolynomial,cross,Fin.sum_univ_succ,f,fp]
  ring

theorem stiffness_horizontal (a b : Coeff) (r : ℝ) :
    2*horizontalIntegral (fun p => ∑ i,∑ j,strain a p.1 p.2 r i j*strain b p.1 p.2 r i j)=
      ∑ d,stiffnessPolynomial a b d*r^d.val := by
  have rowContinuous (i : Fin 3) : Continuous
      (fun p : ℝ×ℝ => ∑ j,strain a p.1 p.2 r i j*strain b p.1 p.2 r i j) := by
    apply continuous_finsetSum
    intro j _
    exact (horizontal_strain_continuous a r i j).mul (horizontal_strain_continuous b r i j)
  rw [horizontal_sum (fun i p => ∑ j,strain a p.1 p.2 r i j*strain b p.1 p.2 r i j) rowContinuous]
  have row (i : Fin 3) : horizontalIntegral
      (fun p => ∑ j,strain a p.1 p.2 r i j*strain b p.1 p.2 r i j)=
        ∑ j,horizontalIntegral (fun p => strain a p.1 p.2 r i j*strain b p.1 p.2 r i j) :=
    horizontal_sum (fun j p => strain a p.1 p.2 r i j*strain b p.1 p.2 r i j)
      (fun j => (horizontal_strain_continuous a r i j).mul (horizontal_strain_continuous b r i j))
  simp_rw [row,strain_series,horizontal_bilinear]
  simp [strainSin,strainCos,gradientSin,gradientCos,velocitySin,velocityCos,depthSin,depthCos,
    wave,stiffnessPolynomial,cross,Fin.sum_univ_succ,f,fp,fpp]
  ring

theorem mass_integral (a b : Coeff) :
    (∫ r in Icc (0:ℝ) 1,∑ d,massPolynomial a b d*r^d.val)=mass a b := by
  rw [polynomial_integral]
  simp [massPolynomial,mass,cross,Fin.sum_univ_succ]
  ring

theorem stiffness_integral (a b : Coeff) :
    (∫ r in Icc (0:ℝ) 1,∑ d,stiffnessPolynomial a b d*r^d.val)=stiffness a b := by
  rw [polynomial_integral]
  simp [stiffnessPolynomial,stiffness,cross,Fin.sum_univ_succ]
  ring

theorem physical_mass (a b : Coeff) :
    slabIntegral (fun p => ∑ i,velocity a p.1.1 p.1.2 p.2 i*velocity b p.1.1 p.1.2 p.2 i)=mass a b := by
  rw [slabIntegral_fiber (fun p => ∑ i,velocity a p.1.1 p.1.2 p.2 i*velocity b p.1.1 p.1.2 p.2 i)
    (continuous_finsetSum _ (fun i _ => (velocity_continuous a i).mul (velocity_continuous b i)))]
  simp_rw [mass_horizontal]
  exact mass_integral a b

theorem physical_stiffness (a b : Coeff) :
    2*slabIntegral (fun p => ∑ i,∑ j,strain a p.1.1 p.1.2 p.2 i j*strain b p.1.1 p.1.2 p.2 i j)=stiffness a b := by
  rw [slabIntegral_fiber (fun p => ∑ i,∑ j,strain a p.1.1 p.1.2 p.2 i j*strain b p.1.1 p.1.2 p.2 i j)
    (continuous_finsetSum _ (fun i _ => continuous_finsetSum _
      (fun j _ => (strain_continuous a i j).mul (strain_continuous b i j)))),←integral_const_mul]
  simp_rw [stiffness_horizontal]
  exact stiffness_integral a b

theorem mass_completion (a : Coeff) : mass a a=
    a 0^2/6+2*a 1^2/3+5*a 2^2/6+(a 3+a 4)^2/15+a 3^2/210+
      7*a 4^2/10+4*a 5^2/15 := by unfold mass cross; ring

theorem mass_coercive (a : Coeff) : (∑ i,a i^2)/210≤mass a a := by
  rw [mass_completion]
  simp [Fin.sum_univ_succ]
  nlinarith [sq_nonneg (a 0),sq_nonneg (a 1),sq_nonneg (a 2),
    sq_nonneg (a 3),sq_nonneg (a 4),sq_nonneg (a 5),sq_nonneg (a 3+a 4)]

theorem stiffness_completion (a : Coeff) : stiffness a a=
    2*a 0^2/3+14*a 1^2/3+20*a 2^2/3+33*(a 3+a 4)^2/20+
      41*a 3^2/84+227*a 4^2/60+127*a 5^2/30 := by unfold stiffness cross; ring

theorem stiffness_coercive (a : Coeff) : (∑ i,a i^2)/4≤stiffness a a := by
  rw [stiffness_completion]
  simp [Fin.sum_univ_succ]
  nlinarith [sq_nonneg (a 0),sq_nonneg (a 1),sq_nonneg (a 2),
    sq_nonneg (a 3),sq_nonneg (a 4),sq_nonneg (a 5),sq_nonneg (a 3+a 4)]

def massApply (a : Coeff) (i : Fin 6) : ℝ :=
  if i=0 then a 0/6 else if i=1 then 2*a 1/3 else if i=2 then 5*a 2/6 else
    if i=3 then a 3/14+a 4/15 else if i=4 then a 3/15+23*a 4/30 else 4*a 5/15
def massInverse (q : Coeff) (i : Fin 6) : ℝ :=
  if i=0 then 6*q 0 else if i=1 then 3*q 1/2 else if i=2 then 6*q 2/5 else
    if i=3 then (4830*q 3-420*q 4)/317 else if i=4 then (450*q 4-420*q 3)/317 else 15*q 5/4

theorem massApply_represents (a b : Coeff) : (∑ i,massApply a i*b i)=mass a b := by
  simp [massApply,mass,cross,Fin.sum_univ_succ]
  ring

theorem massApply_inverse (q : Coeff) : massApply (massInverse q)=q := by
  funext i
  fin_cases i <;> norm_num [massApply,massInverse,Fin.ext_iff] <;> ring
  all_goals congr 1

theorem massInverse_apply (a : Coeff) : massInverse (massApply a)=a := by
  funext i
  fin_cases i <;> norm_num [massApply,massInverse,Fin.ext_iff] <;> ring
  all_goals congr 1

theorem massApply_injective : Function.Injective massApply := by
  intro a b same
  have mapped := congrArg massInverse same
  simpa only [massInverse_apply] using mapped

end
end Navier.Semantics.FreeSurfaceSurfaceActiveMoments
