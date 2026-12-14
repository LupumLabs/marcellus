import Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum

/-! The physical Cartesian product, with every pair wave and the raw mean.
Finite convolution coefficients define the representation; the representation
theorem is proved from actual velocity and gradient, not taken as a model. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveConvection
open FreeSurfaceSurfaceActiveAlgebra FreeSurfaceSurfaceActiveSpectrum
open FreeSurfacePoloidalTriadAlgebra (f fp fpp)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

def primarySeries (c s : Fin 3 → ℝ) (x y : ℝ) : ℝ :=
  ∑ p,(c p*Real.cos (primary p x y)+s p*Real.sin (primary p x y))
def cosineProduct (c s d t : Fin 3 → ℝ) (m : Fin 9) : ℝ :=
  ∑ pq : Fin 3×Fin 3,
    (c pq.1*d pq.2*cosineCosine pq.1 pq.2 m+s pq.1*t pq.2*sineSine pq.1 pq.2 m)
def sineProduct (c s d t : Fin 3 → ℝ) (m : Fin 9) : ℝ :=
  ∑ pq : Fin 3×Fin 3,
    (s pq.1*d pq.2*sineCosine pq.1 pq.2 m+c pq.1*t pq.2*sineCosine pq.2 pq.1 m)
def meanProduct (c s d t : Fin 3 → ℝ) : ℝ :=
  ∑ pq : Fin 3×Fin 3,(c pq.1*d pq.2+s pq.1*t pq.2)*productMean pq.1 pq.2

theorem pair_product (c s d t : ℝ) (p q : Fin 3) (x y : ℝ) :
    (c*Real.cos (primary p x y)+s*Real.sin (primary p x y))*
      (d*Real.cos (primary q x y)+t*Real.sin (primary q x y))=
    (c*d+s*t)*productMean p q+
      ∑ m,((c*d*cosineCosine p q m+s*t*sineSine p q m)*Real.cos (phase m x y)+
        (s*d*sineCosine p q m+c*t*sineCosine q p m)*Real.sin (phase m x y)) := by
  calc
    _ = c*d*(Real.cos (primary p x y)*Real.cos (primary q x y))+
        s*t*(Real.sin (primary p x y)*Real.sin (primary q x y))+
        s*d*(Real.sin (primary p x y)*Real.cos (primary q x y))+
        c*t*(Real.sin (primary q x y)*Real.cos (primary p x y)) := by ring
    _ = _ := by
      rw [cos_cos,sin_sin,sin_cos,sin_cos]
      simp only [Finset.mul_sum,Finset.sum_add_distrib,add_mul,mul_add]
      ring

theorem series_product (c s d t : Fin 3 → ℝ) (x y : ℝ) :
    primarySeries c s x y*primarySeries d t x y=meanProduct c s d t+
      ∑ m,(cosineProduct c s d t m*Real.cos (phase m x y)+
        sineProduct c s d t m*Real.sin (phase m x y)) := by
  have product : primarySeries c s x y*primarySeries d t x y=
      ∑ pq : Fin 3×Fin 3,
        (c pq.1*Real.cos (primary pq.1 x y)+s pq.1*Real.sin (primary pq.1 x y))*
        (d pq.2*Real.cos (primary pq.2 x y)+t pq.2*Real.sin (primary pq.2 x y)) := by
    simp only [primarySeries,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [product]
  simp_rw [pair_product]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  simp only [cosineProduct,sineProduct,add_mul,Finset.sum_add_distrib,Finset.sum_mul]

def embed (p : Fin 3) : Fin 7 := ⟨p.val,Nat.lt_trans p.isLt (by decide)⟩
def velocityC (a : Coeff) (r : ℝ) (i : Fin 3) (p : Fin 3) : ℝ :=
  FreeSurfaceSurfaceActiveMoments.velocityCos a r (embed p) i
def velocityS (a : Coeff) (r : ℝ) (i : Fin 3) (p : Fin 3) : ℝ :=
  FreeSurfaceSurfaceActiveMoments.velocitySin a r (embed p) i
def gradientC (a : Coeff) (r : ℝ) (i j : Fin 3) (p : Fin 3) : ℝ :=
  if j.val=2 then FreeSurfaceSurfaceActiveMoments.depthCos a r (embed p) i else
    (if j.val=0 then (FreeSurfacePoloidalTriadConvection.wave (embed p) 0:ℝ)
      else (FreeSurfacePoloidalTriadConvection.wave (embed p) 1:ℝ))*velocityS a r i p
def gradientS (a : Coeff) (r : ℝ) (i j : Fin 3) (p : Fin 3) : ℝ :=
  if j.val=2 then FreeSurfaceSurfaceActiveMoments.depthSin a r (embed p) i else
    -(if j.val=0 then (FreeSurfacePoloidalTriadConvection.wave (embed p) 0:ℝ)
      else (FreeSurfacePoloidalTriadConvection.wave (embed p) 1:ℝ))*velocityC a r i p

theorem velocity_primary (a : Coeff) (x y r : ℝ) (i : Fin 3) :
    velocity a x y r i=primarySeries (velocityC a r i) (velocityS a r i) x y := by
  rw [FreeSurfaceSurfaceActiveMoments.velocity_series]
  fin_cases i <;>
    simp [primarySeries,primary,velocityC,velocityS,embed,
    FreeSurfacePoloidalTriadMoments.series,FreeSurfaceSurfaceActiveMoments.velocityCos,
    FreeSurfaceSurfaceActiveMoments.velocitySin,FreeSurfacePoloidalTriadConvection.phase,
    FreeSurfacePoloidalTriadConvection.wave,Fin.sum_univ_succ]

theorem gradient_primary (a : Coeff) (x y r : ℝ) (i j : Fin 3) :
    velocityGradient a x y r i j=primarySeries (gradientC a r i j) (gradientS a r i j) x y := by
  rw [FreeSurfaceSurfaceActiveMoments.gradient_series]
  fin_cases i <;> fin_cases j <;>
    simp [primarySeries,primary,gradientC,gradientS,velocityC,velocityS,embed,
      FreeSurfacePoloidalTriadMoments.series,FreeSurfaceSurfaceActiveMoments.gradientCos,
      FreeSurfaceSurfaceActiveMoments.gradientSin,FreeSurfaceSurfaceActiveMoments.depthCos,
      FreeSurfaceSurfaceActiveMoments.depthSin,FreeSurfaceSurfaceActiveMoments.velocityCos,
      FreeSurfaceSurfaceActiveMoments.velocitySin,FreeSurfacePoloidalTriadConvection.phase,
      FreeSurfacePoloidalTriadConvection.wave,Fin.sum_univ_succ]

def cosine (a : Coeff) (r : ℝ) (m : Fin 9) (i : Fin 3) : ℝ :=
  ∑ j,cosineProduct (velocityC a r j) (velocityS a r j)
    (gradientC a r i j) (gradientS a r i j) m
def sine (a : Coeff) (r : ℝ) (m : Fin 9) (i : Fin 3) : ℝ :=
  ∑ j,sineProduct (velocityC a r j) (velocityS a r j)
    (gradientC a r i j) (gradientS a r i j) m
def mean (a : Coeff) (r : ℝ) (i : Fin 3) : ℝ :=
  ∑ j,meanProduct (velocityC a r j) (velocityS a r j)
    (gradientC a r i j) (gradientS a r i j)
def fullConvection (a : Coeff) (x y r : ℝ) (i : Fin 3) : ℝ :=
  mean a r i+∑ m,(cosine a r m i*Real.cos (phase m x y)+sine a r m i*Real.sin (phase m x y))

theorem full_convection_eq (a : Coeff) (x y r : ℝ) (i : Fin 3) :
    convection a x y r i=fullConvection a x y r i := by
  unfold convection fullConvection
  simp_rw [velocity_primary,gradient_primary,series_product]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  simp only [cosine,sine,Finset.sum_add_distrib,Finset.sum_mul]

def firstVertical (a : Coeff) (r : ℝ) : ℝ := a 4*r^2-a 3*f r
def firstVerticalDerivative (a : Coeff) (r : ℝ) : ℝ := 2*a 4*r-a 3*fp r
def secondVertical (a : Coeff) (r : ℝ) : ℝ := a 5*r^2
def secondVerticalDerivative (a : Coeff) (r : ℝ) : ℝ := 2*a 5*r
def meanPotential (a : Coeff) (r : ℝ) : ℝ :=
  (firstVertical a r^2+secondVertical a r^2-a 4^2-a 5^2)/2

theorem raw_mean (a : Coeff) (r : ℝ) (i : Fin 3) : mean a r i=
    (![0,0,firstVertical a r*firstVerticalDerivative a r+
      secondVertical a r*secondVerticalDerivative a r] : Vector) i := by
  fin_cases i <;>
    simp [mean,meanProduct,velocityC,velocityS,gradientC,gradientS,embed,productMean,
      FreeSurfaceSurfaceActiveMoments.velocityCos,FreeSurfaceSurfaceActiveMoments.velocitySin,
      FreeSurfaceSurfaceActiveMoments.depthCos,FreeSurfaceSurfaceActiveMoments.depthSin,
      FreeSurfacePoloidalTriadConvection.wave,Fintype.sum_prod_type,Fin.sum_univ_succ,
      firstVertical,firstVerticalDerivative,secondVertical,secondVerticalDerivative]
  all_goals ring

theorem meanPotential_top (a : Coeff) : meanPotential a 1=0 := by
  simp [meanPotential,firstVertical,secondVertical,f]

theorem meanPotential_derivative (a : Coeff) (r : ℝ) :
    HasDerivAt (meanPotential a) (mean a r 2) r := by
  have first : HasDerivAt (firstVertical a) (firstVerticalDerivative a r) r := by
    convert! (((hasDerivAt_id r).pow 2).const_mul (a 4)).sub
      ((FreeSurfacePoloidalTriadAlgebra.f_derivative r).const_mul (a 3)) using 1
    simp [firstVerticalDerivative]
    ring
  have second : HasDerivAt (secondVertical a) (secondVerticalDerivative a r) r := by
    convert! ((hasDerivAt_id r).pow 2).const_mul (a 5) using 1
    simp [secondVerticalDerivative]
    ring
  convert! ((((first.pow 2).add (second.pow 2)).sub_const (a 4^2)).sub_const (a 5^2)).div_const 2 using 1
  rw [raw_mean]
  change firstVertical a r*firstVerticalDerivative a r+
    secondVertical a r*secondVerticalDerivative a r=_
  ring

theorem cosine_horizontal (a : Coeff) (r : ℝ) (m : Fin 9) (i : Fin 2) :
    cosine a r m i.castSucc=0 := by
  fin_cases i <;>
    simp [cosine,cosineProduct,velocityC,velocityS,gradientC,gradientS,embed,
      FreeSurfaceSurfaceActiveMoments.velocityCos,FreeSurfaceSurfaceActiveMoments.velocitySin,
      FreeSurfaceSurfaceActiveMoments.depthCos,FreeSurfaceSurfaceActiveMoments.depthSin,
      FreeSurfacePoloidalTriadConvection.wave,Fintype.sum_prod_type,Fin.sum_univ_succ]

theorem sine_vertical (a : Coeff) (r : ℝ) (m : Fin 9) : sine a r m 2=0 := by
  simp [sine,sineProduct,velocityC,velocityS,gradientC,gradientS,embed,
    FreeSurfaceSurfaceActiveMoments.velocityCos,FreeSurfaceSurfaceActiveMoments.velocitySin,
    FreeSurfaceSurfaceActiveMoments.depthCos,FreeSurfaceSurfaceActiveMoments.depthSin,
    FreeSurfacePoloidalTriadConvection.wave,Fintype.sum_prod_type,Fin.sum_univ_succ,Matrix.cons_val_two]

theorem doubled_third_cosine_zero (a : Coeff) (r : ℝ) (i : Fin 3) : cosine a r 8 i=0 := by
  fin_cases i <;>
    norm_num [cosine,cosineProduct,cosineCosine,sineSine,plus,minus,velocityC,velocityS,
      gradientC,gradientS,embed,FreeSurfaceSurfaceActiveMoments.gradientCos,
      FreeSurfaceSurfaceActiveMoments.gradientSin,FreeSurfaceSurfaceActiveMoments.velocityCos,
      FreeSurfaceSurfaceActiveMoments.velocitySin,FreeSurfaceSurfaceActiveMoments.depthCos,
      FreeSurfaceSurfaceActiveMoments.depthSin,FreeSurfacePoloidalTriadConvection.wave,
      Fintype.sum_prod_type,Fin.sum_univ_succ,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]

theorem doubled_third_sine_zero (a : Coeff) (r : ℝ) (i : Fin 3) : sine a r 8 i=0 := by
  fin_cases i <;>
    norm_num [sine,sineProduct,sineCosine,plus,minus,minusSign,velocityC,velocityS,
      gradientC,gradientS,embed,FreeSurfaceSurfaceActiveMoments.gradientCos,
      FreeSurfaceSurfaceActiveMoments.gradientSin,FreeSurfaceSurfaceActiveMoments.velocityCos,
      FreeSurfaceSurfaceActiveMoments.velocitySin,FreeSurfaceSurfaceActiveMoments.depthCos,
      FreeSurfaceSurfaceActiveMoments.depthSin,FreeSurfacePoloidalTriadConvection.wave,
      Fintype.sum_prod_type,Fin.sum_univ_succ,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring

theorem doubled_second_sine (a : Coeff) (r : ℝ) (i : Fin 3) : sine a r 7 i=
    (![a 1*a 5*r^2,a 5^2*r^2/2,0] : Vector) i := by
  fin_cases i <;>
    norm_num [sine,sineProduct,sineCosine,plus,minus,minusSign,velocityC,velocityS,
      gradientC,gradientS,embed,FreeSurfaceSurfaceActiveMoments.gradientCos,
      FreeSurfaceSurfaceActiveMoments.gradientSin,FreeSurfaceSurfaceActiveMoments.velocityCos,
      FreeSurfaceSurfaceActiveMoments.velocitySin,FreeSurfaceSurfaceActiveMoments.depthCos,
      FreeSurfaceSurfaceActiveMoments.depthSin,FreeSurfacePoloidalTriadConvection.wave,
      Fintype.sum_prod_type,Fin.sum_univ_succ,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring

def closedConvection (a : Coeff) (x y r : ℝ) (i : Fin 3) : ℝ :=
  mean a r i+∑ m : Fin 8,(cosine a r m.castSucc i*Real.cos (phase m.castSucc x y)+
    sine a r m.castSucc i*Real.sin (phase m.castSucc x y))

theorem eight_wave_convection_eq (a : Coeff) (x y r : ℝ) (i : Fin 3) :
    convection a x y r i=closedConvection a x y r i := by
  rw [full_convection_eq]
  unfold fullConvection closedConvection
  rw [Fin.sum_univ_castSucc]
  simp only [show (Fin.last 8:Fin 9)=8 from rfl,doubled_third_cosine_zero,
    doubled_third_sine_zero,zero_mul,add_zero]

end
end Navier.Semantics.FreeSurfaceSurfaceActiveConvection
