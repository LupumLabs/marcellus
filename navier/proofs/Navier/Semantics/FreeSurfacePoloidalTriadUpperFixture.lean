import Navier.Semantics.FreeSurfacePoloidalTriadUpper

/-! Physical tensor norm and exact nontrivial affine-history fixture.
Mean weight one and nonzero-wave weight one half precede the additional
one-half work normalization. Every ordered tensor entry is retained. -/
namespace Navier.Semantics.FreeSurfacePoloidalTriadUpperFixture
open Set MeasureTheory FreeSurfacePoloidalTriadAlgebra FreeSurfacePoloidalTriadConvection
open FreeSurfacePoloidalTriadMoments FreeSurfacePoloidalTriadWeak FreeSurfacePoloidalTriadStress
open FreeSurfacePoloidalTriadUpper FreeSurfacePoloidalTriadDiscriminator
open FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure
open FreeSurfaceTriadMoments (slabIntegral_fiber)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

def jf (r : ℝ) : ℝ := 1/12-r^3/3+r^4/4
def h (r : ℝ) : ℝ := 2/15-r^3/3+r^4/2-3*r^5/10
def g (r : ℝ) : ℝ := 1/5-4*r/15+r^4/6-r^5/5+r^6/10
def q (r : ℝ) : ℝ := fpp r+f r

def pureMean (d r : ℝ) (i j : Fin 3) : ℝ := if i=2 ∧ j=2 then -d^2*f r^2/2 else 0
def pureCos (d e r : ℝ) (i j : Fin 3) (m : Fin 7) : ℝ :=
  if m=0 then
    if i=0 ∧ j=0 then 2*d*fp r else if i=2 ∧ j=2 then -2*d*fp r-2*e*jf r else 0
  else if m=6 ∧ i=2 ∧ j=2 then d^2*g r else 0
def pureSin (d e r : ℝ) (i j : Fin 3) (m : Fin 7) : ℝ :=
  if (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) then
    if m=0 then d*q r-e*f r else if m=6 then d^2*h r else 0
  else 0

theorem pure_horizontalCoefficients (d e : ℝ) (m : Fin 7) (i : Fin 3) :
    horizontalCoefficients (FreeSurfacePoloidalTriadDiscriminator.pure d) (FreeSurfacePoloidalTriadDiscriminator.pure e) m i=
      if m=0 ∧ i=0 then ![0,2*e,-3*e,0,0]
      else if m=6 ∧ i=0 then ![0,0,d^2,-2*d^2,3*d^2/2] else 0 := by
  fin_cases m <;> fin_cases i <;> simp [horizontalCoefficients,FreeSurfacePoloidalTriadDiscriminator.pure]

theorem pure_verticalCoefficients (d e : ℝ) (m : Fin 7) :
    verticalCoefficients (FreeSurfacePoloidalTriadDiscriminator.pure d) (FreeSurfacePoloidalTriadDiscriminator.pure e) m=if m=0 then ![0,0,-e,e,0] else 0 := by
  fin_cases m <;> simp [verticalCoefficients,FreeSurfacePoloidalTriadDiscriminator.pure]

theorem pure_horizontal_primitive (d e r : ℝ) (m : Fin 7) (i : Fin 3) :
    primitive (horizontalCoefficients (FreeSurfacePoloidalTriadDiscriminator.pure d) (FreeSurfacePoloidalTriadDiscriminator.pure e) m i) r=
      if m=0 ∧ i=0 then -e*f r else if m=6 ∧ i=0 then d^2*h r else 0 := by
  rw [pure_horizontalCoefficients]
  split_ifs <;> simp [primitive,first,f,h,Fin.sum_univ_succ]
  all_goals ring

theorem pure_horizontal_doublePrimitive (d e r : ℝ) (m : Fin 7) (i : Fin 3) :
    doublePrimitive (horizontalCoefficients (FreeSurfacePoloidalTriadDiscriminator.pure d) (FreeSurfacePoloidalTriadDiscriminator.pure e) m i) r=
      if m=0 ∧ i=0 then -e*jf r else if m=6 ∧ i=0 then d^2*g r/2 else 0 := by
  rw [pure_horizontalCoefficients]
  split_ifs <;> simp [doublePrimitive,second,jf,g,Fin.sum_univ_succ]
  all_goals ring

theorem pure_vertical_primitive (d e r : ℝ) (m : Fin 7) :
    primitive (verticalCoefficients (FreeSurfacePoloidalTriadDiscriminator.pure d) (FreeSurfacePoloidalTriadDiscriminator.pure e) m) r=if m=0 then -e*jf r else 0 := by
  rw [pure_verticalCoefficients]
  split_ifs <;> simp [primitive,first,jf,Fin.sum_univ_succ]
  all_goals ring

theorem pure_vertical_profile (d e r : ℝ) (m : Fin 7) :
    verticalProfile (FreeSurfacePoloidalTriadDiscriminator.pure d) (FreeSurfacePoloidalTriadDiscriminator.pure e) m r=if m=0 then -2*e*jf r else if m=6 then d^2*g r else 0 := by
  unfold verticalProfile
  simp_rw [pure_vertical_primitive,pure_horizontal_doublePrimitive]
  fin_cases m <;> simp [wave]
  all_goals ring

theorem pure_tensor_series (d e : ℝ) (p : Point) (i j : Fin 3) :
    completeTensor (FreeSurfacePoloidalTriadDiscriminator.pure d) (FreeSurfacePoloidalTriadDiscriminator.pure e) p i j=pureMean d p.2 i j+
      series (pureCos d e p.2 i j) (pureSin d e p.2 i j) p.1 := by
  rw [completeTensor,viscous_series]
  fin_cases i <;> fin_cases j <;>
    simp [stress,Fintype.sum_option,profile,horizontal,pure_vertical_profile,pure_horizontal_primitive,
      FreeSurfacePoloidalTriadDiscriminator.pure,pureMean,pureCos,pureSin,q,meanPotential,series,strainCos,strainSin,gradientCos,gradientSin,depthCos,depthSin,
      velocityCos,velocitySin,phase,wave,f,fp,fpp,Fin.sum_univ_succ]
  all_goals ring_nf
  all_goals simp

theorem horizontal_constant (c : ℝ) : horizontalIntegral (fun _ => c)=c := by
  rw [FreeSurfaceTriadMoments.horizontalIntegral_eq_patchMean _ continuous_const]
  exact FreeSurfaceHorizontalRealization.patchMean_const c

theorem horizontal_mean_square (n : ℝ) (c s : Fin 7 → ℝ) :
    horizontalIntegral (fun p => (n+series c s p)^2)=n^2+∑ m,(c m^2+s m^2)/2 := by
  have expand : (fun p => (n+series c s p)^2)=
      fun p => n^2+n*series c s p+(n+series c s p)*series c s p := by funext p; ring
  have intN : Integrable (fun p : ℝ×ℝ => n^2) horizontalMeasure := horizontal_continuous_integrable continuous_const
  have intF : Integrable (fun p => n*series c s p) horizontalMeasure :=
    (horizontal_continuous_integrable (series_continuous c s)).const_mul n
  have intP : Integrable (fun p => (n+series c s p)*series c s p) horizontalMeasure :=
    horizontal_continuous_integrable ((continuous_const.add (series_continuous c s)).mul (series_continuous c s))
  have linear : horizontalIntegral (fun p => n*series c s p)=0 := by
    unfold horizontalIntegral
    rw [integral_const_mul]
    have zero := horizontal_mean c s
    unfold horizontalIntegral at zero
    calc
      _ = n*(period^(-2:ℤ)*(∫ p,series c s p ∂horizontalMeasure)) := by ring
      _ = 0 := by rw [zero,mul_zero]
  have product := horizontal_mean_bilinear n c s c s
  rw [expand,horizontalIntegral,integral_add
    (f := fun p => n^2+n*series c s p) (g := fun p => (n+series c s p)*series c s p) (intN.add intF) intP,
    integral_add (f := fun _ => n^2) (g := fun p => n*series c s p) intN intF]
  unfold horizontalIntegral at linear product
  have constant := horizontal_constant (n^2)
  unfold horizontalIntegral at constant
  simp_rw [←pow_two] at product
  linear_combination constant+linear+product

theorem pure_tensor_horizontal (d e r : ℝ) :
    horizontalIntegral (fun p => ∑ i,∑ j,completeTensor (FreeSurfacePoloidalTriadDiscriminator.pure d) (FreeSurfacePoloidalTriadDiscriminator.pure e) (p,r) i j^2)=
      d^4*f r^4/4+((2*d*fp r)^2+(-2*d*fp r-2*e*jf r)^2+
        2*(d*q r-e*f r)^2+d^4*g r^2+2*d^4*h r^2)/2 := by
  have smooth (i j : Fin 3) : Continuous (fun p : ℝ×ℝ => completeTensor (FreeSurfacePoloidalTriadDiscriminator.pure d) (FreeSurfacePoloidalTriadDiscriminator.pure e) (p,r) i j) :=
    (FreeSurfacePoloidalTriadUpper.completeTensor_continuous _ _ i j).comp (continuous_id.prodMk continuous_const)
  rw [horizontal_sum _ (fun i => continuous_finsetSum _ (fun j _ => (smooth i j).pow 2))]
  have row (i : Fin 3) :
      horizontalIntegral (fun p => ∑ j,completeTensor (FreeSurfacePoloidalTriadDiscriminator.pure d) (FreeSurfacePoloidalTriadDiscriminator.pure e) (p,r) i j^2)=
        ∑ j,horizontalIntegral (fun p => completeTensor (FreeSurfacePoloidalTriadDiscriminator.pure d) (FreeSurfacePoloidalTriadDiscriminator.pure e) (p,r) i j^2) :=
    horizontal_sum _ (fun j => (smooth i j).pow 2)
  simp_rw [row,pure_tensor_series,horizontal_mean_square]
  simp [pureMean,pureCos,pureSin,Fin.sum_univ_succ]
  ring

def density (d e r : ℝ) : ℝ :=
  d^4*f r^4/8+((2*d*fp r)^2+(-2*d*fp r-2*e*jf r)^2+
    2*(d*q r-e*f r)^2+d^4*g r^2+2*d^4*h r^2)/4

def densityCoefficients (d e : ℝ) : Fin 13 → ℝ :=
  ![2*d^2+e^2/144+17*d^4/900,
    -12*d^2+d*e/3-2*d^4/75,
    28*d^2-5*d*e/2+4*d^4/225,
    -32*d^2+8*d*e-e^2/18-2*d^4/45,
    49*d^2/2-25*d*e/3+13*e^2/24+d^4/12,
    -d^2+5*d*e-e^2-37*d^4/450,
    d^2/2-5*d*e/2+11*e^2/18+83*d^4/900,
    -e^2/6-9*d^4/50,e^2/16+257*d^4/720,-2*d^4/3,
    61*d^4/75,-51*d^4/100,51*d^4/400]

theorem density_polynomial (d e r : ℝ) :
    density d e r=∑ n,densityCoefficients d e n*r^n.val := by
  simp [density,densityCoefficients,f,fp,fpp,jf,h,g,q,Fin.sum_univ_succ]
  ring

theorem density_integral (d e : ℝ) :
    (∫ r in Icc (0:ℝ) 1,density d e r)=
      (449/210)*d^2+d*e/7+(41/5040)*e^2+(26753/3243240)*d^4 := by
  simp_rw [density_polynomial]
  rw [polynomial_integral]
  simp [densityCoefficients,Fin.sum_univ_succ]
  ring

theorem retained_mean_norm_contribution (d : ℝ) :
    (∫ r in Icc (0:ℝ) 1,d^4*f r^4/8)=d^4/51480 := by
  have expand : (fun r : ℝ => d^4*f r^4/8)=fun r =>
      ∑ n : Fin 13,(![0,0,0,0,0,0,0,0,d^4/8,-d^4/2,3*d^4/4,-d^4/2,d^4/8] : Fin 13 → ℝ) n*r^n.val := by
    funext r
    simp [f,Fin.sum_univ_succ]
    ring
  rw [expand,polynomial_integral]
  simp [Fin.sum_univ_succ]
  ring

theorem highest_depth_retained (e : ℝ) : densityCoefficients 1 e 12=51/400 := by
  change (51*(1:ℝ)^4/400)=51/400
  norm_num

theorem pure_exact_majorant (d e : ℝ) :
    squaredWorkMajorant (FreeSurfacePoloidalTriadDiscriminator.pure d) (FreeSurfacePoloidalTriadDiscriminator.pure e)=
      (449/210)*d^2+d*e/7+(41/5040)*e^2+(26753/3243240)*d^4 := by
  have smooth : Continuous (fun p : Point => ∑ i,∑ j,
      completeTensor (FreeSurfacePoloidalTriadDiscriminator.pure d) (FreeSurfacePoloidalTriadDiscriminator.pure e) p i j^2) :=
    continuous_finsetSum _ (fun i _ => continuous_finsetSum _
      (fun j _ => (FreeSurfacePoloidalTriadUpper.completeTensor_continuous _ _ i j).pow 2))
  rw [squaredWorkMajorant_physical,slabIntegral_fiber _ smooth]
  simp_rw [pure_tensor_horizontal]
  rw [←integral_div]
  have expand : (fun r : ℝ =>
      (d^4*f r^4/4+((2*d*fp r)^2+(-2*d*fp r-2*e*jf r)^2+
        2*(d*q r-e*f r)^2+d^4*g r^2+2*d^4*h r^2)/2)/2)=density d e := by
    funext r
    unfold density
    ring
  rw [expand,density_integral]

def fixtureUpper (start t : ℝ) : ℝ :=
  squaredWorkMajorant (coefficients (FreeSurfacePoloidalTriadDiscriminator.pure 1) start t) (rate (FreeSurfacePoloidalTriadDiscriminator.pure 1))

theorem fixture_upper_integral (start : ℝ) :
    (∫ t in Icc start (start+1/60),fixtureUpper start t)=
      56723325509461579853/638366929200000000000 := by
  rw [←FreeSurfaceTriadCellWork.physical_time_integral (fixtureUpper start) start (1/60) (by norm_num)]
  have expand : (fun s => fixtureUpper start (start+(1/60)*s))=fun s =>
      ∑ n : Fin 5,(![836606513/162162000,-12012097/729729000,
        238388948879/437837400000,-2421650767297/591080490000000,
        1087321194516353/2127889764000000000] : Fin 5 → ℝ) n*s^n.val := by
    funext s
    unfold fixtureUpper
    rw [pure_history,pure_rate,pure_exact_majorant]
    simp [Fin.sum_univ_succ]
    ring
  rw [expand,polynomial_integral]
  norm_num [Fin.sum_univ_succ]

theorem fixture_lower_le_upper (start : ℝ) :
    max 0 (∫ t in Icc start (start+1/60),fixtureIntegrand start t)≤
      ∫ t in Icc start (start+1/60),fixtureUpper start t := by
  rw [(fixture_positive_raw_lower start).1,fixture_upper_integral]
  norm_num

theorem fixture_pointwise_lower (start t : ℝ) :
    3*(1-449*(t-start)/15)^4/5080≤fixtureUpper start t := by
  unfold fixtureUpper
  rw [pure_history,pure_rate]
  simpa only [mul_one] using pointwise_discriminator_lower (1-449*(t-start)/15) (-449/15)

end
end Navier.Semantics.FreeSurfacePoloidalTriadUpperFixture
