import Navier.Semantics.FreeSurfacePoloidalTriadConvection
import Navier.Semantics.FreeSurfaceTriadPolynomial

/-! Physical horizontal orthogonality and depth integration for the new fixed
candidate. The zero mode has its full mean weight; nonzero quadratures have
weight one half. All formulas descend from physical Lebesgue integrals. -/
namespace Navier.Semantics.FreeSurfacePoloidalTriadMoments
open Set MeasureTheory FreeSurfacePoloidalTriadAlgebra FreeSurfacePoloidalTriadConvection
open FreeSurfaceTriadGreen
open FreeSurfaceTriadMoments (HorizontalRealization horizontalIntegral_eq_patchMean quadratureCoefficients slabIntegral_fiber)
open scoped BigOperators RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

def catalog : FreeSurfaceHorizontalRealization.Band (Fin 7) where
  frequency m := ⟨wave m,by
    have nonzero : ∀ n : Fin 7,wave n≠0 := by decide
    exact nonzero m⟩
  distinct := by decide
  noOpposite := by decide

def series (c s : Fin 7 → ℝ) (p : ℝ×ℝ) : ℝ :=
  ∑ m,(c m*Real.cos (phase m p.1 p.2)+s m*Real.sin (phase m p.1 p.2))

theorem series_continuous (c s : Fin 7 → ℝ) : Continuous (series c s) := by
  unfold series phase
  fun_prop

theorem quadrature_height (c s : ℝ) (m : Fin 7) (x : HorizontalRealization) :
    FreeSurfaceHorizontalRealization.height (wave m) (quadratureCoefficients c s) x=
      c*Real.cos (phase m (x 0) (x 1))+s*Real.sin (phase m (x 0) (x 1)) := by
  rw [FreeSurfaceHorizontalRealization.height_apply]
  simp only [quadratureCoefficients,PiLp.toLp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    FreeSurfaceHorizontalRealization.angle,phase]
  field_simp

theorem quadrature_inner (a b c d : ℝ) :
    inner ℝ (quadratureCoefficients a b) (quadratureCoefficients c d)=(a*c+b*d)/2 := by
  simp only [quadratureCoefficients,PiLp.inner_apply,Fin.sum_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one,RCLike.inner_apply',conj_trivial]
  rw [div_mul_div_comm,div_mul_div_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ)≤2)]
  ring

theorem horizontal_bilinear (a b c d : Fin 7 → ℝ) :
    horizontalIntegral (fun p => series a b p*series c d p)=∑ m,(a m*c m+b m*d m)/2 := by
  rw [horizontalIntegral_eq_patchMean (fun p => series a b p*series c d p)
    ((series_continuous a b).mul (series_continuous c d))]
  have representation : (fun x : HorizontalRealization => series a b (x 0,x 1)*series c d (x 0,x 1))=
      fun x => FreeSurfaceHorizontalRealization.bandHeight catalog
        (fun m => quadratureCoefficients (a m) (b m)) x*
        FreeSurfaceHorizontalRealization.bandHeight catalog
        (fun m => quadratureCoefficients (c m) (d m)) x := by
    funext x
    simp only [series,FreeSurfaceHorizontalRealization.bandHeight,catalog,quadrature_height]
  rw [representation,FreeSurfaceHorizontalRealization.bandHeight_inner]
  exact Finset.sum_congr rfl (fun m _ => quadrature_inner _ _ _ _)

theorem horizontal_mean (a b : Fin 7 → ℝ) : horizontalIntegral (series a b)=0 := by
  rw [horizontalIntegral_eq_patchMean _ (series_continuous a b)]
  unfold series
  rw [FreeSurfaceHorizontalRealization.patchMean_sum _ (by intro m; dsimp only [phase]; fun_prop)]
  apply Finset.sum_eq_zero
  intro m _
  have nonzero : wave m≠0 := (catalog.frequency m).nonzero
  have hc : Continuous (fun x : HorizontalRealization => Real.cos (phase m (x 0) (x 1))) := by
    dsimp only [phase]; fun_prop
  have hs : Continuous (fun x : HorizontalRealization => Real.sin (phase m (x 0) (x 1))) := by
    dsimp only [phase]; fun_prop
  change FreeSurfaceHorizontalRealization.patchMean
    ((fun x => a m*Real.cos (phase m (x 0) (x 1)))+
      (fun x => b m*Real.sin (phase m (x 0) (x 1))))=0
  rw [FreeSurfaceHorizontalRealization.patchMean_add (hc.const_mul _) (hs.const_mul _)]
  change FreeSurfaceHorizontalRealization.patchMean ((a m) • (fun x => Real.cos (phase m (x 0) (x 1))))+
    FreeSurfaceHorizontalRealization.patchMean ((b m) • (fun x => Real.sin (phase m (x 0) (x 1))))=0
  simp only [FreeSurfaceHorizontalRealization.patchMean_smul]
  change a m*FreeSurfaceHorizontalRealization.patchMean (fun x => Real.cos (FreeSurfaceHorizontalRealization.angle (wave m) x))+
    b m*FreeSurfaceHorizontalRealization.patchMean (fun x => Real.sin (FreeSurfaceHorizontalRealization.angle (wave m) x))=0
  rw [FreeSurfaceHorizontalRealization.patchMean_cos,FreeSurfaceHorizontalRealization.patchMean_sin,if_neg nonzero]
  ring

theorem horizontal_mean_bilinear (n : ℝ) (a b c d : Fin 7 → ℝ) :
    horizontalIntegral (fun p => (n+series a b p)*series c d p)=∑ m,(a m*c m+b m*d m)/2 := by
  have expand : (fun p => (n+series a b p)*series c d p)=
      fun p => n*series c d p+series a b p*series c d p := by funext p; ring
  have hn : Integrable (fun p => n*series c d p) horizontalMeasure :=
    (horizontal_continuous_integrable (series_continuous c d)).const_mul n
  have hp : Integrable (fun p => series a b p*series c d p) horizontalMeasure :=
    horizontal_continuous_integrable ((series_continuous a b).mul (series_continuous c d))
  rw [expand,horizontalIntegral,integral_add hn hp,integral_const_mul]
  calc
    _ = n*horizontalIntegral (series c d)+horizontalIntegral (fun p => series a b p*series c d p) := by
      unfold horizontalIntegral
      ring
    _ = _ := by rw [horizontal_mean,horizontal_bilinear]; ring

theorem horizontal_sum {ι : Type} [Fintype ι] (g : ι → (ℝ×ℝ) → ℝ) (hg : ∀ i,Continuous (g i)) :
    horizontalIntegral (fun p => ∑ i,g i p)=∑ i,horizontalIntegral (g i) := by
  unfold horizontalIntegral
  rw [integral_finsetSum _ (fun i _ => horizontal_continuous_integrable (hg i)),Finset.mul_sum]

theorem polynomial_integral {n : ℕ} (c : Fin n → ℝ) :
    (∫ r in Icc (0:ℝ) 1,∑ i,c i*r^i.val)=∑ i,c i/(i.val+1:ℝ) := by
  rw [integral_finsetSum _ (by intro i _; exact (show Continuous (fun r : ℝ => c i*r^i.val) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,FreeSurfaceTriadPolynomial.unit_power_integral]
  ring

def velocitySin (a : Coeff) (r : ℝ) (m : Fin 7) : Vector :=
  ![![a 3*fp r,a 0*r,0],![-2*a 1*r,0,0],![-2*a 2*r,a 2*r,0],
    ![0,0,0],![0,0,0],![0,0,0],![0,0,0]] m
def velocityCos (a : Coeff) (r : ℝ) (m : Fin 7) : Vector :=
  ![![0,0,-a 3*f r],![0,0,0],![0,0,0],![0,0,0],![0,0,0],![0,0,0],![0,0,0]] m
def depthSin (a : Coeff) (r : ℝ) (m : Fin 7) : Vector :=
  ![![a 3*fpp r,a 0,0],![-2*a 1,0,0],![-2*a 2,a 2,0],
    ![0,0,0],![0,0,0],![0,0,0],![0,0,0]] m
def depthCos (a : Coeff) (r : ℝ) (m : Fin 7) : Vector :=
  ![![0,0,-a 3*fp r],![0,0,0],![0,0,0],![0,0,0],![0,0,0],![0,0,0],![0,0,0]] m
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
def strain (a : Coeff) (x y r : ℝ) (i j : Fin 3) : ℝ :=
  (velocityGradient a x y r i j+velocityGradient a x y r j i)/2

theorem velocity_series (a : Coeff) (x y r : ℝ) (i : Fin 3) :
    velocity a x y r i=series (fun m => velocityCos a r m i) (fun m => velocitySin a r m i) (x,y) := by
  fin_cases i <;>
    simp [velocity,base,poloidal,series,velocityCos,velocitySin,wave,phase,
      FreeSurfaceTriadAlgebra.velocity,FreeSurfaceTriadAlgebra.amplitude,
      FreeSurfaceTriadAlgebra.wave,FreeSurfaceTriadAlgebra.phase,Fin.sum_univ_succ] <;> ring

theorem gradient_series (a : Coeff) (x y r : ℝ) (i j : Fin 3) :
    velocityGradient a x y r i j=series (gradientCos a r i j) (gradientSin a r i j) (x,y) := by
  fin_cases i <;> fin_cases j <;>
    simp [velocityGradient,base,poloidalGradient,series,velocityCos,velocitySin,depthCos,depthSin,
      gradientCos,gradientSin,wave,phase,FreeSurfaceTriadAlgebra.velocityGradient,
      FreeSurfaceTriadAlgebra.horizontalWave,FreeSurfaceTriadAlgebra.amplitude,
      FreeSurfaceTriadAlgebra.wave,FreeSurfaceTriadAlgebra.phase,Fin.sum_univ_succ] <;> ring

theorem strain_series (a : Coeff) (x y r : ℝ) (i j : Fin 3) :
    strain a x y r i j=series (strainCos a r i j) (strainSin a r i j) (x,y) := by
  rw [strain,gradient_series,gradient_series]
  simp only [series,strainCos,strainSin,Fin.sum_univ_succ]
  ring

@[fun_prop] theorem f_continuous : Continuous f := by unfold f; fun_prop
@[fun_prop] theorem fp_continuous : Continuous fp := by unfold fp; fun_prop
@[fun_prop] theorem fpp_continuous : Continuous fpp := by unfold fpp; fun_prop

@[fun_prop] theorem velocity_continuous (a : Coeff) (i : Fin 3) :
    Continuous (fun p : Point => velocity a p.1.1 p.1.2 p.2 i) := by
  unfold velocity FreeSurfaceTriadAlgebra.velocity FreeSurfaceTriadAlgebra.phase poloidal
  fin_cases i <;> fun_prop

@[fun_prop] theorem gradient_continuous (a : Coeff) (i j : Fin 3) :
    Continuous (fun p : Point => velocityGradient a p.1.1 p.1.2 p.2 i j) := by
  unfold velocityGradient
  apply (FreeSurfaceTriadGreen.velocityGradient_continuous (base a) i j).add
  fin_cases i <;> fin_cases j <;> unfold poloidalGradient <;> fun_prop

@[fun_prop] theorem strain_continuous (a : Coeff) (i j : Fin 3) :
    Continuous (fun p : Point => strain a p.1.1 p.1.2 p.2 i j) :=
  ((gradient_continuous a i j).add (gradient_continuous a j i)).div_const 2

@[fun_prop] theorem convection_continuous (a : Coeff) (i : Fin 3) :
    Continuous (fun p : Point => convection a p.1.1 p.1.2 p.2 i) := by
  unfold convection
  exact continuous_finsetSum _ (fun j _ => (velocity_continuous a j).mul (gradient_continuous a i j))

def massProfile (r : ℝ) : Coeff := ![r^2/2,2*r^2,5*r^2/2,(fp r^2+f r^2)/2]
def stiffnessProfile (r : ℝ) : Coeff :=
  ![(r^2+1)/2,2*(4*r^2+1),5*(5*r^2+1)/2,2*fp r^2+(fpp r+f r)^2/2]

theorem mass_horizontal (a : Coeff) (r : ℝ) :
    horizontalIntegral (fun p => ∑ i,velocity a p.1 p.2 r i^2)=∑ i,(a i)^2*massProfile r i := by
  rw [horizontal_sum (fun i p => velocity a p.1 p.2 r i^2)
    (fun i => (((velocity_continuous a i).comp (continuous_id.prodMk continuous_const)).pow 2))]
  simp_rw [velocity_series,pow_two,horizontal_bilinear]
  simp [velocitySin,velocityCos,massProfile,Fin.sum_univ_succ]
  ring

theorem stiffness_horizontal (a : Coeff) (r : ℝ) :
    2*horizontalIntegral (fun p => ∑ i,∑ j,strain a p.1 p.2 r i j^2)=
      ∑ i,(a i)^2*stiffnessProfile r i := by
  rw [horizontal_sum (fun i p => ∑ j,strain a p.1 p.2 r i j^2) (fun i => continuous_finsetSum _ (fun j _ =>
    (((strain_continuous a i j).comp (continuous_id.prodMk continuous_const)).pow 2)))]
  have row (i : Fin 3) : horizontalIntegral (fun p => ∑ j,strain a p.1 p.2 r i j^2)=
      ∑ j,horizontalIntegral (fun p => strain a p.1 p.2 r i j^2) :=
    horizontal_sum (fun j p => strain a p.1 p.2 r i j^2)
      (fun j => (((strain_continuous a i j).comp (continuous_id.prodMk continuous_const)).pow 2))
  simp_rw [row,strain_series,pow_two,horizontal_bilinear]
  simp [strainSin,strainCos,gradientSin,gradientCos,velocitySin,velocityCos,depthSin,depthCos,
    wave,stiffnessProfile,Fin.sum_univ_succ]
  ring

theorem poloidal_mass_integral : (∫ r in Icc (0:ℝ) 1,fp r^2+f r^2)=1/7 := by
  have expand : (fun r => fp r^2+f r^2)=fun r =>
      ∑ i : Fin 7,(![0,0,4,-12,10,-2,1] : Fin 7 → ℝ) i*r^i.val := by
    funext r
    simp [f,fp,Fin.sum_univ_succ]
    ring
  rw [expand,polynomial_integral]
  norm_num [Fin.sum_univ_succ]

theorem poloidal_stiffness_integral :
    (∫ r in Icc (0:ℝ) 1,2*fp r^2+(fpp r+f r)^2/2)=449/210 := by
  have expand : (fun r => 2*fp r^2+(fpp r+f r)^2/2)=fun r =>
      ∑ i : Fin 7,(![2,-12,28,-32,49/2,-1,1/2] : Fin 7 → ℝ) i*r^i.val := by
    funext r
    simp [f,fp,fpp,Fin.sum_univ_succ]
    ring
  rw [expand,polynomial_integral]
  norm_num [Fin.sum_univ_succ]

theorem massProfile_integral (i : Fin 4) : (∫ r in Icc (0:ℝ) 1,massProfile r i)=mass i := by
  fin_cases i
  · change (∫ r in Icc (0:ℝ) 1,r^2/2)=1/6
    rw [integral_div,FreeSurfaceTriadPolynomial.unit_power_integral]
    norm_num
  · change (∫ r in Icc (0:ℝ) 1,2*r^2)=2/3
    rw [integral_const_mul,FreeSurfaceTriadPolynomial.unit_power_integral]
    norm_num
  · change (∫ r in Icc (0:ℝ) 1,5*r^2/2)=5/6
    rw [integral_div,integral_const_mul,FreeSurfaceTriadPolynomial.unit_power_integral]
    norm_num
  · change (∫ r in Icc (0:ℝ) 1,(fp r^2+f r^2)/2)=1/14
    rw [integral_div,poloidal_mass_integral]
    norm_num

theorem stiffnessProfile_integral (i : Fin 4) :
    (∫ r in Icc (0:ℝ) 1,stiffnessProfile r i)=stiffness i := by
  have baseIntegral : (∫ r in Icc (0:ℝ) 1,r^2+1)=4/3 := by
    rw [integral_add]
    · rw [FreeSurfaceTriadPolynomial.unit_power_integral]
      norm_num
    all_goals exact (show Continuous _ by fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  fin_cases i
  · change (∫ r in Icc (0:ℝ) 1,(r^2+1)/2)=2/3
    rw [integral_div,baseIntegral]
    norm_num
  · change (∫ r in Icc (0:ℝ) 1,2*(4*r^2+1))=14/3
    rw [integral_const_mul,integral_add]
    · rw [integral_const_mul,FreeSurfaceTriadPolynomial.unit_power_integral]
      norm_num
    all_goals exact (show Continuous _ by fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  · change (∫ r in Icc (0:ℝ) 1,5*(5*r^2+1)/2)=20/3
    rw [integral_div,integral_const_mul,integral_add]
    · rw [integral_const_mul,FreeSurfaceTriadPolynomial.unit_power_integral]
      norm_num
    all_goals exact (show Continuous _ by fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  · exact poloidal_stiffness_integral

theorem physical_mass (a : Coeff) :
    slabIntegral (fun p => ∑ i,velocity a p.1.1 p.1.2 p.2 i^2)=∑ i,mass i*(a i)^2 := by
  rw [slabIntegral_fiber _ (continuous_finsetSum _ (fun i _ => (velocity_continuous a i).pow 2))]
  simp_rw [mass_horizontal]
  rw [integral_finsetSum _ (by intro i _; unfold massProfile; fin_cases i <;> exact
    (show Continuous _ by fun_prop).continuousOn.integrableOn_compact isCompact_Icc)]
  simp_rw [integral_const_mul,massProfile_integral]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem physical_stiffness (a : Coeff) :
    2*slabIntegral (fun p => ∑ i,∑ j,strain a p.1.1 p.1.2 p.2 i j^2)=∑ i,stiffness i*(a i)^2 := by
  rw [slabIntegral_fiber _ (continuous_finsetSum _ (fun i _ => continuous_finsetSum _
    (fun j _ => (strain_continuous a i j).pow 2))),←integral_const_mul]
  simp_rw [stiffness_horizontal]
  rw [integral_finsetSum _ (by intro i _; unfold stiffnessProfile; fin_cases i <;> exact
    (show Continuous _ by fun_prop).continuousOn.integrableOn_compact isCompact_Icc)]
  simp_rw [integral_const_mul,stiffnessProfile_integral]
  apply Finset.sum_congr rfl
  intro i _
  ring

def projectionPolynomial (a : Coeff) (i : Fin 4) : Fin 5 → ℝ :=
  ![![0,0,0,a 1*a 2/2,0],
    ![0,0,0,-2*a 0*a 2-a 2*a 3,a 2*a 3],
    ![0,0,0,3*a 0*a 1/2+a 1*a 3,-2*a 1*a 3],
    ![0,0,0,-4*a 1*a 2,6*a 1*a 2]] i
def projectionProfile (a : Coeff) (r : ℝ) (i : Fin 4) : ℝ :=
  ∑ d,projectionPolynomial a i d*r^d.val

theorem convection_series (a : Coeff) (x y r : ℝ) (i : Fin 3) :
    convection a x y r i=mean a r i+series (fun m => cosine a r m i) (fun m => sine a r m i) (x,y) := by
  rw [full_convection_eq]
  unfold fullConvection series
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem projection_horizontal (a b : Coeff) (r : ℝ) :
    horizontalIntegral (fun p => ∑ i,convection a p.1 p.2 r i*velocity b p.1 p.2 r i)=
      ∑ i,projectionProfile a r i*b i := by
  rw [horizontal_sum (fun i p => convection a p.1 p.2 r i*velocity b p.1 p.2 r i) (fun i =>
    ((convection_continuous a i).comp (continuous_id.prodMk continuous_const)).mul
      ((velocity_continuous b i).comp (continuous_id.prodMk continuous_const)))]
  simp_rw [convection_series,velocity_series,horizontal_mean_bilinear]
  simp [sine,cosine,velocitySin,velocityCos,projectionProfile,projectionPolynomial,Fin.sum_univ_succ,f,fp]
  ring

theorem projectionProfile_integral (a : Coeff) (i : Fin 4) :
    (∫ r in Icc (0:ℝ) 1,projectionProfile a r i)=projectedConvection a i := by
  unfold projectionProfile
  rw [polynomial_integral]
  fin_cases i <;> simp [projectionPolynomial,projectedConvection,Fin.sum_univ_succ] <;> ring

theorem physical_projected_convection (a b : Coeff) :
    slabIntegral (fun p => ∑ i,convection a p.1.1 p.1.2 p.2 i*velocity b p.1.1 p.1.2 p.2 i)=
      ∑ i,projectedConvection a i*b i := by
  rw [slabIntegral_fiber (fun p => ∑ i,convection a p.1.1 p.1.2 p.2 i*velocity b p.1.1 p.1.2 p.2 i)
    (continuous_finsetSum _ (fun i _ =>
    (convection_continuous a i).mul (velocity_continuous b i)))]
  simp_rw [projection_horizontal]
  rw [integral_finsetSum _ (by intro i _; unfold projectionProfile; exact
    (show Continuous _ by fun_prop).continuousOn.integrableOn_compact isCompact_Icc)]
  simp_rw [integral_mul_const,projectionProfile_integral]

end
end Navier.Semantics.FreeSurfacePoloidalTriadMoments
