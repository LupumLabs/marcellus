import Navier.Semantics.FreeSurfacePoloidalTriadTest

/-! A physically work-bearing generated harmonic, distinguished from the null
vertical mean. The discriminator uses the complete independently defined weak
action, not a projected residual or a restricted top-impermeable test space. -/
namespace Navier.Semantics.FreeSurfacePoloidalTriadDiscriminator
open Set MeasureTheory FreeSurfacePoloidalTriadAlgebra FreeSurfacePoloidalTriadConvection
open FreeSurfacePoloidalTriadMoments FreeSurfacePoloidalTriadWeak
open FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure FreeSurfaceWeakSmoothEmbedding
open FreeSurfaceWeakPeriodic FreeSurfaceWeakIntrinsicTrace
open FreeSurfaceTriadMoments (slabIntegral_fiber)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

def pure (d : ℝ) : Coeff := fun i => if i=3 then d else 0

theorem pure_rate (d : ℝ) : rate (pure d)=pure (-449*d/15) := by
  funext i
  fin_cases i <;> simp [pure,rate]

theorem pure_history (d start t : ℝ) :
    coefficients (pure d) start t=pure (d-449*d*(t-start)/15) := by
  rw [coefficients,pure_rate]
  funext i
  fin_cases i <;> simp [pure]
  all_goals ring

theorem acceleration_series (a b : Coeff) (p : Point) (i : Fin 3) :
    acceleration a b p i=mean a p.2 i+
      series (fun m => velocityCos b p.2 m i+cosine a p.2 m i)
        (fun m => velocitySin b p.2 m i+sine a p.2 m i) p.1 := by
  rw [acceleration,velocity_series,convection_series]
  simp only [series,add_mul,Finset.sum_add_distrib]
  ring

theorem viscous_series (a : Coeff) (p : Point) (i j : Fin 3) :
    viscous a p i j=series
      (fun m => 2*FreeSurfacePoloidalTriadMoments.strainCos a p.2 i j m)
      (fun m => 2*FreeSurfacePoloidalTriadMoments.strainSin a p.2 i j m) p.1 := by
  have equal : viscous a p i j=2*FreeSurfacePoloidalTriadMoments.strain a p.1.1 p.1.2 p.2 i j := by
    unfold viscous FreeSurfacePoloidalTriadMoments.strain
    ring
  rw [equal,FreeSurfacePoloidalTriadMoments.strain_series]
  simp only [series,Fin.sum_univ_succ]
  ring

theorem test_value_series (c : ℝ) (p : Point) (i : Fin 3) :
    ((FreeSurfacePoloidalTriadTest.field c).component i).value p=
      series (fun m => FreeSurfacePoloidalTriadTest.valueCos c p.2 m i)
        (fun m => FreeSurfacePoloidalTriadTest.valueSin c p.2 m i) p.1 := by
  rw [FreeSurfacePoloidalTriadTest.field_value]
  exact FreeSurfacePoloidalTriadTest.value_series c p.1.1 p.1.2 p.2 i

theorem test_strain_series (c : ℝ) (p : Point) (i j : Fin 3) :
    FreeSurfaceTriadGreen.strain (fun k l => (FreeSurfacePoloidalTriadTest.field c).derivative k l p) i j=
      series (FreeSurfacePoloidalTriadTest.strainCos c p.2 i j)
        (FreeSurfacePoloidalTriadTest.strainSin c p.2 i j) p.1 := by
  rw [FreeSurfacePoloidalTriadTest.field_strain]
  exact FreeSurfacePoloidalTriadTest.strain_series c p.1.1 p.1.2 p.2 i j

theorem acceleration_test_horizontal (d e c r : ℝ) :
    horizontalIntegral (fun p => ∑ i,acceleration (pure d) (pure e) (p,r) i*
      ((FreeSurfacePoloidalTriadTest.field c).component i).value (p,r))=
        -c*d^2*r*(fp r^2-f r*fpp r) := by
  rw [horizontal_sum (fun i p => acceleration (pure d) (pure e) (p,r) i*
    ((FreeSurfacePoloidalTriadTest.field c).component i).value (p,r)) (fun i =>
      ((acceleration_continuous (pure d) (pure e) i).comp (continuous_id.prodMk continuous_const)).mul
        (((FreeSurfacePoloidalTriadTest.field c).component i).continuous_value.comp
          (continuous_id.prodMk continuous_const)))]
  simp_rw [acceleration_series,test_value_series,horizontal_mean_bilinear]
  simp [pure,velocityCos,velocitySin,sine,cosine,
    FreeSurfacePoloidalTriadTest.valueCos,FreeSurfacePoloidalTriadTest.valueSin,Fin.sum_univ_succ]
  ring

theorem viscous_test_horizontal (d c r : ℝ) :
    horizontalIntegral (fun p => ∑ i,∑ j,viscous (pure d) (p,r) i j*
      FreeSurfaceTriadGreen.strain
        (fun k l => (FreeSurfacePoloidalTriadTest.field c).derivative k l (p,r)) i j)=0 := by
  have testContinuous (i j : Fin 3) : Continuous (fun p : ℝ×ℝ =>
      FreeSurfaceTriadGreen.strain (fun k l => (FreeSurfacePoloidalTriadTest.field c).derivative k l (p,r)) i j) :=
    (((FreeSurfacePoloidalTriadTest.field c).derivative_continuous i j).comp
      (continuous_id.prodMk continuous_const)).add
      (((FreeSurfacePoloidalTriadTest.field c).derivative_continuous j i).comp
        (continuous_id.prodMk continuous_const)) |>.div_const 2
  have rowContinuous (i j : Fin 3) : Continuous (fun p : ℝ×ℝ => viscous (pure d) (p,r) i j*
      FreeSurfaceTriadGreen.strain (fun k l => (FreeSurfacePoloidalTriadTest.field c).derivative k l (p,r)) i j) :=
    ((viscous_continuous (pure d) i j).comp (continuous_id.prodMk continuous_const)).mul (testContinuous i j)
  rw [horizontal_sum (fun i p => ∑ j,viscous (pure d) (p,r) i j*
      FreeSurfaceTriadGreen.strain (fun k l => (FreeSurfacePoloidalTriadTest.field c).derivative k l (p,r)) i j)
    (fun i => continuous_finsetSum _ (fun j _ => rowContinuous i j))]
  have row (i : Fin 3) := horizontal_sum (fun j p => viscous (pure d) (p,r) i j*
      FreeSurfaceTriadGreen.strain (fun k l => (FreeSurfacePoloidalTriadTest.field c).derivative k l (p,r)) i j)
    (fun j => rowContinuous i j)
  simp_rw [row,viscous_series,test_strain_series,horizontal_bilinear]
  simp [FreeSurfacePoloidalTriadMoments.strainCos,FreeSurfacePoloidalTriadMoments.strainSin,
    gradientCos,gradientSin,velocityCos,velocitySin,depthCos,depthSin,
    FreeSurfacePoloidalTriadTest.strainCos,FreeSurfacePoloidalTriadTest.strainSin,Fin.sum_univ_succ]

theorem transport_shape_integral :
    (∫ r in Icc (0:ℝ) 1,r*(fp r^2-f r*fpp r))=1/5 := by
  have expand : (fun r => r*(fp r^2-f r*fpp r))=fun r =>
      ∑ i : Fin 6,(![0,0,0,2,-4,3] : Fin 6 → ℝ) i*r^i.val := by
    funext r
    simp [f,fp,fpp,Fin.sum_univ_succ]
    ring
  rw [expand,polynomial_integral]
  norm_num [Fin.sum_univ_succ]

theorem exact_action (d e c : ℝ) :
    action (pure d) (pure e) (embedC1 (FreeSurfacePoloidalTriadTest.field c))=c*d^2/5 := by
  rw [action_embed,c1Action]
  have accelerationSmooth : Continuous (fun p : Point => ∑ i,acceleration (pure d) (pure e) p i*
      ((FreeSurfacePoloidalTriadTest.field c).component i).value p) :=
    continuous_finsetSum _ (fun i _ => (acceleration_continuous (pure d) (pure e) i).mul
      ((FreeSurfacePoloidalTriadTest.field c).component i).continuous_value)
  have viscousSmooth : Continuous (fun p : Point => ∑ i,∑ j,viscous (pure d) p i j*
      FreeSurfaceTriadGreen.strain (fun k l => (FreeSurfacePoloidalTriadTest.field c).derivative k l p) i j) := by
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact (viscous_continuous (pure d) i j).mul
      ((((FreeSurfacePoloidalTriadTest.field c).derivative_continuous i j).add
        ((FreeSurfacePoloidalTriadTest.field c).derivative_continuous j i)).div_const 2)
  rw [slabIntegral_fiber _ accelerationSmooth,slabIntegral_fiber _ viscousSmooth]
  simp_rw [acceleration_test_horizontal,viscous_test_horizontal]
  have factor : (fun r => -c*d^2*r*(fp r^2-f r*fpp r))=
      fun r => (-c*d^2)*(r*(fp r^2-f r*fpp r)) := by funext r; ring
  rw [factor,integral_const_mul,transport_shape_integral,integral_zero]
  ring

theorem exact_test_quotient (d e : ℝ) :
    (action (pure d) (pure e) (embedC1 (FreeSurfacePoloidalTriadTest.field 1)))^2/
      FreeSurfacePairedWork.dissipation (embedC1 (FreeSurfacePoloidalTriadTest.field 1))=3*d^4/5080 := by
  rw [exact_action,FreeSurfacePoloidalTriadTest.exact_dissipation]
  ring

/-- Every all-compatible-tests squared work majorant must price this mode.
No completeness, density, measurability of a dual supremum or optimizer is assumed. -/
theorem lower_for_every_work_majorant (d e M : ℝ)
    (majorant : ∀ w : WeakField,w∈CompatibleWeakFields →
      (action (pure d) (pure e) w)^2≤M*FreeSurfacePairedWork.dissipation w) :
    3*d^4/5080≤M := by
  have h := majorant (embedC1 (FreeSurfacePoloidalTriadTest.field 1))
    (FreeSurfacePoloidalTriadTest.compatible 1)
  have positive : 0<FreeSurfacePairedWork.dissipation (embedC1 (FreeSurfacePoloidalTriadTest.field 1)) := by
    rw [FreeSurfacePoloidalTriadTest.exact_dissipation]
    norm_num
  have ratio := (div_le_iff₀ positive).mpr h
  rwa [exact_test_quotient] at ratio

theorem lower_strictly_positive (d : ℝ) (nonzero : d≠0) : 0<3*d^4/5080 := by positivity

def fixtureIntegrand (start t : ℝ) : ℝ :=
  2*action (coefficients (pure 1) start t) (rate (pure 1))
    (embedC1 (FreeSurfacePoloidalTriadTest.field (1/1024)))-
      FreeSurfacePairedWork.dissipation (embedC1 (FreeSurfacePoloidalTriadTest.field (1/1024)))

theorem fixture_integral (start : ℝ) :
    (∫ t in Icc start (start+1/60),fixtureIntegrand start t)=16279441/5971968000000 := by
  rw [←FreeSurfaceTriadCellWork.physical_time_integral (fixtureIntegrand start) start (1/60) (by norm_num)]
  have expand : (fun s => fixtureIntegrand start (start+(1/60)*s))=fun s =>
      ∑ i : Fin 3,(![2*(1/1024)/5-(1/1024)^2*(1016/15),
        2*(1/1024)/5*(-2*449/900),2*(1/1024)/5*(449/900)^2] : Fin 3 → ℝ) i*s^i.val := by
    funext s
    unfold fixtureIntegrand
    rw [pure_history,pure_rate,exact_action,FreeSurfacePoloidalTriadTest.exact_dissipation]
    simp [Fin.sum_univ_succ]
    ring
  rw [expand,polynomial_integral]
  norm_num [Fin.sum_univ_succ]

theorem fixture_positive_raw_lower (start : ℝ) :
    max 0 (∫ t in Icc start (start+1/60),fixtureIntegrand start t)=16279441/5971968000000 ∧
      (0:ℝ)<16279441/5971968000000 := by
  rw [fixture_integral]
  norm_num

end
end Navier.Semantics.FreeSurfacePoloidalTriadDiscriminator
