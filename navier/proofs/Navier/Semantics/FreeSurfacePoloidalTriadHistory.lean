import Navier.Semantics.FreeSurfacePoloidalTriadWeak

/-! Affine reconstruction on one actual absolute interval. The forward-Euler
cell is not an exact ODE trajectory. Its energy identity retains the positive
quadratic step term; no stability policy or physical admission is inferred. -/
namespace Navier.Semantics.FreeSurfacePoloidalTriadHistory
open Set MeasureTheory FreeSurfacePoloidalTriadAlgebra FreeSurfacePoloidalTriadMoments
open FreeSurfacePoloidalTriadConvection
open FreeSurfacePoloidalTriadWeak FreeSurfaceTriadGreen
open FreeSurfaceWeakPeriodic FreeSurfaceWeakIntrinsicTrace FreeSurfaceWeakSmoothEmbedding
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

def kinetic (a : Coeff) : ℝ := (∑ i,mass i*(a i)^2)/2
def strainEnergy (a : Coeff) : ℝ := ∑ i,stiffness i*(a i)^2
def massRateSquared (a : Coeff) : ℝ := ∑ i,mass i*(rate a i)^2

theorem kinetic_physical (a : Coeff) : kinetic a=
    slabIntegral (fun p => ∑ i,velocity a p.1.1 p.1.2 p.2 i^2)/2 := by
  rw [physical_mass]
  rfl

theorem strainEnergy_physical (a : Coeff) : strainEnergy a=
    2*slabIntegral (fun p => ∑ i,∑ j,strain a p.1.1 p.1.2 p.2 i j^2) := by
  rw [physical_stiffness]
  rfl

theorem projected_energy_rate (a : Coeff) :
    (∑ i,mass i*a i*rate a i)+strainEnergy a=0 := by
  have each (i : Fin 4) : mass i*a i*rate a i+stiffness i*(a i)^2+
      a i*projectedConvection a i=0 := by
    linear_combination a i*rate_equation a i
  have total : (∑ i,(mass i*a i*rate a i+stiffness i*(a i)^2+a i*projectedConvection a i))=0 :=
    Finset.sum_eq_zero (fun i _ => each i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,projected_energy_cancellation,add_zero] at total
  exact total

theorem exact_euler_energy_identity (a : Coeff) (dt : ℝ) :
    kinetic (endpoint a dt)+dt*strainEnergy a=kinetic a+dt^2/2*massRateSquared a := by
  have expand : (∑ i,mass i*(endpoint a dt i)^2)=
      (∑ i,mass i*(a i)^2)+2*dt*(∑ i,mass i*a i*rate a i)+
        dt^2*(∑ i,mass i*(rate a i)^2) := by
    calc
      _ = ∑ i,(mass i*(a i)^2+2*dt*(mass i*a i*rate a i)+dt^2*(mass i*(rate a i)^2)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [endpoint,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        ring
      _ = _ := by simp only [Finset.sum_add_distrib,Finset.mul_sum]
  unfold kinetic massRateSquared
  rw [expand]
  linear_combination dt*projected_energy_rate a

theorem massRateSquared_nonneg (a : Coeff) : 0≤massRateSquared a := by
  unfold massRateSquared
  apply Finset.sum_nonneg
  intro i _
  have positive : 0<mass i := by fin_cases i <;> norm_num [mass]
  exact mul_nonneg positive.le (sq_nonneg _)

def fieldHistory (a : Coeff) (start t : ℝ) : WeakField :=
  embedC1 (candidate (coefficients a start t))

theorem history_compatible (a : Coeff) (start t : ℝ) : fieldHistory a start t∈CompatibleWeakFields :=
  candidate_compatible _

theorem actual_history_endpoints (a : Coeff) (start duration : ℝ) :
    fieldHistory a start start=embedC1 (candidate a) ∧
      fieldHistory a start (start+duration)=embedC1 (candidate (endpoint a duration)) := by
  exact ⟨congrArg (fun q => embedC1 (candidate q)) (absolute_endpoints a start duration).1,
    congrArg (fun q => embedC1 (candidate q)) (absolute_endpoints a start duration).2⟩

theorem velocity_affine (a b : Coeff) (s x y r : ℝ) (i : Fin 3) :
    velocity (a+s • b) x y r i=velocity a x y r i+s*velocity b x y r i := by
  fin_cases i <;> simp [velocity,base,poloidal,FreeSurfaceTriadAlgebra.velocity,
    FreeSurfaceTriadAlgebra.amplitude,Fin.sum_univ_succ] <;> ring

theorem actual_time_derivative (a : Coeff) (start t x y r : ℝ) (i : Fin 3) :
    HasDerivAt (fun s => velocity (coefficients a start s) x y r i)
      (velocity (rate a) x y r i) t := by
  have same : (fun s => velocity (coefficients a start s) x y r i)=
      fun s => velocity a x y r i+(s-start)*velocity (rate a) x y r i := by
    funext s
    exact velocity_affine a (rate a) (s-start) x y r i
  rw [same]
  convert! (hasDerivAt_const t (velocity a x y r i)).add
    (((hasDerivAt_id t).sub_const start).mul_const (velocity (rate a) x y r i)) using 1
  norm_num

/-- Restricting a reconstructed history retains its slope. Recomputing Euler
rates at a later point is a different candidate, not this history restriction. -/
theorem absolute_restriction (a : Coeff) (start cut t : ℝ) :
    coefficients a start t=coefficients a start cut+(t-cut) • rate a := by
  funext i
  simp only [coefficients,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem all_generated_modes_active : ∀ m : Fin 7,
    (sine (fun _ => 1) (1/2) m 0)^2+(sine (fun _ => 1) (1/2) m 1)^2+
      (cosine (fun _ => 1) (1/2) m 2)^2>0 := by
  intro m
  fin_cases m <;> norm_num [sine,cosine,f,fp,fpp] <;> positivity

theorem retained_mean_active : mean (fun _ => 1) (1/2) 2=1/32 := by
  change (1:ℝ)^2*f (1/2)*fp (1/2)=1/32
  norm_num [f,fp]

theorem normal_viscous_top (a : Coeff) (x y : ℝ) :
    viscous a ((x,y),1) 2 2=2*a 3*Real.cos x := by
  simp [viscous,velocityGradient,FreeSurfaceTriadAlgebra.velocityGradient,
    FreeSurfaceTriadAlgebra.amplitude,poloidalGradient,fp,Fin.sum_univ_succ]
  ring

end
end Navier.Semantics.FreeSurfacePoloidalTriadHistory
