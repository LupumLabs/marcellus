import Navier.Semantics.FreeSurfaceTriadAlgebra

/-! A distinct four-amplitude fixed-slab candidate. The cubic poloidal lift is
bottom-zero and top-impermeable; tests and physical solutions receive no new
top condition. All products below are physical products before Fourier synthesis. -/
namespace Navier.Semantics.FreeSurfacePoloidalTriadAlgebra
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

abbrev Coeff := Fin 4 → ℝ
abbrev Vector := Fin 3 → ℝ
abbrev Tensor := Fin 3 → Fin 3 → ℝ

def base (a : Coeff) : FreeSurfaceTriadAlgebra.Coeff := ![a 0,a 1,a 2]
def f (r : ℝ) : ℝ := r^2-r^3
def fp (r : ℝ) : ℝ := 2*r-3*r^2
def fpp (r : ℝ) : ℝ := 2-6*r

theorem f_derivative (r : ℝ) : HasDerivAt f (fp r) r := by
  unfold f fp
  convert! ((hasDerivAt_id r).pow 2).sub ((hasDerivAt_id r).pow 3) using 1
  all_goals simp only [id_eq]
  all_goals ring

theorem fp_derivative (r : ℝ) : HasDerivAt fp (fpp r) r := by
  unfold fp fpp
  convert! ((hasDerivAt_id r).const_mul 2).sub (((hasDerivAt_id r).pow 2).const_mul 3) using 1
  all_goals simp only [id_eq]
  all_goals ring

def poloidal (x _y r : ℝ) : Vector := ![fp r*Real.sin x,0,-f r*Real.cos x]
def poloidalGradient (x _y r : ℝ) : Tensor :=
  ![![fp r*Real.cos x,0,fpp r*Real.sin x],
    ![0,0,0],![f r*Real.sin x,0,-fp r*Real.cos x]]

def velocity (a : Coeff) (x y r : ℝ) (i : Fin 3) : ℝ :=
  FreeSurfaceTriadAlgebra.velocity (base a) x y r i+a 3*poloidal x y r i

def velocityGradient (a : Coeff) (x y r : ℝ) (i j : Fin 3) : ℝ :=
  FreeSurfaceTriadAlgebra.velocityGradient (base a) x y r i j+a 3*poloidalGradient x y r i j

def convection (a : Coeff) (x y r : ℝ) (i : Fin 3) : ℝ :=
  ∑ j,velocity a x y r j*velocityGradient a x y r i j

def mass : Coeff := ![1/6,2/3,5/6,1/14]
def stiffness : Coeff := ![2/3,14/3,20/3,449/210]
def projectedConvection (a : Coeff) : Coeff :=
  ![a 1*a 2/8,-a 0*a 2/2-a 3*a 2/20,
    3*a 0*a 1/8-3*a 3*a 1/20,a 1*a 2/5]
def rate (a : Coeff) : Coeff :=
  ![-4*a 0-3*a 1*a 2/4,
    -7*a 1+3*a 0*a 2/4+3*a 3*a 2/40,
    -8*a 2-9*a 0*a 1/20+9*a 3*a 1/50,
    -449*a 3/15-14*a 1*a 2/5]
def endpoint (a : Coeff) (dt : ℝ) : Coeff := a+dt • rate a
def coefficients (a : Coeff) (start t : ℝ) : Coeff := a+(t-start) • rate a

theorem projected_energy_cancellation (a : Coeff) : ∑ i,a i*projectedConvection a i=0 := by
  simp [projectedConvection,Fin.sum_univ_succ]
  ring

theorem rate_equation (a : Coeff) (i : Fin 4) :
    mass i*rate a i+stiffness i*a i+projectedConvection a i=0 := by
  fin_cases i <;> simp [mass,stiffness,rate,projectedConvection] <;> ring

theorem euler_update (a : Coeff) (dt : ℝ) (positive : 0<dt) (i : Fin 4) :
    mass i*((endpoint a dt i-a i)/dt)+stiffness i*a i+projectedConvection a i=0 := by
  have ratio : (endpoint a dt i-a i)/dt=rate a i := by
    simp [endpoint,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ne_of_gt positive]
  rw [ratio]
  exact rate_equation a i

theorem absolute_endpoints (a : Coeff) (start dt : ℝ) :
    coefficients a start start=a ∧ coefficients a start (start+dt)=endpoint a dt := by
  simp [coefficients,endpoint]

theorem zero_poloidal_not_invariant : rate ![0,1,1,0] 3= -14/5 := by
  change -449*(0:ℝ)/15-14*1*1/5= -14/5
  norm_num

theorem poloidal_dx (x y r : ℝ) (i : Fin 3) :
    HasDerivAt (fun v => poloidal v y r i) (poloidalGradient x y r i 0) x := by
  fin_cases i
  · exact (Real.hasDerivAt_sin x).const_mul (fp r)
  · exact hasDerivAt_const x 0
  · change HasDerivAt (fun v => -f r*Real.cos v) (f r*Real.sin x) x
    convert! (Real.hasDerivAt_cos x).const_mul (-f r) using 1
    all_goals first | rfl | ring

theorem poloidal_dy (x y r : ℝ) (i : Fin 3) :
    HasDerivAt (fun v => poloidal x v r i) (poloidalGradient x y r i 1) y := by
  fin_cases i <;> exact hasDerivAt_const y _

theorem poloidal_dr (x y r : ℝ) (i : Fin 3) :
    HasDerivAt (fun v => poloidal x y v i) (poloidalGradient x y r i 2) r := by
  fin_cases i
  · exact (fp_derivative r).mul_const (Real.sin x)
  · exact hasDerivAt_const r 0
  · change HasDerivAt (fun v => -f v*Real.cos x) (-fp r*Real.cos x) r
    exact (f_derivative r).neg.mul_const (Real.cos x)

theorem velocity_dx (a : Coeff) (x y r : ℝ) (i : Fin 3) :
    HasDerivAt (fun v => velocity a v y r i) (velocityGradient a x y r i 0) x :=
  (FreeSurfaceTriadAlgebra.velocity_dx (base a) x y r i).add ((poloidal_dx x y r i).const_mul (a 3))

theorem velocity_dy (a : Coeff) (x y r : ℝ) (i : Fin 3) :
    HasDerivAt (fun v => velocity a x v r i) (velocityGradient a x y r i 1) y :=
  (FreeSurfaceTriadAlgebra.velocity_dy (base a) x y r i).add ((poloidal_dy x y r i).const_mul (a 3))

theorem velocity_dr (a : Coeff) (x y r : ℝ) (i : Fin 3) :
    HasDerivAt (fun v => velocity a x y v i) (velocityGradient a x y r i 2) r :=
  (FreeSurfaceTriadAlgebra.velocity_dr (base a) x y r i).add ((poloidal_dr x y r i).const_mul (a 3))

theorem divergence_zero (a : Coeff) (x y r : ℝ) : ∑ i,velocityGradient a x y r i i=0 := by
  rw [show (∑ i,velocityGradient a x y r i i)=
      (∑ i,FreeSurfaceTriadAlgebra.velocityGradient (base a) x y r i i)+
        a 3*(∑ i,poloidalGradient x y r i i) by
    simp [velocityGradient,Finset.sum_add_distrib,Finset.mul_sum]]
  rw [FreeSurfaceTriadAlgebra.divergence_zero]
  simp [poloidalGradient,Fin.sum_univ_succ]

theorem bottom_zero (a : Coeff) (x y : ℝ) (i : Fin 3) : velocity a x y 0 i=0 := by
  fin_cases i <;> simp [velocity,FreeSurfaceTriadAlgebra.bottom_zero,poloidal,f,fp]

theorem vertical_velocity (a : Coeff) (x y r : ℝ) : velocity a x y r 2= -a 3*f r*Real.cos x := by
  simp [velocity,FreeSurfaceTriadAlgebra.vertical_velocity_zero,poloidal]
  ring

theorem top_normal_zero (a : Coeff) (x y : ℝ) : velocity a x y 1 2=0 := by
  simp [vertical_velocity,f]

theorem interior_vertical_transport (d : ℝ) :
    velocity ![0,0,0,d] (Real.pi/4) 0 (1/2) 2*
      velocityGradient ![0,0,0,d] (Real.pi/4) 0 (1/2) 0 2=d^2/16 := by
  simp [velocity,velocityGradient,base,poloidal,poloidalGradient,f,fp,fpp,
    FreeSurfaceTriadAlgebra.velocity,FreeSurfaceTriadAlgebra.velocityGradient,
    FreeSurfaceTriadAlgebra.amplitude,Fin.sum_univ_succ,
    Real.sin_pi_div_four,Real.cos_pi_div_four]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

end
end Navier.Semantics.FreeSurfacePoloidalTriadAlgebra
