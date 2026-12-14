import Navier.Semantics.FreeSurfacePoloidalTriadAlgebra

/-! Complete three-component convection. Seven nonzero real sign-pair modes
and the vertical mean are retained. No projection defines the physical product. -/
namespace Navier.Semantics.FreeSurfacePoloidalTriadConvection
open FreeSurfacePoloidalTriadAlgebra
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

def wave (m : Fin 7) : Fin 2 → ℤ :=
  ![![1,0],![0,2],![1,2],![1,-2],![2,2],![1,4],![2,0]] m
def phase (m : Fin 7) (x y : ℝ) : ℝ := (wave m 0:ℝ)*x+(wave m 1:ℝ)*y

def mean (a : Coeff) (r : ℝ) : Vector := ![0,0,(a 3)^2*f r*fp r]
def sine (a : Coeff) (r : ℝ) (m : Fin 7) : Vector :=
  ![![-4*a 1*a 2*r^2,a 1*a 2*r^2,0],
    ![2*a 0*a 2*r^2+a 2*a 3*f r,
      -2*a 0*a 2*r^2-a 2*a 3*(r*fp r+f r)/2,0],
    ![-2*a 0*a 1*r^2+a 1*a 3*(f r-r*fp r),-a 0*a 1*r^2,0],
    ![-2*a 0*a 1*r^2-a 1*a 3*(f r-r*fp r),a 0*a 1*r^2,0],
    ![-2*a 0*a 2*r^2+a 2*a 3*(f r-2*r*fp r),a 2*a 3*(r*fp r-f r)/2,0],
    ![0,-a 1*a 2*r^2,0],
    ![(a 3)^2*(fp r^2-f r*fpp r)/2,a 0*a 3*(r*fp r-f r)/2,0]] m
def cosine (a : Coeff) (r : ℝ) (m : Fin 7) : Vector :=
  ![![0,0,0],![0,0,-a 2*a 3*r*f r],![0,0,a 1*a 3*r*f r],
    ![0,0,-a 1*a 3*r*f r],![0,0,a 2*a 3*r*f r],![0,0,0],![0,0,0]] m

def fullConvection (a : Coeff) (x y r : ℝ) (i : Fin 3) : ℝ :=
  mean a r i+∑ m,(sine a r m i*Real.sin (phase m x y)+cosine a r m i*Real.cos (phase m x y))

def mixed (a : Coeff) (x y r : ℝ) : Vector :=
  ![a 1*(f r-r*fp r)*(Real.sin (x+2*y)-Real.sin (x-2*y))+
      a 2*(f r*Real.sin (2*y)+(f r-2*r*fp r)*Real.sin (2*x+2*y)),
    a 0*(r*fp r-f r)/2*Real.sin (2*x)+
      a 2/2*((r*fp r-f r)*Real.sin (2*x+2*y)-(r*fp r+f r)*Real.sin (2*y)),
    a 1*r*f r*(Real.cos (x+2*y)-Real.cos (x-2*y))+
      a 2*r*f r*(Real.cos (2*x+2*y)-Real.cos (2*y))]

theorem product_identities (x y : ℝ) :
    (2*Real.sin x*Real.cos x=Real.sin (2*x)) ∧
    (2*Real.cos x*Real.sin (2*y)=Real.sin (x+2*y)-Real.sin (x-2*y)) ∧
    (2*Real.sin x*Real.sin (2*y)=Real.cos (x-2*y)-Real.cos (x+2*y)) ∧
    (2*Real.sin x*Real.cos (x+2*y)=Real.sin (2*x+2*y)-Real.sin (2*y)) ∧
    (2*Real.cos x*Real.sin (x+2*y)=Real.sin (2*x+2*y)+Real.sin (2*y)) ∧
    (2*Real.sin x*Real.sin (x+2*y)=Real.cos (2*y)-Real.cos (2*x+2*y)) := by
  have sc := Real.sin_sq_add_cos_sq x
  constructor
  · rw [Real.sin_two_mul]
  constructor
  · rw [Real.sin_add,Real.sin_sub]
    ring
  constructor
  · rw [Real.cos_sub,Real.cos_add]
    ring
  constructor
  · rw [show 2*x+2*y=x+(x+2*y) by ring,Real.sin_add,Real.sin_add,Real.cos_add]
    linear_combination -Real.sin (2*y)*sc
  constructor
  · rw [show 2*x+2*y=x+(x+2*y) by ring]
    simp only [Real.sin_add,Real.cos_add]
    linear_combination Real.sin (2*y)*sc
  · rw [show 2*x+2*y=x+(x+2*y) by ring,Real.cos_add,Real.sin_add,Real.cos_add]
    linear_combination Real.cos (2*y)*sc

theorem mixed_convection (a : Coeff) (x y r : ℝ) (i : Fin 3) :
    (∑ j,(FreeSurfaceTriadAlgebra.velocity (base a) x y r j*poloidalGradient x y r i j+
      poloidal x y r j*FreeSurfaceTriadAlgebra.velocityGradient (base a) x y r i j))=mixed a x y r i := by
  obtain ⟨p0,p1,p2,p3,p4,p5⟩ := product_identities x y
  fin_cases i
  · simp [FreeSurfaceTriadAlgebra.velocity,FreeSurfaceTriadAlgebra.velocityGradient,
      FreeSurfaceTriadAlgebra.amplitude,FreeSurfaceTriadAlgebra.horizontalWave,
      FreeSurfaceTriadAlgebra.wave,FreeSurfaceTriadAlgebra.phase,base,poloidal,poloidalGradient,mixed,Fin.sum_univ_succ]
    linear_combination a 1*(f r-r*fp r)*p1+a 2*(f r-r*fp r)*p4-a 2*r*fp r*p3
  · simp [FreeSurfaceTriadAlgebra.velocity,FreeSurfaceTriadAlgebra.velocityGradient,
      FreeSurfaceTriadAlgebra.amplitude,FreeSurfaceTriadAlgebra.horizontalWave,
      FreeSurfaceTriadAlgebra.wave,FreeSurfaceTriadAlgebra.phase,base,poloidal,poloidalGradient,mixed,Fin.sum_univ_succ]
    linear_combination a 0*(r*fp r-f r)/2*p0+a 2*r*fp r/2*p3-a 2*f r/2*p4
  · simp [FreeSurfaceTriadAlgebra.velocity,FreeSurfaceTriadAlgebra.velocityGradient,
      FreeSurfaceTriadAlgebra.amplitude,FreeSurfaceTriadAlgebra.horizontalWave,
      FreeSurfaceTriadAlgebra.wave,FreeSurfaceTriadAlgebra.phase,base,poloidal,poloidalGradient,mixed,Fin.sum_univ_succ]
    linear_combination -a 1*r*f r*p2-a 2*r*f r*p5

theorem poloidal_convection (x y r : ℝ) (i : Fin 3) :
    (∑ j,poloidal x y r j*poloidalGradient x y r i j)=
      (![ (fp r^2-f r*fpp r)/2*Real.sin (2*x),0,f r*fp r] : Vector) i := by
  have p0 := (product_identities x y).1
  have sc := Real.sin_sq_add_cos_sq x
  fin_cases i
  · simp [poloidal,poloidalGradient,Fin.sum_univ_succ]
    linear_combination (fp r^2-f r*fpp r)/2*p0
  · simp [poloidal,poloidalGradient,Fin.sum_univ_succ]
  · simp [poloidal,poloidalGradient,Fin.sum_univ_succ]
    linear_combination f r*fp r*sc

theorem convection_split (a : Coeff) (x y r : ℝ) (i : Fin 3) :
    convection a x y r i=FreeSurfaceTriadAlgebra.convection (base a) x y r i+
      a 3*(∑ j,(FreeSurfaceTriadAlgebra.velocity (base a) x y r j*poloidalGradient x y r i j+
        poloidal x y r j*FreeSurfaceTriadAlgebra.velocityGradient (base a) x y r i j))+
      (a 3)^2*(∑ j,poloidal x y r j*poloidalGradient x y r i j) := by
  simp [convection,velocity,velocityGradient,FreeSurfaceTriadAlgebra.convection,Fin.sum_univ_succ]
  ring

theorem full_convection_eq (a : Coeff) (x y r : ℝ) (i : Fin 3) :
    convection a x y r i=fullConvection a x y r i := by
  rw [convection_split,FreeSurfaceTriadAlgebra.full_convection_eq,mixed_convection,poloidal_convection]
  fin_cases i <;>
    simp [fullConvection,mean,sine,cosine,wave,phase,mixed,
      FreeSurfaceTriadAlgebra.fullConvection,FreeSurfaceTriadAlgebra.nonlinear,
      FreeSurfaceTriadAlgebra.phase,FreeSurfaceTriadAlgebra.wave,base,Fin.sum_univ_succ] <;> ring

theorem raw_vertical_mean (a : Coeff) (r : ℝ) : mean a r 2=(a 3)^2*f r*fp r := rfl

end
end Navier.Semantics.FreeSurfacePoloidalTriadConvection
