import Navier.Semantics.TractionCapBoundary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Exact nonlinear three-mode candidate on the fixed SI slab. Here `r=z+1`
is physical translated depth in [0,1], both horizontal periods are2*pi, and
rho=mu=h=L0=1. No exact solution or physical startup is admitted by these
formulas. Six modes retain the whole convection, including generated modes.
-/
namespace Navier.Semantics.FreeSurfaceTriadAlgebra
open TractionCapBoundary
open scoped BigOperators RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

abbrev Coeff := Fin 3 → ℝ
abbrev Tensor := Fin 3 → Fin 3 → ℝ

def mass : Coeff := ![1/6,2/3,5/6]
def stiffness : Coeff := ![2/3,14/3,20/3]
def projectedConvection (a : Coeff) : Coeff := ![a 1*a 2/8,-a 0*a 2/2,3*a 0*a 1/8]
def rate (a : Coeff) : Coeff := ![-4*a 0-3*a 1*a 2/4,-7*a 1+3*a 0*a 2/4,-8*a 2-9*a 0*a 1/20]
def endpoint (a : Coeff) (dt : ℝ) : Coeff := a+dt • rate a
def coefficients (a : Coeff) (start t : ℝ) : Coeff := a+(t-start) • rate a

theorem euler_update (a : Coeff) (dt : ℝ) (positive : 0 < dt) (i : Fin 3) :
    mass i*((endpoint a dt i-a i)/dt)+stiffness i*a i+projectedConvection a i=0 := by
  fin_cases i <;> simp [mass,stiffness,endpoint,rate,projectedConvection] <;> field_simp <;> ring

theorem affine_endpoints (a : Coeff) (start dt : ℝ) :
    coefficients a start start = a ∧ coefficients a start (start+dt) = endpoint a dt := by
  simp [coefficients,endpoint]

theorem projected_energy_cancellation (a : Coeff) :
    ∑ i, a i*projectedConvection a i=0 := by
  simp [projectedConvection,Fin.sum_univ_succ]
  ring

def wave (m : Fin 6) : Fin 2 → ℤ :=
  ![![1,0],![0,2],![1,2],![1,-2],![2,2],![1,4]] m

def phase (m : Fin 6) (x y : ℝ) : ℝ := (wave m 0:ℝ)*x+(wave m 1:ℝ)*y

def amplitude (a : Coeff) (m : Fin 6) : Fin 3 → ℝ :=
  ![![0,a 0,0],![-2*a 1,0,0],![-2*a 2,a 2,0],![0,0,0],![0,0,0],![0,0,0]] m

/-- Twice the exact convection amplitude, before multiplying by r^2/2. -/
def nonlinear (a : Coeff) (m : Fin 6) : Fin 3 → ℝ :=
  ![![-8*a 1*a 2,2*a 1*a 2,0],![4*a 0*a 2,-4*a 0*a 2,0],
    ![-4*a 0*a 1,-2*a 0*a 1,0],![-4*a 0*a 1,2*a 0*a 1,0],
    ![-4*a 0*a 2,0,0],![0,-2*a 1*a 2,0]] m

def velocity (a : Coeff) (x y r : ℝ) (i : Fin 3) : ℝ :=
  r*∑ m, amplitude a m i*Real.sin (phase m x y)

def horizontalWave (m : Fin 6) (j : Fin 3) : ℝ :=
  if j=0 then (wave m 0:ℝ) else (wave m 1:ℝ)

def velocityGradient (a : Coeff) (x y r : ℝ) (i j : Fin 3) : ℝ :=
  if j=2 then ∑ m, amplitude a m i*Real.sin (phase m x y)
  else r*∑ m, amplitude a m i*horizontalWave m j*Real.cos (phase m x y)

def convection (a : Coeff) (x y r : ℝ) (i : Fin 3) : ℝ :=
  ∑ j, velocity a x y r j*velocityGradient a x y r i j

def fullConvection (a : Coeff) (x y r : ℝ) (i : Fin 3) : ℝ :=
  r^2/2*∑ m, nonlinear a m i*Real.sin (phase m x y)

theorem vertical_velocity_zero (a : Coeff) (x y r : ℝ) : velocity a x y r 2=0 := by
  simp [velocity,amplitude,Fin.sum_univ_succ]

theorem bottom_zero (a : Coeff) (x y : ℝ) (i : Fin 3) : velocity a x y 0 i=0 := by
  simp [velocity]

theorem amplitude_solenoidal (a : Coeff) (m : Fin 6) :
    ∑ j : Fin 2, (wave m j:ℝ)*amplitude a m ⟨j.val,by omega⟩=0 := by
  fin_cases m <;> simp [wave,amplitude,Fin.sum_univ_succ]

theorem divergence_zero (a : Coeff) (x y r : ℝ) : ∑ i, velocityGradient a x y r i i=0 := by
  simp [velocityGradient,horizontalWave,amplitude,wave,phase,Fin.sum_univ_succ]
  ring

private theorem two_sin_cos (x y : ℝ) :
    2*Real.sin x*Real.cos y=Real.sin (x+y)+Real.sin (x-y) := by
  rw [Real.sin_add,Real.sin_sub]
  ring

private theorem product_identities (x y : ℝ) :
    (Real.sin (2*y)*Real.cos (x+2*y)-Real.sin (x+2*y)*Real.cos (2*y) = -Real.sin x) ∧
    (2*Real.sin x*Real.cos (2*y)=Real.sin (x+2*y)+Real.sin (x-2*y)) ∧
    (2*Real.sin x*Real.cos (x+2*y)=Real.sin (2*x+2*y)-Real.sin (2*y)) ∧
    (2*Real.sin (2*y)*Real.cos x=Real.sin (x+2*y)-Real.sin (x-2*y)) ∧
    (2*Real.sin (x+2*y)*Real.cos x=Real.sin (2*x+2*y)+Real.sin (2*y)) ∧
    (2*Real.sin (2*y)*Real.cos (x+2*y)=Real.sin (x+4*y)-Real.sin x) := by
  constructor
  · rw [mul_comm (Real.sin (x+2*y)) (Real.cos (2*y)),← Real.sin_sub,show 2*y-(x+2*y)=-x by ring,Real.sin_neg]
  constructor
  · exact two_sin_cos x (2*y)
  constructor
  · have h := two_sin_cos x (x+2*y)
    rw [show x+(x+2*y)=2*x+2*y by ring,show x-(x+2*y)=-(2*y) by ring,Real.sin_neg] at h
    simpa only [sub_eq_add_neg] using h
  constructor
  · have h := two_sin_cos (2*y) x
    rw [show 2*y+x=x+2*y by ring,show 2*y-x=-(x-2*y) by ring,Real.sin_neg] at h
    simpa only [sub_eq_add_neg] using h
  constructor
  · have h := two_sin_cos (x+2*y) x
    simpa only [show x+2*y+x=2*x+2*y by ring,show x+2*y-x=2*y by ring] using h
  · have h := two_sin_cos (2*y) (x+2*y)
    rw [show 2*y+(x+2*y)=x+4*y by ring,show 2*y-(x+2*y)=-x by ring,Real.sin_neg] at h
    simpa only [sub_eq_add_neg] using h

/-- Raw products include both C² terms, which cancel exactly. No tolerance or
projection discards them; all remaining generated waves are retained. -/
theorem full_convection_eq (a : Coeff) (x y r : ℝ) (i : Fin 3) :
    convection a x y r i=fullConvection a x y r i := by
  obtain ⟨p0,p1,p2,p3,p4,p5⟩ := product_identities x y
  simp only [sub_eq_add_neg] at p0 p1 p2 p3 p4 p5
  fin_cases i
  · simp [convection,velocity,velocityGradient,horizontalWave,fullConvection,amplitude,nonlinear,
      wave,phase,Fin.sum_univ_succ]
    linear_combination 4*r^2*a 1*a 2*p0-2*r^2*a 0*a 1*p1-2*r^2*a 0*a 2*p2
  · simp [convection,velocity,velocityGradient,horizontalWave,fullConvection,amplitude,nonlinear,
      wave,phase,Fin.sum_univ_succ]
    linear_combination -r^2*a 0*a 1*p3-r^2*a 0*a 2*p4+r^2*a 0*a 2*p2-r^2*a 1*a 2*p5
  · simp [convection,velocity,velocityGradient,horizontalWave,fullConvection,amplitude,nonlinear,
      wave,phase,Fin.sum_univ_succ]

def primitiveOne (r : ℝ) : ℝ := (1-r^2)/2
def primitiveTwo (r : ℝ) : ℝ := (1-r^3)/3
def primitiveThree (r : ℝ) : ℝ := (3-4*r+r^4)/12

def acceleration (a b : Coeff) (x y r : ℝ) (i : Fin 3) : ℝ :=
  velocity b x y r i+fullConvection a x y r i

def stress (a b : Coeff) (x y r : ℝ) (i j : Fin 3) : ℝ :=
  if i=2 ∧ j=2 then
    ∑ m, ((wave m 0:ℝ)*nonlinear a m 0+(wave m 1:ℝ)*nonlinear a m 1)/2*
      primitiveThree r*Real.cos (phase m x y)
  else if j=2 then
    ∑ m, (amplitude b m i*primitiveOne r+nonlinear a m i/2*primitiveTwo r)*Real.sin (phase m x y)
  else if i=2 then
    ∑ m, (amplitude b m j*primitiveOne r+nonlinear a m j/2*primitiveTwo r)*Real.sin (phase m x y)
  else 0

def completeTensor (a b : Coeff) (x y r : ℝ) (i j : Fin 3) : ℝ :=
  velocityGradient a x y r i j+velocityGradient a x y r j i+stress a b x y r i j

theorem stress_symmetric (a b : Coeff) (x y r : ℝ) (i j : Fin 3) :
    stress a b x y r i j=stress a b x y r j i := by
  by_cases hi : i=2 <;> by_cases hj : j=2 <;> simp [stress,hi,hj]

theorem stress_top_zero (a b : Coeff) (x y : ℝ) (i : Fin 3) : stress a b x y 1 i 2=0 := by
  norm_num [stress,primitiveOne,primitiveTwo,primitiveThree]

theorem phase_dx (m : Fin 6) (x y : ℝ) :
    HasDerivAt (fun v => phase m v y) (wave m 0:ℝ) x := by
  simpa [phase] using ((hasDerivAt_id x).const_mul (wave m 0:ℝ)).add_const ((wave m 1:ℝ)*y)

theorem phase_dy (m : Fin 6) (x y : ℝ) :
    HasDerivAt (fun v => phase m x v) (wave m 1:ℝ) y := by
  simpa [phase] using ((hasDerivAt_id y).const_mul (wave m 1:ℝ)).const_add ((wave m 0:ℝ)*x)

theorem sine_series_dx (c : Fin 6 → ℝ) (x y : ℝ) :
    HasDerivAt (fun v => ∑ m, c m*Real.sin (phase m v y))
      (∑ m, c m*(wave m 0:ℝ)*Real.cos (phase m x y)) x := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun m _hm => ((phase_dx m x y).sin.const_mul (c m)))
  simpa [mul_comm,mul_left_comm,mul_assoc] using h

theorem sine_series_dy (c : Fin 6 → ℝ) (x y : ℝ) :
    HasDerivAt (fun v => ∑ m, c m*Real.sin (phase m x v))
      (∑ m, c m*(wave m 1:ℝ)*Real.cos (phase m x y)) y := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun m _hm => ((phase_dy m x y).sin.const_mul (c m)))
  simpa [mul_comm,mul_left_comm,mul_assoc] using h

theorem cosine_series_dx (c : Fin 6 → ℝ) (x y : ℝ) :
    HasDerivAt (fun v => ∑ m, c m*Real.cos (phase m v y))
      (-∑ m, c m*(wave m 0:ℝ)*Real.sin (phase m x y)) x := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun m _hm => ((phase_dx m x y).cos.const_mul (c m)))
  simpa [mul_comm,mul_left_comm,mul_assoc] using h

theorem cosine_series_dy (c : Fin 6 → ℝ) (x y : ℝ) :
    HasDerivAt (fun v => ∑ m, c m*Real.cos (phase m x v))
      (-∑ m, c m*(wave m 1:ℝ)*Real.sin (phase m x y)) y := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun m _hm => ((phase_dy m x y).cos.const_mul (c m)))
  simpa [mul_comm,mul_left_comm,mul_assoc] using h

theorem velocity_dx (a : Coeff) (x y r : ℝ) (i : Fin 3) :
    HasDerivAt (fun v => velocity a v y r i) (velocityGradient a x y r i 0) x := by
  simpa [velocity,velocityGradient,horizontalWave,horizontalWave] using (sine_series_dx (fun m => amplitude a m i) x y).const_mul r

theorem velocity_dy (a : Coeff) (x y r : ℝ) (i : Fin 3) :
    HasDerivAt (fun v => velocity a x v r i) (velocityGradient a x y r i 1) y := by
  simpa [velocity,velocityGradient,horizontalWave] using (sine_series_dy (fun m => amplitude a m i) x y).const_mul r

theorem velocity_dr (a : Coeff) (x y r : ℝ) (i : Fin 3) :
    HasDerivAt (fun v => velocity a x y v i) (velocityGradient a x y r i 2) r := by
  simpa [velocity,velocityGradient,horizontalWave] using (hasDerivAt_id r).mul_const (∑ m,amplitude a m i*Real.sin (phase m x y))

/-- Regression for the exact derivative factor that controls raw C² cancellation. -/
theorem third_phase_y_factor_two (x y : ℝ) :
    HasDerivAt (fun v => Real.sin (phase 2 x v)) (2*Real.cos (x+2*y)) y := by
  simpa [phase,wave,mul_comm] using (phase_dy 2 x y).sin

theorem single_third_mode_self_convection_zero (c x y r : ℝ) (i : Fin 3) :
    convection ![0,0,c] x y r i=0 := by
  rw [full_convection_eq]
  fin_cases i <;> simp [fullConvection,nonlinear,Fin.sum_univ_succ]

theorem primitiveOne_derivative (r : ℝ) : HasDerivAt primitiveOne (-r) r := by
  have h := ((hasDerivAt_id r).pow 2).const_sub 1 |>.div_const 2
  convert! h using 1
  norm_num
  ring

theorem primitiveTwo_derivative (r : ℝ) : HasDerivAt primitiveTwo (-(r^2)) r := by
  have h := ((hasDerivAt_id r).pow 3).const_sub 1 |>.div_const 3
  convert! h using 1
  norm_num
  ring

theorem primitiveThree_derivative (r : ℝ) : HasDerivAt primitiveThree (-primitiveTwo r) r := by
  have h := ((hasDerivAt_const r (3:ℝ)).sub ((hasDerivAt_id r).const_mul 4)).add
    ((hasDerivAt_id r).pow 4) |>.div_const 12
  convert! h using 1
  simp only [primitiveTwo,id_eq]
  ring

def stressDerivative (a b : Coeff) (x y r : ℝ) (i j k : Fin 3) : ℝ :=
  if k=2 then
    if i=2 ∧ j=2 then
      -∑ m, ((wave m 0:ℝ)*nonlinear a m 0+(wave m 1:ℝ)*nonlinear a m 1)/2*
        primitiveTwo r*Real.cos (phase m x y)
    else if j=2 then -acceleration a b x y r i
    else if i=2 then -acceleration a b x y r j
    else 0
  else if i=2 ∧ j=2 then
    -∑ m, ((wave m 0:ℝ)*nonlinear a m 0+(wave m 1:ℝ)*nonlinear a m 1)/2*
      primitiveThree r*horizontalWave m k*Real.sin (phase m x y)
  else if j=2 then
    ∑ m, (amplitude b m i*primitiveOne r+nonlinear a m i/2*primitiveTwo r)*
      horizontalWave m k*Real.cos (phase m x y)
  else if i=2 then
    ∑ m, (amplitude b m j*primitiveOne r+nonlinear a m j/2*primitiveTwo r)*
      horizontalWave m k*Real.cos (phase m x y)
  else 0

theorem stress_divergence (a b : Coeff) (x y r : ℝ) (i : Fin 3) :
    ∑ j, stressDerivative a b x y r i j j = -acceleration a b x y r i := by
  fin_cases i
  · simp [stressDerivative,Fin.sum_univ_succ]
  · simp [stressDerivative,Fin.sum_univ_succ]
  · simp [stressDerivative,horizontalWave,acceleration,velocity,fullConvection,amplitude,nonlinear,
      wave,phase,Fin.sum_univ_succ]
    ring

private theorem off_diagonal_dr (q d : Fin 6 → ℝ) (x y r : ℝ) :
    HasDerivAt (fun v => ∑ m, (q m*primitiveOne v+d m/2*primitiveTwo v)*Real.sin (phase m x y))
      (-(r*∑ m,q m*Real.sin (phase m x y))-
        r^2/2*∑ m,d m*Real.sin (phase m x y)) r := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun m _hm =>
    (((primitiveOne_derivative r).const_mul (q m)).add
      ((primitiveTwo_derivative r).const_mul (d m/2))).mul_const (Real.sin (phase m x y)))
  convert! h using 1
  simp only [mul_neg,Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _hm
  ring

theorem stress_dx (a b : Coeff) (x y r : ℝ) (i j : Fin 3) :
    HasDerivAt (fun v => stress a b v y r i j) (stressDerivative a b x y r i j 0) x := by
  by_cases hi : i=2 <;> by_cases hj : j=2
  · simpa [stress,stressDerivative,hi,hj,horizontalWave] using
      cosine_series_dx (fun m => ((wave m 0:ℝ)*nonlinear a m 0+(wave m 1:ℝ)*nonlinear a m 1)/2*primitiveThree r) x y
  · simpa [stress,stressDerivative,hi,hj,horizontalWave] using
      sine_series_dx (fun m => amplitude b m j*primitiveOne r+nonlinear a m j/2*primitiveTwo r) x y
  · simpa [stress,stressDerivative,hi,hj,horizontalWave] using
      sine_series_dx (fun m => amplitude b m i*primitiveOne r+nonlinear a m i/2*primitiveTwo r) x y
  · simpa [stress,stressDerivative,hi,hj] using hasDerivAt_const x (0:ℝ)

theorem stress_dy (a b : Coeff) (x y r : ℝ) (i j : Fin 3) :
    HasDerivAt (fun v => stress a b x v r i j) (stressDerivative a b x y r i j 1) y := by
  by_cases hi : i=2 <;> by_cases hj : j=2
  · simpa [stress,stressDerivative,hi,hj,horizontalWave] using
      cosine_series_dy (fun m => ((wave m 0:ℝ)*nonlinear a m 0+(wave m 1:ℝ)*nonlinear a m 1)/2*primitiveThree r) x y
  · simpa [stress,stressDerivative,hi,hj,horizontalWave] using
      sine_series_dy (fun m => amplitude b m j*primitiveOne r+nonlinear a m j/2*primitiveTwo r) x y
  · simpa [stress,stressDerivative,hi,hj,horizontalWave] using
      sine_series_dy (fun m => amplitude b m i*primitiveOne r+nonlinear a m i/2*primitiveTwo r) x y
  · simpa [stress,stressDerivative,hi,hj] using hasDerivAt_const y (0:ℝ)

theorem stress_dr (a b : Coeff) (x y r : ℝ) (i j : Fin 3) :
    HasDerivAt (fun v => stress a b x y v i j) (stressDerivative a b x y r i j 2) r := by
  by_cases hi : i=2 <;> by_cases hj : j=2
  · have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun m _hm =>
      ((primitiveThree_derivative r).const_mul
        (((wave m 0:ℝ)*nonlinear a m 0+(wave m 1:ℝ)*nonlinear a m 1)/2)).mul_const
          (Real.cos (phase m x y)))
    simpa [stress,stressDerivative,hi,hj,mul_neg,Finset.sum_neg_distrib] using h
  · simpa [stress,stressDerivative,hi,hj,acceleration,velocity,fullConvection,neg_add,sub_eq_add_neg,add_comm]
      using off_diagonal_dr (fun m => amplitude b m j) (fun m => nonlinear a m j) x y r
  · simpa [stress,stressDerivative,hi,hj,acceleration,velocity,fullConvection,neg_add,sub_eq_add_neg,add_comm]
      using off_diagonal_dr (fun m => amplitude b m i) (fun m => nonlinear a m i) x y r
  · simpa [stress,stressDerivative,hi,hj] using hasDerivAt_const r (0:ℝ)

theorem amplitude_affine (a : Coeff) (start t : ℝ) (m : Fin 6) (i : Fin 3) :
    amplitude (coefficients a start t) m i = amplitude a m i+(t-start)*amplitude (rate a) m i := by
  fin_cases m <;> fin_cases i <;> simp [amplitude,coefficients] <;> ring

theorem velocity_affine_time (a : Coeff) (start t x y r : ℝ) (i : Fin 3) :
    velocity (coefficients a start t) x y r i = velocity a x y r i+
      (t-start)*velocity (rate a) x y r i := by
  unfold velocity
  simp only [amplitude_affine,add_mul,Finset.sum_add_distrib]
  simp_rw [mul_assoc,← Finset.mul_sum]
  ring

theorem velocity_dt (a : Coeff) (start t x y r : ℝ) (i : Fin 3) :
    HasDerivAt (fun s => velocity (coefficients a start s) x y r i)
      (velocity (rate a) x y r i) t := by
  have h := ((hasDerivAt_id t).sub_const start).mul_const (velocity (rate a) x y r i)
    |>.const_add (velocity a x y r i)
  convert! h using 1
  · funext s
    exact velocity_affine_time a start s x y r i
  · simp

end
end Navier.Semantics.FreeSurfaceTriadAlgebra
