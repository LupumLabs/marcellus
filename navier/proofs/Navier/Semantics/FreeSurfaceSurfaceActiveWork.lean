import Navier.Semantics.FreeSurfaceSurfaceActiveMoments

/-! Independently prescribed Cartesian tractions and the physical normalized
gravity-capillary exchange. Shear is a surface work functional, not a kinetic
H functional. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveWork
open Set MeasureTheory FreeSurfaceSurfaceActiveAlgebra FreeSurfaceSurfaceActiveMoments
open FreeSurfaceTriadGreen
open FreeSurfacePoloidalTriadConvection (wave phase)
open FreeSurfacePoloidalTriadMoments (series horizontal_bilinear horizontal_sum)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

abbrev Shear := Fin 3 → ℝ
def traction (n : Height) (s : Shear) (x y : ℝ) : Vector :=
  ![-2*s 1*Real.sin (2*y)-2*s 2*Real.sin (x+2*y),
    s 0*Real.sin x+s 2*Real.sin (x+2*y),
    n 0*Real.cos x+n 1*Real.cos (2*y)]
def tractionSin (s : Shear) (m : Fin 7) : Vector :=
  ![![0,s 0,0],![-2*s 1,0,0],![-2*s 2,s 2,0],
    ![0,0,0],![0,0,0],![0,0,0],![0,0,0]] m
def tractionCos (n : Height) (m : Fin 7) : Vector :=
  ![![0,0,n 0],![0,0,n 1],![0,0,0],![0,0,0],![0,0,0],![0,0,0],![0,0,0]] m

theorem traction_series (n : Height) (s : Shear) (x y : ℝ) (i : Fin 3) :
    traction n s x y i=series (fun m => tractionCos n m i) (fun m => tractionSin s m i) (x,y) := by
  fin_cases i <;> simp [traction,tractionSin,tractionCos,series,wave,phase,Fin.sum_univ_succ]
  all_goals ring

@[fun_prop] theorem traction_continuous (n : Height) (s : Shear) (i : Fin 3) :
    Continuous (fun p : ℝ×ℝ => traction n s p.1 p.2 i) := by
  simp_rw [traction_series]
  unfold series phase
  fun_prop

def work (n : Height) (s : Shear) (b : Coeff) : ℝ :=
  s 0*b 0/2+2*s 1*b 1+5*s 2*b 2/2+n 0*b 4/2+n 1*b 5/2

theorem physical_traction_work (n : Height) (s : Shear) (b : Coeff) :
    horizontalIntegral (fun p => ∑ i,traction n s p.1 p.2 i*velocity b p.1 p.2 1 i)=work n s b := by
  rw [horizontal_sum (fun i p => traction n s p.1 p.2 i*velocity b p.1 p.2 1 i)
    (fun i => (traction_continuous n s i).mul
      ((velocity_continuous b i).comp (continuous_id.prodMk continuous_const)))]
  simp_rw [traction_series,velocity_series,horizontal_bilinear]
  simp [tractionSin,tractionCos,velocitySin,velocityCos,work,Fin.sum_univ_succ,
    FreeSurfacePoloidalTriadAlgebra.f,FreeSurfacePoloidalTriadAlgebra.fp]
  ring

def heightCos (z : Height) : Fin 7 → ℝ := ![z 0,z 1,0,0,0,0,0]
def heightGradientSin (z : Height) (j : Fin 2) : Fin 7 → ℝ :=
  if j=0 then ![-z 0,0,0,0,0,0,0] else ![0,-2*z 1,0,0,0,0,0]

theorem height_series (z : Height) (x y : ℝ) :
    height z x y=series (heightCos z) 0 (x,y) := by
  simp [height,heightCos,series,wave,phase,Fin.sum_univ_succ]

theorem heightGradient_series (z : Height) (x y : ℝ) (j : Fin 2) :
    heightGradient z x y j=series 0 (heightGradientSin z j) (x,y) := by
  fin_cases j <;> simp [heightGradient,heightGradientSin,series,wave,phase,Fin.sum_univ_succ]

def potential (z : Height) : ℝ := z 0^2/2+5*z 1^2/4

theorem physical_potential (z : Height) :
    (horizontalIntegral (fun p => height z p.1 p.2^2)+
      horizontalIntegral (fun p => ∑ j,heightGradient z p.1 p.2 j^2))/2=potential z := by
  rw [horizontal_sum (fun j p => heightGradient z p.1 p.2 j^2)
    (by intro j; simp_rw [heightGradient_series]; unfold series phase; fun_prop)]
  simp_rw [height_series,heightGradient_series,pow_two,horizontal_bilinear]
  simp [heightCos,heightGradientSin,potential,Fin.sum_univ_succ]
  ring

def heightLaplacian (z : Height) (x y : ℝ) : ℝ :=
  -z 0*Real.cos x-4*z 1*Real.cos (2*y)
def restoring (z : Height) (x y : ℝ) : ℝ :=
  2*z 0*Real.cos x+5*z 1*Real.cos (2*y)

theorem heightGradient_dx (z : Height) (x y : ℝ) :
    HasDerivAt (fun v => heightGradient z v y 0) (-z 0*Real.cos x) x := by
  change HasDerivAt (fun v : ℝ => -z 0*Real.sin v) (-z 0*Real.cos x) x
  exact (Real.hasDerivAt_sin x).const_mul (-z 0)

theorem heightGradient_dy (z : Height) (x y : ℝ) :
    HasDerivAt (fun v => heightGradient z x v 1) (-4*z 1*Real.cos (2*y)) y := by
  change HasDerivAt (fun v : ℝ => -2*z 1*Real.sin (2*v)) (-4*z 1*Real.cos (2*y)) y
  convert! (((Real.hasDerivAt_sin (2*y)).comp y
    ((hasDerivAt_id y).const_mul 2)).const_mul (-2*z 1)) using 1
  all_goals ring

theorem restoring_eq (z : Height) (x y : ℝ) :
    restoring z x y=height z x y-heightLaplacian z x y := by
  unfold restoring height heightLaplacian
  ring

def restoringWork (z : Height) (b : Coeff) : ℝ := z 0*b 4+5*z 1*b 5/2

theorem physical_restoring_work (z : Height) (b : Coeff) :
    horizontalIntegral (fun p => restoring z p.1 p.2*topNormal b p.1 p.2)=restoringWork z b := by
  have first (p : ℝ×ℝ) : restoring z p.1 p.2=series (heightCos ![2*z 0,5*z 1]) 0 p := by
    simp [restoring,heightCos,series,wave,phase,Fin.sum_univ_succ]
  have second (p : ℝ×ℝ) : topNormal b p.1 p.2=series (heightCos ![b 4,b 5]) 0 p := by
    simp [topNormal,heightCos,series,wave,phase,Fin.sum_univ_succ]
  simp_rw [first,second]
  rw [horizontal_bilinear]
  simp [heightCos,restoringWork,Fin.sum_univ_succ]
  ring

def loadApply (n : Height) (s : Shear) (i : Fin 6) : ℝ :=
  if i=0 then s 0/2 else if i=1 then 2*s 1 else if i=2 then 5*s 2/2 else
    if i=4 then n 0/2 else if i=5 then n 1/2 else 0
def restoringApply (z : Height) (i : Fin 6) : ℝ :=
  if i=4 then z 0 else if i=5 then 5*z 1/2 else 0
def stiffnessApply (a : Coeff) (i : Fin 6) : ℝ :=
  if i=0 then 2*a 0/3 else if i=1 then 14*a 1/3 else if i=2 then 20*a 2/3 else
    if i=3 then 449*a 3/210+33*a 4/20 else
    if i=4 then 33*a 3/20+163*a 4/30 else 127*a 5/30

theorem loadApply_represents (n : Height) (s : Shear) (b : Coeff) :
    (∑ i,loadApply n s i*b i)=work n s b := by
  simp [loadApply,work,Fin.sum_univ_succ]
  ring
theorem restoringApply_represents (z : Height) (b : Coeff) :
    (∑ i,restoringApply z i*b i)=restoringWork z b := by
  simp [restoringApply,restoringWork,Fin.sum_univ_succ]
  ring
theorem stiffnessApply_represents (a b : Coeff) :
    (∑ i,stiffnessApply a i*b i)=stiffness a b := by
  simp [stiffnessApply,stiffness,cross,Fin.sum_univ_succ]
  ring

def linearRhs (a : Coeff) (z n : Height) (s : Shear) (i : Fin 6) : ℝ :=
  loadApply n s i-stiffnessApply a i-restoringApply z i
def linearRate (a : Coeff) (z n : Height) (s : Shear) : Coeff :=
  massInverse (linearRhs a z n s)

theorem projected_linear_equation (a b : Coeff) (z n : Height) (s : Shear) :
    mass (linearRate a z n s) b+stiffness a b+restoringWork z b=work n s b := by
  unfold linearRate
  rw [←massApply_represents,massApply_inverse]
  unfold linearRhs
  simp only [sub_mul,Finset.sum_sub_distrib]
  rw [loadApply_represents,stiffnessApply_represents,restoringApply_represents]
  ring

theorem from_rest_rates (n : Height) (s : Shear) :
    linearRate 0 0 n s=fun i =>
      if i=0 then 3*s 0 else if i=1 then 3*s 1 else if i=2 then 3*s 2 else
        if i=3 then -210*n 0/317 else if i=4 then 225*n 0/317 else 15*n 1/8 := by
  funext i
  fin_cases i <;> norm_num [linearRate,linearRhs,loadApply,stiffnessApply,restoringApply,massInverse,Fin.ext_iff] <;> ring

end
end Navier.Semantics.FreeSurfaceSurfaceActiveWork
