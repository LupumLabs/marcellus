import Navier.Semantics.FreeSurfacePoloidalTriadAlgebra

/-! Two nonparallel surface-active modes on the unchanged normalized reference
slab. Embedding old coefficients is geometric and does not embed old dynamics. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

abbrev Coeff := Fin 6 → ℝ
abbrev Height := Fin 2 → ℝ
abbrev Vector := Fin 3 → ℝ
abbrev Tensor := Fin 3 → Fin 3 → ℝ

def interior (a : Coeff) : FreeSurfacePoloidalTriadAlgebra.Coeff :=
  ![a 0,a 1,a 2,a 3]

def first (x _y r : ℝ) : Vector := ![-2*r*Real.sin x,0,r^2*Real.cos x]
def second (_x y r : ℝ) : Vector := ![0,-r*Real.sin (2*y),r^2*Real.cos (2*y)]
def firstGradient (x _y r : ℝ) : Tensor :=
  ![![-2*r*Real.cos x,0,-2*Real.sin x],![0,0,0],
    ![-r^2*Real.sin x,0,2*r*Real.cos x]]
def secondGradient (_x y r : ℝ) : Tensor :=
  ![![0,0,0],![0,-2*r*Real.cos (2*y),-Real.sin (2*y)],
    ![0,-2*r^2*Real.sin (2*y),2*r*Real.cos (2*y)]]

def velocity (a : Coeff) (x y r : ℝ) (i : Fin 3) : ℝ :=
  FreeSurfacePoloidalTriadAlgebra.velocity (interior a) x y r i+
    a 4*first x y r i+a 5*second x y r i
def velocityGradient (a : Coeff) (x y r : ℝ) (i j : Fin 3) : ℝ :=
  FreeSurfacePoloidalTriadAlgebra.velocityGradient (interior a) x y r i j+
    a 4*firstGradient x y r i j+a 5*secondGradient x y r i j
def convection (a : Coeff) (x y r : ℝ) (i : Fin 3) : ℝ :=
  ∑ j,velocity a x y r j*velocityGradient a x y r i j
def strain (a : Coeff) (x y r : ℝ) (i j : Fin 3) : ℝ :=
  (velocityGradient a x y r i j+velocityGradient a x y r j i)/2

theorem first_dx (x y r : ℝ) (i : Fin 3) :
    HasDerivAt (fun v => first v y r i) (firstGradient x y r i 0) x := by
  fin_cases i
  · change HasDerivAt (fun v : ℝ => -2*r*Real.sin v) (-2*r*Real.cos x) x
    exact (Real.hasDerivAt_sin x).const_mul (-2*r)
  · exact hasDerivAt_const x 0
  · change HasDerivAt (fun v : ℝ => r^2*Real.cos v) (-r^2*Real.sin x) x
    convert! (Real.hasDerivAt_cos x).const_mul (r^2) using 1
    all_goals ring

theorem first_dy (x y r : ℝ) (i : Fin 3) :
    HasDerivAt (fun v => first x v r i) (firstGradient x y r i 1) y := by
  fin_cases i <;> exact hasDerivAt_const y _

theorem first_dr (x y r : ℝ) (i : Fin 3) :
    HasDerivAt (fun v => first x y v i) (firstGradient x y r i 2) r := by
  fin_cases i
  · change HasDerivAt (fun v : ℝ => -2*v*Real.sin x) (-2*Real.sin x) r
    convert! ((hasDerivAt_id r).const_mul (-2)).mul_const (Real.sin x) using 1
    all_goals ring
  · exact hasDerivAt_const r 0
  · change HasDerivAt (fun v : ℝ => v^2*Real.cos x) (2*r*Real.cos x) r
    convert! ((hasDerivAt_id r).pow 2).mul_const (Real.cos x) using 1
    simp only [id_eq]
    ring

theorem second_dx (x y r : ℝ) (i : Fin 3) :
    HasDerivAt (fun v => second v y r i) (secondGradient x y r i 0) x := by
  fin_cases i <;> exact hasDerivAt_const x _

theorem second_dy (x y r : ℝ) (i : Fin 3) :
    HasDerivAt (fun v => second x v r i) (secondGradient x y r i 1) y := by
  fin_cases i
  · exact hasDerivAt_const y 0
  · change HasDerivAt (fun v : ℝ => -r*Real.sin (2*v)) (-2*r*Real.cos (2*y)) y
    convert! (((Real.hasDerivAt_sin (2*y)).comp y ((hasDerivAt_id y).const_mul 2)).const_mul (-r)) using 1
    all_goals ring
  · change HasDerivAt (fun v : ℝ => r^2*Real.cos (2*v)) (-2*r^2*Real.sin (2*y)) y
    convert! (((Real.hasDerivAt_cos (2*y)).comp y ((hasDerivAt_id y).const_mul 2)).const_mul (r^2)) using 1
    all_goals ring

theorem second_dr (x y r : ℝ) (i : Fin 3) :
    HasDerivAt (fun v => second x y v i) (secondGradient x y r i 2) r := by
  fin_cases i
  · exact hasDerivAt_const r 0
  · change HasDerivAt (fun v : ℝ => -v*Real.sin (2*y)) (-Real.sin (2*y)) r
    convert! (hasDerivAt_id r).neg.mul_const (Real.sin (2*y)) using 1
    all_goals ring
  · change HasDerivAt (fun v : ℝ => v^2*Real.cos (2*y)) (2*r*Real.cos (2*y)) r
    convert! ((hasDerivAt_id r).pow 2).mul_const (Real.cos (2*y)) using 1
    simp only [id_eq]
    ring

theorem velocity_dx (a : Coeff) (x y r : ℝ) (i : Fin 3) :
    HasDerivAt (fun v => velocity a v y r i) (velocityGradient a x y r i 0) x :=
  ((FreeSurfacePoloidalTriadAlgebra.velocity_dx (interior a) x y r i).add
    ((first_dx x y r i).const_mul (a 4))).add ((second_dx x y r i).const_mul (a 5))

theorem velocity_dy (a : Coeff) (x y r : ℝ) (i : Fin 3) :
    HasDerivAt (fun v => velocity a x v r i) (velocityGradient a x y r i 1) y :=
  ((FreeSurfacePoloidalTriadAlgebra.velocity_dy (interior a) x y r i).add
    ((first_dy x y r i).const_mul (a 4))).add ((second_dy x y r i).const_mul (a 5))

theorem velocity_dr (a : Coeff) (x y r : ℝ) (i : Fin 3) :
    HasDerivAt (fun v => velocity a x y v i) (velocityGradient a x y r i 2) r :=
  ((FreeSurfacePoloidalTriadAlgebra.velocity_dr (interior a) x y r i).add
    ((first_dr x y r i).const_mul (a 4))).add ((second_dr x y r i).const_mul (a 5))

theorem divergence_zero (a : Coeff) (x y r : ℝ) : ∑ i,velocityGradient a x y r i i=0 := by
  have old := FreeSurfacePoloidalTriadAlgebra.divergence_zero (interior a) x y r
  simp only [Fin.sum_univ_three] at old ⊢
  simp [velocityGradient,firstGradient,secondGradient] at ⊢
  linarith

theorem bottom_zero (a : Coeff) (x y : ℝ) (i : Fin 3) : velocity a x y 0 i=0 := by
  fin_cases i <;> simp [velocity,FreeSurfacePoloidalTriadAlgebra.bottom_zero,first,second]

theorem vertical_velocity (a : Coeff) (x y r : ℝ) :
    velocity a x y r 2=(-a 3*FreeSurfacePoloidalTriadAlgebra.f r+a 4*r^2)*Real.cos x+
      a 5*r^2*Real.cos (2*y) := by
  simp [velocity,FreeSurfacePoloidalTriadAlgebra.vertical_velocity,interior,first,second]
  ring

def topNormal (a : Coeff) (x y : ℝ) : ℝ := a 4*Real.cos x+a 5*Real.cos (2*y)

theorem top_normal (a : Coeff) (x y : ℝ) : velocity a x y 1 2=topNormal a x y := by
  simp [vertical_velocity,FreeSurfacePoloidalTriadAlgebra.f,topNormal]

def height (z : Height) (x y : ℝ) : ℝ := z 0*Real.cos x+z 1*Real.cos (2*y)
def heightGradient (z : Height) (x y : ℝ) : Fin 2 → ℝ :=
  ![-z 0*Real.sin x,-2*z 1*Real.sin (2*y)]

theorem height_dx (z : Height) (x y : ℝ) :
    HasDerivAt (fun v => height z v y) (heightGradient z x y 0) x := by
  change HasDerivAt (fun v : ℝ => z 0*Real.cos v+z 1*Real.cos (2*y)) (-z 0*Real.sin x) x
  convert! ((Real.hasDerivAt_cos x).const_mul (z 0)).add_const (z 1*Real.cos (2*y)) using 1
  all_goals ring

theorem height_dy (z : Height) (x y : ℝ) :
    HasDerivAt (fun v => height z x v) (heightGradient z x y 1) y := by
  change HasDerivAt (fun v : ℝ => z 0*Real.cos x+z 1*Real.cos (2*v)) (-2*z 1*Real.sin (2*y)) y
  convert! (((Real.hasDerivAt_cos (2*y)).comp y ((hasDerivAt_id y).const_mul 2)).const_mul (z 1)).const_add (z 0*Real.cos x) using 1
  all_goals ring

/-- Actual graph evaluation of the polynomial Cartesian extension. This is a
diagnostic, not a Piola-transferred or admitted moving-domain solution. -/
def movingGraphDefect (a : Coeff) (z : Height) (x y : ℝ) : ℝ :=
  topNormal a x y-(velocity a x y (1+height z x y) 2-
    ∑ j : Fin 2,velocity a x y (1+height z x y) j.castSucc*heightGradient z x y j)

theorem movingGraphDefect_origin (a : Coeff) (z : Height) :
    movingGraphDefect a z 0 0=a 4+a 5+
      a 3*FreeSurfacePoloidalTriadAlgebra.f (1+z 0+z 1)-
      (a 4+a 5)*(1+z 0+z 1)^2 := by
  simp [movingGraphDefect,topNormal,height,heightGradient,vertical_velocity,Fin.sum_univ_succ]
  ring

def mixed : Coeff := fun _ => 1
def raised : Height := ![1/10,1/10]

theorem raised_height_origin : height raised 0 0=1/5 := by norm_num [height,raised]
theorem raised_graph_defect : movingGraphDefect mixed raised 0 0= -146/125 := by
  rw [movingGraphDefect_origin]
  norm_num [mixed,raised,FreeSurfacePoloidalTriadAlgebra.f]

theorem two_direction_height :
    heightGradient raised (Real.pi/2) (Real.pi/4)=![-1/10,-1/5] := by
  unfold heightGradient
  rw [show 2*(Real.pi/4)=Real.pi/2 by ring]
  norm_num [raised]

end
end Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra
