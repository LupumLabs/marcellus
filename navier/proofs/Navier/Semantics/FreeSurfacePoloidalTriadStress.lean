import Navier.Semantics.FreeSurfacePoloidalTriadDiscriminator
import Navier.Semantics.FreeSurfaceWeakStressGreen

/-! Explicit symmetric stress for the complete four-amplitude acceleration.
Seven nonzero waves and the raw vertical mean remain in its divergence.
Only the auxiliary stress has zero top traction. -/
namespace Navier.Semantics.FreeSurfacePoloidalTriadStress
open Set MeasureTheory FreeSurfacePoloidalTriadAlgebra FreeSurfacePoloidalTriadConvection
open FreeSurfacePoloidalTriadMoments FreeSurfacePoloidalTriadWeak
open FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure FreeSurfaceWeakPeriodic
open FreeSurfacePoloidalTriadDiscriminator
open scoped BigOperators Topology ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

abbrev Profile := Fin 5 → ℝ
abbrev Mode := Option (Fin 7)

def evaluate (p : Profile) (r : ℝ) : ℝ := ∑ n,p n*r^n.val
def first (n : ℕ) (r : ℝ) : ℝ := (1-r^(n+1))/(n+1:ℝ)
def second (n : ℕ) (r : ℝ) : ℝ :=
  ((n+1:ℝ)-(n+2:ℝ)*r+r^(n+2))/((n+1:ℝ)*(n+2:ℝ))
def primitive (p : Profile) (r : ℝ) : ℝ := ∑ n,p n*first n.val r
def doublePrimitive (p : Profile) (r : ℝ) : ℝ := ∑ n,p n*second n.val r

theorem first_derivative (n : ℕ) (r : ℝ) : HasDerivAt (first n) (-(r^n)) r := by
  have nonzero : (n+1:ℝ)≠0 := by positivity
  convert! ((hasDerivAt_const r (1:ℝ)).sub ((hasDerivAt_id r).pow (n+1))).div_const (n+1:ℝ) using 1
  simp only [id_eq,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_one,zero_sub]
  field_simp

theorem second_derivative (n : ℕ) (r : ℝ) : HasDerivAt (second n) (-first n r) r := by
  have firstNonzero : (n+1:ℝ)≠0 := by positivity
  have secondNonzero : (n+2:ℝ)≠0 := by positivity
  convert! (((hasDerivAt_const r (n+1:ℝ)).sub ((hasDerivAt_id r).const_mul (n+2:ℝ))).add
    ((hasDerivAt_id r).pow (n+2))).div_const ((n+1:ℝ)*(n+2:ℝ)) using 1
  simp only [id_eq,show n+2-1=n+1 by omega,Nat.cast_add,mul_one,zero_sub]
  unfold first
  field_simp
  ring

theorem primitive_derivative (p : Profile) (r : ℝ) :
    HasDerivAt (primitive p) (-evaluate p r) r := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun n _ => (first_derivative n.val r).const_mul (p n))
  convert! h using 1
  simp [evaluate,mul_neg,Finset.sum_neg_distrib]

theorem doublePrimitive_derivative (p : Profile) (r : ℝ) :
    HasDerivAt (doublePrimitive p) (-primitive p r) r := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun n _ => (second_derivative n.val r).const_mul (p n))
  convert! h using 1
  simp [primitive,mul_neg,Finset.sum_neg_distrib]

theorem primitive_top (p : Profile) : primitive p 1=0 := by simp [primitive,first]
theorem doublePrimitive_top (p : Profile) : doublePrimitive p 1=0 := by
  have h (n : Fin 5) : second n.val 1=0 := by unfold second; ring_nf
  simp [doublePrimitive,h]

theorem primitive_smooth (p : Profile) : ContDiff ℝ ∞ (primitive p) := by
  unfold primitive first
  fun_prop
theorem doublePrimitive_smooth (p : Profile) : ContDiff ℝ ∞ (doublePrimitive p) := by
  unfold doublePrimitive second
  fun_prop

/-- Monomial coefficients of the horizontal sine acceleration, including its
actual temporal velocity. The vertical sine component is zero. -/
def horizontalCoefficients (a b : Coeff) (m : Fin 7) (i : Fin 3) : Profile :=
  ![![![0,2*b 3,-3*b 3-4*a 1*a 2,0,0],![0,b 0,a 1*a 2,0,0],0],
    ![![0,-2*b 1,2*a 0*a 2+a 2*a 3,-a 2*a 3,0],
      ![0,0,-2*a 0*a 2-3*a 2*a 3/2,2*a 2*a 3,0],0],
    ![![0,-2*b 2,-2*a 0*a 1-a 1*a 3,2*a 1*a 3,0],![0,b 2,-a 0*a 1,0,0],0],
    ![![0,0,-2*a 0*a 1+a 1*a 3,-2*a 1*a 3,0],![0,0,a 0*a 1,0,0],0],
    ![![0,0,-2*a 0*a 2-3*a 2*a 3,5*a 2*a 3,0],![0,0,a 2*a 3/2,-a 2*a 3,0],0],
    ![0,![0,0,-a 1*a 2,0,0],0],
    ![![0,0,(a 3)^2,-2*(a 3)^2,3*(a 3)^2/2],![0,0,a 0*a 3/2,-a 0*a 3,0],0]] m i

/-- Monomial coefficients of the complete nonzero-wave vertical cosine
acceleration. The mean is separate and retained. -/
def verticalCoefficients (a b : Coeff) (m : Fin 7) : Profile :=
  ![![0,0,-b 3,b 3,0],![0,0,0,-a 2*a 3,a 2*a 3],
    ![0,0,0,a 1*a 3,-a 1*a 3],![0,0,0,-a 1*a 3,a 1*a 3],
    ![0,0,0,a 2*a 3,-a 2*a 3],0,0] m

@[simp] theorem horizontalCoefficients_vertical_zero (a b : Coeff) (m : Fin 7) :
    horizontalCoefficients a b m 2=0 := by fin_cases m <;> rfl
@[simp] theorem evaluate_zero (r : ℝ) : evaluate 0 r=0 := by simp [evaluate]

theorem horizontal_evaluation (a b : Coeff) (m : Fin 7) (i : Fin 3) (r : ℝ) :
    evaluate (horizontalCoefficients a b m i) r=velocitySin b r m i+sine a r m i := by
  fin_cases m <;> fin_cases i <;>
    simp [evaluate,horizontalCoefficients,velocitySin,sine,f,fp,fpp,Fin.sum_univ_succ] <;> ring

theorem vertical_evaluation (a b : Coeff) (m : Fin 7) (i : Fin 3) (r : ℝ) :
    velocityCos b r m i+cosine a r m i=
      if i=2 then evaluate (verticalCoefficients a b m) r else 0 := by
  fin_cases m <;> fin_cases i <;>
    simp [evaluate,verticalCoefficients,velocityCos,cosine,f,Fin.sum_univ_succ] <;> ring

theorem acceleration_synthesis (a b : Coeff) (p : Point) (i : Fin 3) :
    acceleration a b p i=(if i=2 then (a 3)^2*f p.2*fp p.2 else 0)+
      series (fun m => if i=2 then evaluate (verticalCoefficients a b m) p.2 else 0)
        (fun m => evaluate (horizontalCoefficients a b m i) p.2) p.1 := by
  rw [acceleration_series]
  simp_rw [←horizontal_evaluation,vertical_evaluation]
  fin_cases i <;> rfl

def verticalProfile (a b : Coeff) (m : Fin 7) (r : ℝ) : ℝ :=
  primitive (verticalCoefficients a b m) r+
    ∑ h : Fin 2,(wave m h:ℝ)*doublePrimitive (horizontalCoefficients a b m h.castSucc) r

def profile (a b : Coeff) (i j : Fin 3) : Mode → ℝ → ℝ
  | none => fun r => if i=2 ∧ j=2 then -meanPotential (a 3) r else 0
  | some m => fun r =>
    if i=2 ∧ j=2 then verticalProfile a b m r
    else if j=2 then primitive (horizontalCoefficients a b m i) r
    else if i=2 then primitive (horizontalCoefficients a b m j) r else 0

def profileDerivative (a b : Coeff) (i j : Fin 3) : Mode → ℝ → ℝ
  | none => fun r => if i=2 ∧ j=2 then -(a 3)^2*f r*fp r else 0
  | some m => fun r =>
    if i=2 ∧ j=2 then -evaluate (verticalCoefficients a b m) r-
      ∑ h : Fin 2,(wave m h:ℝ)*primitive (horizontalCoefficients a b m h.castSucc) r
    else if j=2 then -evaluate (horizontalCoefficients a b m i) r
    else if i=2 then -evaluate (horizontalCoefficients a b m j) r else 0

theorem profile_derivative (a b : Coeff) (i j : Fin 3) (m : Mode) (r : ℝ) :
    HasDerivAt (profile a b i j m) (profileDerivative a b i j m r) r := by
  cases m with
  | none =>
    by_cases both : i=2 ∧ j=2
    · convert! (meanPotential_derivative (a 3) r).neg using 1
      all_goals
        try funext x
        simp [profile,profileDerivative,both,neg_mul]
    · simpa [profile,profileDerivative,both] using hasDerivAt_const r (0:ℝ)
  | some m =>
    by_cases both : i=2 ∧ j=2
    · have h := (primitive_derivative (verticalCoefficients a b m) r).add
        (HasDerivAt.fun_sum (u := Finset.univ) (fun h _ =>
          (doublePrimitive_derivative (horizontalCoefficients a b m h.castSucc) r).const_mul (wave m h:ℝ)))
      convert! h using 1
      all_goals
        try funext x
        simp [profile,profileDerivative,both,verticalProfile,mul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]
    · by_cases hj : j=2
      · have hi : i≠2 := fun hi => both ⟨hi,hj⟩
        simpa [profile,profileDerivative,hi,hj] using primitive_derivative (horizontalCoefficients a b m i) r
      · by_cases hi : i=2
        · simpa [profile,profileDerivative,both,hj,hi] using primitive_derivative (horizontalCoefficients a b m j) r
        · simpa [profile,profileDerivative,both,hj,hi] using hasDerivAt_const r (0:ℝ)

theorem profile_smooth (a b : Coeff) (i j : Fin 3) (m : Mode) :
    ContDiff ℝ ∞ (profile a b i j m) := by
  cases m <;> dsimp only [profile] <;> split_ifs <;>
    (try dsimp only [verticalProfile,primitive,doublePrimitive,first,second,meanPotential,f]) <;> fun_prop

theorem profile_top (a b : Coeff) (i j : Fin 3) (m : Mode) : profile a b i j m 1=0 := by
  cases m <;> simp [profile,verticalProfile,primitive_top,doublePrimitive_top,meanPotential,f]

def horizontal (i j : Fin 3) : Mode → (ℝ×ℝ) → ℝ
  | none => fun _ => 1
  | some m => fun x => if i=2 ∧ j=2 then Real.cos (phase m x.1 x.2) else Real.sin (phase m x.1 x.2)

def horizontalWave (m : Fin 7) (k : Fin 3) : ℝ :=
  if k=0 then (wave m 0:ℝ) else (wave m 1:ℝ)

def horizontalDerivative (i j : Fin 3) : Mode → Fin 3 → (ℝ×ℝ) → ℝ
  | none => fun _ _ => 0
  | some m => fun k x => if i=2 ∧ j=2 then -horizontalWave m k*Real.sin (phase m x.1 x.2)
    else horizontalWave m k*Real.cos (phase m x.1 x.2)

theorem phase_dx (m : Fin 7) (x y : ℝ) :
    HasDerivAt (fun v => phase m v y) (wave m 0:ℝ) x := by
  simpa [phase] using ((hasDerivAt_id x).const_mul (wave m 0:ℝ)).add_const ((wave m 1:ℝ)*y)
theorem phase_dy (m : Fin 7) (x y : ℝ) :
    HasDerivAt (fun v => phase m x v) (wave m 1:ℝ) y := by
  simpa [phase] using ((hasDerivAt_id y).const_mul (wave m 1:ℝ)).const_add ((wave m 0:ℝ)*x)

theorem horizontal_test (i j : Fin 3) (m : Mode) : IsHorizontalTest (horizontal i j m) := by
  cases m with
  | none => exact constant_horizontal_test
  | some m =>
    refine ⟨?_,?_,?_⟩
    · unfold horizontal
      split_ifs <;> dsimp only [phase] <;> fun_prop
    · intro x y
      simp only [horizontal,FreeSurfacePoloidalTriadWeak.cosine_period_x,FreeSurfacePoloidalTriadWeak.sine_period_x]
    · intro x y
      simp only [horizontal,FreeSurfacePoloidalTriadWeak.cosine_period_y,FreeSurfacePoloidalTriadWeak.sine_period_y]

theorem horizontal_dx (i j : Fin 3) (m : Mode) (x y : ℝ) :
    HasDerivAt (fun v => horizontal i j m (v,y)) (horizontalDerivative i j m 0 (x,y)) x := by
  cases m with
  | none => exact hasDerivAt_const x 1
  | some m =>
    by_cases both : i=2 ∧ j=2
    · simpa [horizontal,horizontalDerivative,horizontalWave,both,mul_comm] using (phase_dx m x y).cos
    · simpa [horizontal,horizontalDerivative,horizontalWave,both,mul_comm] using (phase_dx m x y).sin

theorem horizontal_dy (i j : Fin 3) (m : Mode) (x y : ℝ) :
    HasDerivAt (fun v => horizontal i j m (x,v)) (horizontalDerivative i j m 1 (x,y)) y := by
  cases m with
  | none => exact hasDerivAt_const y 1
  | some m =>
    by_cases both : i=2 ∧ j=2
    · simpa [horizontal,horizontalDerivative,horizontalWave,both,mul_comm] using (phase_dy m x y).cos
    · simpa [horizontal,horizontalDerivative,horizontalWave,both,mul_comm] using (phase_dy m x y).sin

def stress (a b : Coeff) (p : Point) (i j : Fin 3) : ℝ :=
  ∑ m,horizontal i j m p.1*profile a b i j m p.2

def stressDerivative (a b : Coeff) (p : Point) (i j k : Fin 3) : ℝ :=
  if k=2 then ∑ m,horizontal i j m p.1*profileDerivative a b i j m p.2
  else ∑ m,horizontalDerivative i j m k p.1*profile a b i j m p.2

theorem stress_symmetric (a b : Coeff) (p : Point) (i j : Fin 3) : stress a b p i j=stress a b p j i := by
  fin_cases i <;> fin_cases j <;> simp [stress,horizontal,profile]

theorem stress_top_zero (a b : Coeff) (x : ℝ×ℝ) (i j : Fin 3) : stress a b (x,1) i j=0 := by
  simp [stress,profile_top]

theorem stress_dx (a b : Coeff) (x y r : ℝ) (i j : Fin 3) :
    HasDerivAt (fun v => stress a b ((v,y),r) i j) (stressDerivative a b ((x,y),r) i j 0) x := by
  simpa [stress,stressDerivative] using HasDerivAt.fun_sum (u := Finset.univ)
    (fun m _ => (horizontal_dx i j m x y).mul_const (profile a b i j m r))
theorem stress_dy (a b : Coeff) (x y r : ℝ) (i j : Fin 3) :
    HasDerivAt (fun v => stress a b ((x,v),r) i j) (stressDerivative a b ((x,y),r) i j 1) y := by
  simpa [stress,stressDerivative] using HasDerivAt.fun_sum (u := Finset.univ)
    (fun m _ => (horizontal_dy i j m x y).mul_const (profile a b i j m r))
theorem stress_dr (a b : Coeff) (p : Point) (i j : Fin 3) :
    HasDerivAt (fun r => stress a b (p.1,r) i j) (stressDerivative a b p i j 2) p.2 := by
  simpa [stress,stressDerivative] using HasDerivAt.fun_sum (u := Finset.univ)
    (fun m _ => (profile_derivative a b i j m p.2).const_mul (horizontal i j m p.1))

theorem stress_divergence (a b : Coeff) (p : Point) (i : Fin 3) :
    (∑ j,stressDerivative a b p i j j) = -acceleration a b p i := by
  rw [acceleration_synthesis]
  fin_cases i <;>
    simp [stressDerivative,horizontal,horizontalDerivative,profile,profileDerivative,
      horizontalWave,series,Fin.sum_univ_succ,Fintype.sum_option] <;> ring

def depthPolynomial (c : Fin 7 → ℝ) (r : ℝ) : ℝ := ∑ n,c n*r^n.val
def primitiveCoefficients (p : Profile) : Fin 7 → ℝ :=
  ![p 0+p 1/2+p 2/3+p 3/4+p 4/5,-p 0,-p 1/2,-p 2/3,-p 3/4,-p 4/5,0]
def doublePrimitiveCoefficients (p : Profile) : Fin 7 → ℝ :=
  ![p 0/2+p 1/3+p 2/4+p 3/5+p 4/6,-p 0-p 1/2-p 2/3-p 3/4-p 4/5,
    p 0/2,p 1/6,p 2/12,p 3/20,p 4/30]
def meanCoefficients (d : ℝ) : Fin 7 → ℝ := ![0,0,0,0,-d^2/2,d^2,-d^2/2]
def profileCoefficients (a b : Coeff) (i j : Fin 3) : Mode → Fin 7 → ℝ
  | none => fun n => if i=2 ∧ j=2 then meanCoefficients (a 3) n else 0
  | some m => fun n =>
    if i=2 ∧ j=2 then primitiveCoefficients (verticalCoefficients a b m) n+
      ∑ h : Fin 2,(wave m h:ℝ)*doublePrimitiveCoefficients (horizontalCoefficients a b m h.castSucc) n
    else if j=2 then primitiveCoefficients (horizontalCoefficients a b m i) n
    else if i=2 then primitiveCoefficients (horizontalCoefficients a b m j) n else 0

theorem primitive_depth_polynomial (p : Profile) (r : ℝ) :
    primitive p r=depthPolynomial (primitiveCoefficients p) r := by
  simp [primitive,first,depthPolynomial,primitiveCoefficients,Fin.sum_univ_succ]
  ring
theorem doublePrimitive_depth_polynomial (p : Profile) (r : ℝ) :
    doublePrimitive p r=depthPolynomial (doublePrimitiveCoefficients p) r := by
  simp [doublePrimitive,second,depthPolynomial,doublePrimitiveCoefficients,Fin.sum_univ_succ]
  ring

/-- Exact support through depth six, including the retained mean. -/
theorem profile_depth_polynomial (a b : Coeff) (i j : Fin 3) (m : Mode) (r : ℝ) :
    profile a b i j m r=depthPolynomial (profileCoefficients a b i j m) r := by
  cases m <;> fin_cases i <;> fin_cases j <;>
    simp [profile,profileCoefficients,verticalProfile,primitive_depth_polynomial,
      doublePrimitive_depth_polynomial,depthPolynomial,meanCoefficients,meanPotential,f,Fin.sum_univ_succ] <;> ring

/-- Exact quadratic dependence along every affine amplitude history. The
temporal velocity b is fixed independently of that history. -/
theorem profile_affine_quadratic (a b c : Coeff) (t r : ℝ) (i j : Fin 3) (m : Mode) :
    profile (a+t • c) b i j m r=profile a b i j m r+
      t*(profile (a+c) b i j m r-profile (a-c) b i j m r)/2+
      t^2*(profile (a+c) b i j m r+profile (a-c) b i j m r-2*profile a b i j m r)/2 := by
  cases m with
  | none =>
    fin_cases i <;> fin_cases j <;> simp [profile,meanPotential]
    ring
  | some m =>
    fin_cases m <;> fin_cases i <;> fin_cases j <;>
      simp [profile,verticalProfile,primitive,doublePrimitive,first,second,
        horizontalCoefficients,verticalCoefficients,Fin.sum_univ_succ] <;> ring

theorem stress_affine_quadratic (a b c : Coeff) (t : ℝ) (p : Point) (i j : Fin 3) :
    stress (a+t • c) b p i j=stress a b p i j+
      t*(stress (a+c) b p i j-stress (a-c) b p i j)/2+
      t^2*(stress (a+c) b p i j+stress (a-c) b p i j-2*stress a b p i j)/2 := by
  simp only [stress,profile_affine_quadratic]
  simp [Fin.sum_univ_succ,Fintype.sum_option]
  ring

end
end Navier.Semantics.FreeSurfacePoloidalTriadStress
