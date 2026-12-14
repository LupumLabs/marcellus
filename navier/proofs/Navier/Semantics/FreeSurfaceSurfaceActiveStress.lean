import Navier.Semantics.FreeSurfaceSurfaceActiveProfiles

/-! A symmetric loaded stress for the complete acceleration. Its divergence
retains the raw vertical mean; its top traction is the negative prescribed
normal/shear load plus gravity-capillary restoring load. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveStress
open Set MeasureTheory FreeSurfaceSurfaceActiveAlgebra FreeSurfaceSurfaceActiveSpectrum
open FreeSurfaceSurfaceActiveConvection FreeSurfaceSurfaceActiveWeak FreeSurfaceSurfaceActiveProfiles
open FreeSurfaceSurfaceActiveWork
open FreeSurfacePoloidalTriadStress (Profile evaluate primitive doublePrimitive
  primitive_derivative doublePrimitive_derivative primitive_top doublePrimitive_top)
open FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure FreeSurfaceWeakPeriodic
open scoped BigOperators Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

abbrev Mode := Option (Fin 8)

def boundarySine (s : Shear) (m : Fin 8) : Vector :=
  if m.val=0 then ![0,s 0,0] else if m.val=1 then ![-2*s 1,0,0] else
    if m.val=2 then ![-2*s 2,s 2,0] else 0
def boundaryCosine (z n : Height) (m : Fin 8) : ℝ :=
  if m.val=0 then n 0-2*z 0 else if m.val=1 then n 1-5*z 1 else 0

@[simp] theorem boundarySine_vertical_zero (s : Shear) (m : Fin 8) : boundarySine s m 2=0 := by
  fin_cases m <;> rfl

theorem boundary_transverse (s : Shear) (m : Fin 8) :
    (∑ j : Fin 2,(wave m.castSucc j:ℝ)*boundarySine s m j.castSucc)=0 := by
  fin_cases m <;> simp [boundarySine,wave,Fin.sum_univ_succ]

theorem boundary_synthesis (z n : Height) (s : Shear) (x : ℝ×ℝ) (i : Fin 3) :
    boundaryValue z n s x i=
      ∑ m : Fin 8,((if i.val=2 then boundaryCosine z n m else 0)*
        Real.cos (phase m.castSucc x.1 x.2)+boundarySine s m i*Real.sin (phase m.castSucc x.1 x.2)) := by
  fin_cases i <;>
    simp [boundaryValue,boundarySine,boundaryCosine,traction,restoring,phase,wave,Fin.sum_univ_succ] <;> ring

def verticalProfile (a b : Coeff) (z n : Height) (m : Fin 8) (r : ℝ) : ℝ :=
  primitive (verticalCoefficients a b m) r+
    ∑ j : Fin 2,(wave m.castSucc j:ℝ)*doublePrimitive (horizontalCoefficients a b m j.castSucc) r-
      boundaryCosine z n m

def profile (a b : Coeff) (z n : Height) (s : Shear) (i j : Fin 3) : Mode → ℝ → ℝ
  | none => fun r => if i=2 ∧ j=2 then -meanPotential a r else 0
  | some m => fun r =>
    if i=2 ∧ j=2 then verticalProfile a b z n m r
    else if j=2 then primitive (horizontalCoefficients a b m i) r-boundarySine s m i
    else if i=2 then primitive (horizontalCoefficients a b m j) r-boundarySine s m j else 0

def profileDerivative (a b : Coeff) (i j : Fin 3) : Mode → ℝ → ℝ
  | none => fun r => if i=2 ∧ j=2 then -mean a r 2 else 0
  | some m => fun r =>
    if i=2 ∧ j=2 then -evaluate (verticalCoefficients a b m) r-
      ∑ h : Fin 2,(wave m.castSucc h:ℝ)*primitive (horizontalCoefficients a b m h.castSucc) r
    else if j=2 then -evaluate (horizontalCoefficients a b m i) r
    else if i=2 then -evaluate (horizontalCoefficients a b m j) r else 0

theorem profile_derivative (a b : Coeff) (z n : Height) (s : Shear)
    (i j : Fin 3) (m : Mode) (r : ℝ) :
    HasDerivAt (profile a b z n s i j m) (profileDerivative a b i j m r) r := by
  cases m with
  | none =>
    by_cases both : i=2 ∧ j=2
    · convert! (meanPotential_derivative a r).neg using 1
      all_goals
        try funext x
        simp [profile,profileDerivative,both]
    · simpa [profile,profileDerivative,both] using hasDerivAt_const r (0:ℝ)
  | some m =>
    by_cases both : i=2 ∧ j=2
    · have h := ((primitive_derivative (verticalCoefficients a b m) r).add
        (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
          (doublePrimitive_derivative (horizontalCoefficients a b m j.castSucc) r).const_mul
            (wave m.castSucc j:ℝ)))).sub_const (boundaryCosine z n m)
      convert! h using 1
      all_goals
        try funext x
        simp [profile,profileDerivative,both,verticalProfile,mul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]
    · by_cases hj : j=2
      · have hi : i≠2 := fun hi => both ⟨hi,hj⟩
        simpa [profile,profileDerivative,hi,hj] using
          (primitive_derivative (horizontalCoefficients a b m i) r).sub_const (boundarySine s m i)
      · by_cases hi : i=2
        · simpa [profile,profileDerivative,both,hj,hi] using
            (primitive_derivative (horizontalCoefficients a b m j) r).sub_const (boundarySine s m j)
        · simpa [profile,profileDerivative,both,hj,hi] using hasDerivAt_const r (0:ℝ)

theorem profile_smooth (a b : Coeff) (z n : Height) (s : Shear)
    (i j : Fin 3) (m : Mode) : ContDiff ℝ ∞ (profile a b z n s i j m) := by
  cases m <;> dsimp only [profile] <;> split_ifs <;>
    (try dsimp only [verticalProfile,primitive,doublePrimitive,
      FreeSurfacePoloidalTriadStress.first,FreeSurfacePoloidalTriadStress.second,
      meanPotential,firstVertical,secondVertical,FreeSurfacePoloidalTriadAlgebra.f]) <;> fun_prop

theorem profileDerivative_continuous (a b : Coeff) (z n : Height) (s : Shear)
    (i j : Fin 3) (m : Mode) : Continuous (profileDerivative a b i j m) := by
  have same : profileDerivative a b i j m=deriv (profile a b z n s i j m) := by
    funext r
    exact (profile_derivative a b z n s i j m r).deriv.symm
  rw [same]
  exact (profile_smooth a b z n s i j m).continuous_deriv (by simp)

def horizontal (i j : Fin 3) : Mode → (ℝ×ℝ) → ℝ
  | none => fun _ => 1
  | some m => fun x => if i=2 ∧ j=2 then Real.cos (phase m.castSucc x.1 x.2)
    else Real.sin (phase m.castSucc x.1 x.2)
def horizontalWave (m : Fin 8) (k : Fin 3) : ℝ :=
  if k=0 then (wave m.castSucc 0:ℝ) else (wave m.castSucc 1:ℝ)
def horizontalDerivative (i j : Fin 3) : Mode → Fin 3 → (ℝ×ℝ) → ℝ
  | none => fun _ _ => 0
  | some m => fun k x => if i=2 ∧ j=2 then
    -horizontalWave m k*Real.sin (phase m.castSucc x.1 x.2)
    else horizontalWave m k*Real.cos (phase m.castSucc x.1 x.2)

theorem sine_period_x (m : Fin 9) (x y : ℝ) :
    Real.sin (phase m (x+period) y)=Real.sin (phase m x y) := by
  rw [show phase m (x+period) y=phase m x y+(wave m 0)*(2*Real.pi) by unfold phase period; ring,
    Real.sin_add_int_mul_two_pi]
theorem cosine_period_x (m : Fin 9) (x y : ℝ) :
    Real.cos (phase m (x+period) y)=Real.cos (phase m x y) := by
  rw [show phase m (x+period) y=phase m x y+(wave m 0)*(2*Real.pi) by unfold phase period; ring,
    Real.cos_add_int_mul_two_pi]
theorem sine_period_y (m : Fin 9) (x y : ℝ) :
    Real.sin (phase m x (y+period))=Real.sin (phase m x y) := by
  rw [show phase m x (y+period)=phase m x y+(wave m 1)*(2*Real.pi) by unfold phase period; ring,
    Real.sin_add_int_mul_two_pi]
theorem cosine_period_y (m : Fin 9) (x y : ℝ) :
    Real.cos (phase m x (y+period))=Real.cos (phase m x y) := by
  rw [show phase m x (y+period)=phase m x y+(wave m 1)*(2*Real.pi) by unfold phase period; ring,
    Real.cos_add_int_mul_two_pi]

theorem phase_dx (m : Fin 8) (x y : ℝ) :
    HasDerivAt (fun v => phase m.castSucc v y) (wave m.castSucc 0:ℝ) x := by
  simpa [phase] using ((hasDerivAt_id x).const_mul (wave m.castSucc 0:ℝ)).add_const
    ((wave m.castSucc 1:ℝ)*y)
theorem phase_dy (m : Fin 8) (x y : ℝ) :
    HasDerivAt (fun v => phase m.castSucc x v) (wave m.castSucc 1:ℝ) y := by
  simpa [phase] using ((hasDerivAt_id y).const_mul (wave m.castSucc 1:ℝ)).const_add
    ((wave m.castSucc 0:ℝ)*x)

theorem horizontal_test (i j : Fin 3) (m : Mode) : IsHorizontalTest (horizontal i j m) := by
  cases m with
  | none => exact FreeSurfacePoloidalTriadWeak.constant_horizontal_test
  | some m =>
    refine ⟨?_,?_,?_⟩
    · unfold horizontal
      split_ifs <;> dsimp only [phase] <;> fun_prop
    · intro x y
      simp only [horizontal,cosine_period_x,sine_period_x]
    · intro x y
      simp only [horizontal,cosine_period_y,sine_period_y]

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

def stress (a b : Coeff) (z n : Height) (s : Shear) (p : Point) (i j : Fin 3) : ℝ :=
  ∑ m,horizontal i j m p.1*profile a b z n s i j m p.2
def stressDerivative (a b : Coeff) (z n : Height) (s : Shear)
    (p : Point) (i j k : Fin 3) : ℝ :=
  ∑ m,if k=2 then horizontal i j m p.1*profileDerivative a b i j m p.2
    else horizontalDerivative i j m k p.1*profile a b z n s i j m p.2

theorem stress_symmetric (a b : Coeff) (z n : Height) (s : Shear) (p : Point) (i j : Fin 3) :
    stress a b z n s p i j=stress a b z n s p j i := by
  fin_cases i <;> fin_cases j <;> simp [stress,horizontal,profile]

theorem stress_top (a b : Coeff) (z n : Height) (s : Shear) (x : ℝ×ℝ) (i : Fin 3) :
    stress a b z n s (x,1) i 2= -boundaryValue z n s x i := by
  rw [boundary_synthesis]
  fin_cases i <;>
    simp [stress,horizontal,profile,verticalProfile,primitive_top,doublePrimitive_top,meanPotential_top,
      Fintype.sum_option,Finset.sum_neg_distrib,mul_neg,mul_comm]

theorem stress_dx (a b : Coeff) (z n : Height) (s : Shear) (x y r : ℝ) (i j : Fin 3) :
    HasDerivAt (fun v => stress a b z n s ((v,y),r) i j)
      (stressDerivative a b z n s ((x,y),r) i j 0) x := by
  simpa [stress,stressDerivative] using HasDerivAt.fun_sum (u := Finset.univ)
    (fun m _ => (horizontal_dx i j m x y).mul_const (profile a b z n s i j m r))
theorem stress_dy (a b : Coeff) (z n : Height) (s : Shear) (x y r : ℝ) (i j : Fin 3) :
    HasDerivAt (fun v => stress a b z n s ((x,v),r) i j)
      (stressDerivative a b z n s ((x,y),r) i j 1) y := by
  simpa [stress,stressDerivative] using HasDerivAt.fun_sum (u := Finset.univ)
    (fun m _ => (horizontal_dy i j m x y).mul_const (profile a b z n s i j m r))
theorem stress_dr (a b : Coeff) (z n : Height) (s : Shear) (p : Point) (i j : Fin 3) :
    HasDerivAt (fun r => stress a b z n s (p.1,r) i j)
      (stressDerivative a b z n s p i j 2) p.2 := by
  simpa [stress,stressDerivative] using HasDerivAt.fun_sum (u := Finset.univ)
    (fun m _ => (profile_derivative a b z n s i j m p.2).const_mul (horizontal i j m p.1))

theorem mode_divergence (a b : Coeff) (z n : Height) (s : Shear) (p : Point)
    (i : Fin 3) (m : Fin 8) :
    (∑ j : Fin 3,if j=2 then horizontal i j (some m) p.1*profileDerivative a b i j (some m) p.2
      else horizontalDerivative i j (some m) j p.1*profile a b z n s i j (some m) p.2)=
    -((if i.val=2 then evaluate (verticalCoefficients a b m) p.2 else 0)*
      Real.cos (phase m.castSucc p.1.1 p.1.2)+
        evaluate (horizontalCoefficients a b m i) p.2*Real.sin (phase m.castSucc p.1.1 p.1.2)) := by
  have transverse := boundary_transverse s m
  simp only [Fin.sum_univ_two] at transverse
  change (wave m.castSucc 0:ℝ)*boundarySine s m 0+
    (wave m.castSucc 1:ℝ)*boundarySine s m 1=0 at transverse
  fin_cases i
  · simp [Fin.sum_univ_three,horizontal,horizontalDerivative,horizontalWave,profile,profileDerivative,mul_comm]
  · simp [Fin.sum_univ_three,horizontal,horizontalDerivative,horizontalWave,profile,profileDerivative,mul_comm]
  · simp [Fin.sum_univ_three,horizontal,horizontalDerivative,horizontalWave,profile,profileDerivative,
      FreeSurfacePoloidalTriadStress.evaluate_zero,Fin.sum_univ_two]
    linear_combination -Real.cos (phase m.castSucc p.1.1 p.1.2)*transverse

theorem stress_divergence (a b : Coeff) (z n : Height) (s : Shear) (p : Point) (i : Fin 3) :
    (∑ j,stressDerivative a b z n s p i j j)= -acceleration a b p i := by
  unfold stressDerivative
  rw [Finset.sum_comm,Fintype.sum_option]
  simp_rw [mode_divergence]
  rw [acceleration_synthesis]
  fin_cases i <;>
    simp [horizontalDerivative,horizontal,profileDerivative,raw_mean,Fin.sum_univ_succ,
      Finset.sum_neg_distrib,neg_add_rev]
  ring

end
end Navier.Semantics.FreeSurfaceSurfaceActiveStress
