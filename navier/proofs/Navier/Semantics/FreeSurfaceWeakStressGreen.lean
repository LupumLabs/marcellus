import Navier.Semantics.FreeSurfaceWeakSlabGreen

/-! The concrete six-wave auxiliary stress satisfies physical Green against
arbitrary independently admitted weak fields. The finite separation belongs
only to the stress; it imposes no Fourier restriction on physical tests.
-/
namespace Navier.Semantics.FreeSurfaceWeakStressGreen
open Set MeasureTheory FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure
open FreeSurfaceWeakSlabLift FreeSurfaceWeakSlabMoments FreeSurfaceWeakPeriodic
open FreeSurfaceWeakSlabGreen
open scoped Topology ContDiff RealInnerProductSpace BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

def profile (a b : Coeff) (i j : Fin 3) (m : Fin 6) (r : ℝ) : ℝ :=
  if i=2 ∧ j=2 then
    ((wave m 0:ℝ)*nonlinear a m 0+(wave m 1:ℝ)*nonlinear a m 1)/2*primitiveThree r
  else if j=2 then amplitude b m i*primitiveOne r+nonlinear a m i/2*primitiveTwo r
  else if i=2 then amplitude b m j*primitiveOne r+nonlinear a m j/2*primitiveTwo r
  else 0

def horizontal (i j : Fin 3) (m : Fin 6) (x : ℝ×ℝ) : ℝ :=
  if i=2 ∧ j=2 then Real.cos (phase m x.1 x.2) else Real.sin (phase m x.1 x.2)

def horizontalDerivative (i j : Fin 3) (m : Fin 6) (k : Fin 3) (x : ℝ×ℝ) : ℝ :=
  if i=2 ∧ j=2 then -horizontalWave m k*Real.sin (phase m x.1 x.2)
  else horizontalWave m k*Real.cos (phase m x.1 x.2)

def separated (a b : Coeff) (i j : Fin 3) (m : Fin 6) (p : Point) : ℝ :=
  horizontal i j m p.1*profile a b i j m p.2

def separatedDerivative (a b : Coeff) (i j : Fin 3) (m : Fin 6) (p : Point) : ℝ :=
  if j=2 then horizontal i j m p.1*deriv (profile a b i j m) p.2
  else horizontalDerivative i j m j p.1*profile a b i j m p.2

theorem profile_smooth (a b : Coeff) (i j : Fin 3) (m : Fin 6) :
    ContDiff ℝ ∞ (profile a b i j m) := by
  unfold profile
  split_ifs <;> try dsimp only [primitiveOne, primitiveTwo, primitiveThree]
  all_goals fun_prop

theorem profile_top (a b : Coeff) (i j : Fin 3) (m : Fin 6) : profile a b i j m 1=0 := by
  unfold profile
  split_ifs <;> norm_num [primitiveOne, primitiveTwo, primitiveThree]

theorem horizontal_test (i j : Fin 3) (m : Fin 6) : IsHorizontalTest (horizontal i j m) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold horizontal
    split_ifs <;> dsimp only [phase]
    all_goals fun_prop
  · intro x y
    simp only [horizontal, cosine_period_x, sine_period_x]
  · intro x y
    simp only [horizontal, cosine_period_y, sine_period_y]

theorem horizontalDerivative_continuous (i j : Fin 3) (m : Fin 6) (k : Fin 3) :
    Continuous (horizontalDerivative i j m k) := by
  unfold horizontalDerivative
  split_ifs <;> dsimp only [phase]
  all_goals fun_prop

theorem horizontal_dx (i j : Fin 3) (m : Fin 6) (x y : ℝ) :
    HasDerivAt (fun v => horizontal i j m (v,y)) (horizontalDerivative i j m 0 (x,y)) x := by
  by_cases both : i=2 ∧ j=2
  · simpa [horizontal, horizontalDerivative, both, horizontalWave, mul_comm] using (phase_dx m x y).cos
  · simpa [horizontal, horizontalDerivative, both, horizontalWave, mul_comm] using (phase_dx m x y).sin

theorem horizontal_dy (i j : Fin 3) (m : Fin 6) (x y : ℝ) :
    HasDerivAt (fun v => horizontal i j m (x,v)) (horizontalDerivative i j m 1 (x,y)) y := by
  by_cases both : i=2 ∧ j=2
  · simpa [horizontal, horizontalDerivative, both, horizontalWave, mul_comm] using (phase_dy m x y).cos
  · simpa [horizontal, horizontalDerivative, both, horizontalWave, mul_comm] using (phase_dy m x y).sin

theorem horizontal_partial (i j : Fin 3) (m : Fin 6) (k : Fin 3) (hk : k≠2) (p : Point) :
    testPartial (fun z : Point => horizontal i j m z.1) k p = horizontalDerivative i j m k p.1 := by
  fin_cases k
  · exact (horizontal_dx i j m p.1.1 p.1.2).deriv
  · exact (horizontal_dy i j m p.1.1 p.1.2).deriv
  · exact (hk rfl).elim

theorem stress_synthesis (a b : Coeff) (i j : Fin 3) (p : Point) :
    stress a b p.1.1 p.1.2 p.2 i j = ∑ m, separated a b i j m p := by
  by_cases hi : i=2 <;> by_cases hj : j=2
  all_goals simp [stress, separated, horizontal, profile, hi, hj, mul_comm]

theorem stressDerivative_synthesis (a b : Coeff) (i j : Fin 3) (p : Point) :
    stressDerivative a b p.1.1 p.1.2 p.2 i j j = ∑ m, separatedDerivative a b i j m p := by
  fin_cases j
  · have actual := stress_dx a b p.1.1 p.1.2 p.2 i 0
    have series := HasDerivAt.fun_sum (u := Finset.univ) (fun m _ =>
      (horizontal_dx i 0 m p.1.1 p.1.2).mul_const (profile a b i 0 m p.2))
    have same : (fun x => stress a b x p.1.2 p.2 i 0) =
        fun x => ∑ m, horizontal i 0 m (x,p.1.2)*profile a b i 0 m p.2 := by
      funext x
      exact stress_synthesis a b i 0 ((x,p.1.2),p.2)
    rw [same] at actual
    simpa [separatedDerivative] using actual.unique series
  · have actual := stress_dy a b p.1.1 p.1.2 p.2 i 1
    have series := HasDerivAt.fun_sum (u := Finset.univ) (fun m _ =>
      (horizontal_dy i 1 m p.1.1 p.1.2).mul_const (profile a b i 1 m p.2))
    have same : (fun y => stress a b p.1.1 y p.2 i 1) =
        fun y => ∑ m, horizontal i 1 m (p.1.1,y)*profile a b i 1 m p.2 := by
      funext y
      exact stress_synthesis a b i 1 ((p.1.1,y),p.2)
    rw [same] at actual
    simpa [separatedDerivative] using actual.unique series
  · have actual := stress_dr a b p.1.1 p.1.2 p.2 i 2
    have series := HasDerivAt.fun_sum (x := p.2) (u := Finset.univ) (fun m _ =>
      (((profile_smooth a b i 2 m).differentiable (by simp)).differentiableAt.hasDerivAt).const_mul
        (horizontal i 2 m p.1))
    have same : (fun r => stress a b p.1.1 p.1.2 r i 2) =
        fun r => ∑ m, horizontal i 2 m p.1*profile a b i 2 m r := by
      funext r
      exact stress_synthesis a b i 2 (p.1,r)
    rw [same] at actual
    simpa [separatedDerivative] using actual.unique series

theorem separated_continuous (a b : Coeff) (i j : Fin 3) (m : Fin 6) :
    Continuous (separated a b i j m) :=
  ((horizontal_test i j m).1.continuous.comp continuous_fst).mul
    ((profile_smooth a b i j m).continuous.comp continuous_snd)

theorem separatedDerivative_continuous (a b : Coeff) (i j : Fin 3) (m : Fin 6) :
    Continuous (separatedDerivative a b i j m) := by
  unfold separatedDerivative
  split_ifs
  · exact ((horizontal_test i j m).1.continuous.comp continuous_fst).mul
      (((profile_smooth a b i j m).continuous_deriv (by simp)).comp continuous_snd)
  · exact ((horizontalDerivative_continuous i j m j).comp continuous_fst).mul
      ((profile_smooth a b i j m).continuous.comp continuous_snd)

theorem continuous_mul_integrable (f : Point → ℝ) (hf : Continuous f) (u : SlabL2) :
    Integrable (fun p => f p*u p) slabMeasure := by
  apply (real_l2_mul_integrable (slabL2 f hf) u).congr
  filter_upwards [(continuous_memLp hf).coeFn_toLp] with p hp
  change slabL2 f hf p = f p at hp
  rw [hp]

theorem green_component (a b : Coeff) (w : WeakField)
    (bottom : ∀ i, bottomTrace (w.value i) (w.derivative i 2)=0) (i j : Fin 3) :
    (∫ p, stressDerivative a b p.1.1 p.1.2 p.2 i j j*w.value i p ∂slabMeasure)+
      (∫ p, stress a b p.1.1 p.1.2 p.2 i j*w.derivative i j p ∂slabMeasure)=0 := by
  have mode (m : Fin 6) :
      (∫ p, separatedDerivative a b i j m p*w.value i p ∂slabMeasure)+
        (∫ p, separated a b i j m p*w.derivative i j p ∂slabMeasure)=0 := by
    by_cases hj : j=2
    · subst j
      exact vertical_zero_bottom_top_stress (horizontal_test i 2 m) (w.weak i 2) (bottom i)
        (profile_smooth a b i 2 m).continuous ((profile_smooth a b i 2 m).continuous_deriv (by simp))
        (fun r => ((profile_smooth a b i 2 m).differentiable (by simp)).differentiableAt.hasDerivAt)
        (profile_top a b i 2 m)
    · have identity := horizontal_green (horizontal_test i j m)
        (horizontalDerivative_continuous i j m j) j hj (horizontal_partial i j m j hj)
        (w.weak i j) (profile a b i j m) (profile_smooth a b i j m).continuous
      simpa only [separatedDerivative, if_neg hj, separated] using identity
  have derivativeAction :
      (∫ p, stressDerivative a b p.1.1 p.1.2 p.2 i j j*w.value i p ∂slabMeasure) =
        ∑ m, ∫ p, separatedDerivative a b i j m p*w.value i p ∂slabMeasure := by
    simp_rw [stressDerivative_synthesis, Finset.sum_mul]
    exact integral_finsetSum _ (fun m _ => continuous_mul_integrable _
      (separatedDerivative_continuous a b i j m) (w.value i))
  have stressAction :
      (∫ p, stress a b p.1.1 p.1.2 p.2 i j*w.derivative i j p ∂slabMeasure) =
        ∑ m, ∫ p, separated a b i j m p*w.derivative i j p ∂slabMeasure := by
    simp_rw [stress_synthesis, Finset.sum_mul]
    exact integral_finsetSum _ (fun m _ => continuous_mul_integrable _
      (separated_continuous a b i j m) (w.derivative i j))
  rw [derivativeAction, stressAction, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (fun m _ => mode m)

end
end Navier.Semantics.FreeSurfaceWeakStressGreen
