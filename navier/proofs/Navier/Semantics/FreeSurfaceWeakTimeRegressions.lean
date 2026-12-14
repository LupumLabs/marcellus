import Navier.Semantics.FreeSurfaceWeakTimeWork

/-! Zero duration requires no pointwise time admission. A second regression
uses a divergence-free horizontal shear which jumps inside a positive time
cell. Its actual jet is discontinuous while its strain energy is integrable.
The zero Euler background isolates this temporal admission edge from budget
sharpness; the public bound admits arbitrary initial coefficients.
-/
namespace Navier.Semantics.FreeSurfaceWeakTimeRegressions
open Set MeasureTheory FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen
open FreeSurfaceTriadTestClosure FreeSurfaceTriadPolynomial FreeSurfaceWeakSlabLift
open FreeSurfaceWeakPeriodic FreeSurfaceWeakPhysicalWork FreeSurfaceWeakSmoothEmbedding
open FreeSurfaceWeakIntrinsicTrace FreeSurfaceWeakTimeWork
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

theorem cellMeasure_zero_duration (start : ℝ) : cellMeasure start 0=0 := by
  simp [cellMeasure]

theorem zero_duration_bound (a : Coeff) (start : ℝ) (w : ℝ → WeakField) :
    (∫ t in Icc start (start+0),
      physicalWork (coefficients a start t) (rate a) (weakJet (w t)))^2 ≤
      cellBudget a (rate a) 0*(∫ t in Icc start (start+0),
        2*period^(-2:ℤ)*‖strainL2 (weakJet (w t)).derivative‖^2) := by
  apply nonlinear_euler_work_bound a start 0 (by norm_num) w
  · simp [cellMeasure_zero_duration]
  · rw [cellMeasure_zero_duration]
    exact aestronglyMeasurable_zero_measure _
  · rw [cellMeasure_zero_duration]
    exact integrable_zero_measure

def shearScalar (c : ℝ) : ScalarC1 where
  value p := c*p.2
  dx _ := 0
  dy _ := 0
  dr _ := c
  continuous_value := continuous_const.mul continuous_snd
  continuous_dx := continuous_const
  continuous_dy := continuous_const
  continuous_dr := continuous_const
  derivative_x := fun x _ r => by
    change HasDerivAt (fun _ : ℝ => c*r) 0 x
    exact hasDerivAt_const x (c*r)
  derivative_y := fun _ y r => by
    change HasDerivAt (fun _ : ℝ => c*r) 0 y
    exact hasDerivAt_const y (c*r)
  derivative_r := fun _ _ r => by simpa using (hasDerivAt_id r).const_mul c

def shearField (c : ℝ) : C1Field where
  component i := shearScalar (if i=0 then c else 0)
  periodic_x := fun _ _ _ _ => rfl
  periodic_y := fun _ _ _ _ => rfl
  bottom_zero := fun _ _ => by simp [shearScalar]

theorem shear_compatible (c : ℝ) : embedC1 (shearField c)∈CompatibleWeakFields := by
  refine ⟨embedC1_intrinsic_zero_bottom _, ?_⟩
  rw [weakJet_embedC1]
  apply c1Jet_solenoidal
  intro p
  simp [C1Field.derivative,shearField,shearScalar,Fin.sum_univ_succ]

def jumpField (cut t : ℝ) : WeakField :=
  if t<cut then embedC1 (shearField 0) else embedC1 (shearField 1)

theorem jump_compatible (cut t : ℝ) : jumpField cut t∈CompatibleWeakFields := by
  unfold jumpField
  split_ifs <;> exact shear_compatible _

theorem jump_energy_integrable (start duration cut : ℝ) :
    Integrable (fun t => strainEnergy (jumpField cut t)) (cellMeasure start duration) := by
  let e0 := strainEnergy (embedC1 (shearField 0))
  let e1 := strainEnergy (embedC1 (shearField 1))
  have nonnegative0 : 0≤e0 := strainEnergy_nonneg _
  have nonnegative1 : 0≤e1 := strainEnergy_nonneg _
  have constant : Integrable (fun _ : ℝ => e0+e1) (cellMeasure start duration) := integrable_const _
  have measurable : AEStronglyMeasurable (fun t : ℝ => if t<cut then e0 else e1)
      (cellMeasure start duration) :=
    (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
  have bound : ∀ᵐ t ∂cellMeasure start duration, ‖if t<cut then e0 else e1‖≤e0+e1 := by
    apply ae_of_all
    intro t
    split_ifs <;> rw [Real.norm_eq_abs,abs_of_nonneg (by assumption)] <;> linarith
  simpa only [jumpField,apply_ite] using constant.mono' measurable bound

theorem rate_zero : rate (0:Coeff)=0 := by
  funext i
  fin_cases i <;> norm_num [rate]

theorem amplitude_zero (m : Fin 6) (i : Fin 3) : amplitude (0:Coeff) m i=0 := by
  fin_cases m <;> fin_cases i <;> norm_num [amplitude]

theorem nonlinear_zero (m : Fin 6) (i : Fin 3) : nonlinear (0:Coeff) m i=0 := by
  fin_cases m <;> fin_cases i <;> norm_num [nonlinear]

theorem physicalWorkC1_zero (w : C1Field) : physicalWorkC1 0 0 w=0 := by
  simp [physicalWorkC1,slabIntegral,acceleration,velocity,fullConvection,
    velocityGradient,amplitude_zero,nonlinear_zero]

theorem jump_zero_euler_action (start cut : ℝ) : workAction 0 start (jumpField cut)=0 := by
  funext t
  have coefficients_zero : coefficients 0 start t=0 := by simp [coefficients,rate_zero]
  unfold workAction jumpField
  rw [coefficients_zero,rate_zero]
  split_ifs <;> rw [physicalWork_smooth_agreement,physicalWorkC1_zero] <;> rfl

theorem jump_work_measurable (start duration cut : ℝ) :
    AEStronglyMeasurable (workAction 0 start (jumpField cut)) (cellMeasure start duration) := by
  rw [jump_zero_euler_action]
  exact aestronglyMeasurable_const

theorem jump_work_bound (start duration cut : ℝ) (hd : 0≤duration) :
    (∫ t in Icc start (start+duration),
      physicalWork (coefficients 0 start t) (rate 0) (weakJet (jumpField cut t)))^2 ≤
      cellBudget 0 (rate 0) duration*(∫ t in Icc start (start+duration),
        2*period^(-2:ℤ)*‖strainL2 (weakJet (jumpField cut t)).derivative‖^2) :=
  compatible_nonlinear_euler_work_bound 0 start duration hd (jumpField cut)
    (ae_of_all _ (jump_compatible cut)) (jump_work_measurable start duration cut)
    (jump_energy_integrable start duration cut)

def topObservable (j : Jet) : ℝ := inner ℝ (topL2 (fun _ => 1) continuous_const) (j.top 0)

theorem topObservable_continuous : Continuous topObservable :=
  continuous_const.inner ((PiLp.continuous_apply 2 _ 0).comp continuous_snd.snd)

theorem horizontal_unit_integral : (∫ _,(1:ℝ) ∂horizontalMeasure)=period^2 := by
  have oneIntegral : (∫ x in Icc (0:ℝ) period,(1:ℝ))=period := by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le period_pos.le]
    simp
  calc
    (∫ _,(1:ℝ) ∂horizontalMeasure) =
        (∫ x in Icc (0:ℝ) period,(1:ℝ))*(∫ x in Icc (0:ℝ) period,(1:ℝ)) := by
      simpa only [horizontalMeasure,mul_one] using
        integral_prod_mul (μ := volume.restrict (Icc (0:ℝ) period))
          (ν := volume.restrict (Icc (0:ℝ) period)) (fun _ : ℝ => (1:ℝ)) (fun _ : ℝ => (1:ℝ))
    _ = period^2 := by rw [oneIntegral]; ring

theorem topObservable_shear (c : ℝ) : topObservable (weakJet (embedC1 (shearField c)))=c*period^2 := by
  rw [weakJet_embedC1]
  change inner ℝ (topL2 (fun _ => 1) continuous_const)
    (topL2 (fun _ => c*1) continuous_const)=c*period^2
  rw [real_l2_inner]
  calc
    (∫ p,topL2 (fun _ => 1) continuous_const p * topL2 (fun _ => c*1) continuous_const p
      ∂horizontalMeasure) = ∫ p,c*(1:ℝ) ∂horizontalMeasure := by
        apply integral_congr_ae
        filter_upwards [(top_continuous_memLp (continuous_const : Continuous (fun _ : ℝ×ℝ => (1:ℝ)))).coeFn_toLp,
          (top_continuous_memLp (continuous_const : Continuous (fun _ : ℝ×ℝ => c*1))).coeFn_toLp] with p h1 hc
        change topL2 (fun _ => 1) continuous_const p=1 at h1
        change topL2 (fun _ => c*1) continuous_const p=c*1 at hc
        rw [h1,hc]
        ring
    _ = c*(∫ p,(1:ℝ) ∂horizontalMeasure) := integral_const_mul _ _
    _ = c*period^2 := by rw [horizontal_unit_integral]

theorem jump_topObservable (cut t : ℝ) :
    topObservable (weakJet (jumpField cut t))=if t<cut then 0 else period^2 := by
  unfold jumpField
  split_ifs <;> simp [topObservable_shear]

theorem jump_jet_not_continuousAt (cut : ℝ) :
    ¬ContinuousAt (fun t => weakJet (jumpField cut t)) cut := by
  intro continuousJet
  have continuousObservable := topObservable_continuous.continuousAt.comp continuousJet
  rw [Metric.continuousAt_iff] at continuousObservable
  obtain ⟨δ,hδ,nearby⟩ := continuousObservable (period^2/2) (by nlinarith [sq_pos_of_pos period_pos])
  have distance : dist (cut-δ/2) cut<δ := by
    rw [Real.dist_eq]
    have : cut-δ/2-cut= -δ/2 := by ring
    rw [this,abs_div,abs_neg,abs_of_pos hδ]
    norm_num
    linarith
  have impossible := nearby distance
  simp only [Function.comp_apply] at impossible
  rw [jump_topObservable,jump_topObservable,if_pos (by linarith : cut-δ/2<cut),if_neg (lt_irrefl cut)] at impossible
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (sq_nonneg period)] at impossible
  nlinarith [sq_pos_of_pos period_pos]

theorem jump_inside_unit_cell :
    (1/2:ℝ)∈Ioo (0:ℝ) (0+1) ∧
      ¬ContinuousAt (fun t => weakJet (jumpField (1/2) t)) (1/2) :=
  ⟨by norm_num,jump_jet_not_continuousAt (1/2)⟩

theorem discontinuous_admissible_unit_cell :
    (∀ᵐ t ∂cellMeasure 0 1,jumpField (1/2) t∈CompatibleWeakFields) ∧
    AEStronglyMeasurable (workAction 0 0 (jumpField (1/2))) (cellMeasure 0 1) ∧
    Integrable (fun t => strainEnergy (jumpField (1/2) t)) (cellMeasure 0 1) ∧
    ¬ContinuousAt (fun t => weakJet (jumpField (1/2) t)) (1/2) :=
  ⟨ae_of_all _ (jump_compatible (1/2)),jump_work_measurable 0 1 (1/2),
    jump_energy_integrable 0 1 (1/2),jump_jet_not_continuousAt (1/2)⟩

end
end Navier.Semantics.FreeSurfaceWeakTimeRegressions
