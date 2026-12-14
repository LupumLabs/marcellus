import Navier.FreeSurface.PiecewiseCharge.ModalMoments

/-! Conditional comparison with an actual weak solution. The residual is
constructed from the decoded reference; no error balance is a caller premise.
-/

namespace Navier.FreeSurface.PiecewiseCharge.EnergyHistory

open Set Filter MeasureTheory Finset
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open TensorCell PhysicalModeAdapter ModalCandidate ModalBounds ModalMoments

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

theorem integral_norm_square_bound {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → E} (hf : MemLp f 2 (timeMeasure a b)) (hab : a≤b) :
    (∫ t in a..b,‖f t‖)^2 ≤ (b-a)*∫ t in a..b,‖f t‖^2 := by
  have holder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall (fun _ : ℝ => zero_le_one))
    (Eventually.of_forall (fun t => norm_nonneg (f t)))
    (by simpa only [ENNReal.ofReal_ofNat] using
      (memLp_const (1 : ℝ) : MemLp _ 2 (timeMeasure a b)))
    (by simpa only [ENNReal.ofReal_ofNat] using hf.norm)
  have bound : (∫ t,‖f t‖ ∂timeMeasure a b) ≤ Real.sqrt (b-a)*
      Real.sqrt (∫ t,‖f t‖^2 ∂timeMeasure a b) := by
    simpa only [one_mul,Real.rpow_two,one_pow,integral_const,timeMeasure,
      measureReal_restrict_apply_univ,Real.volume_real_Icc,sub_nonneg.mpr hab,
      max_eq_left,smul_eq_mul,mul_one,← Real.sqrt_eq_rpow] using holder
  have h := (sq_le_sq₀ (integral_nonneg (fun t => norm_nonneg (f t)))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr bound
  rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr hab),
    Real.sq_sqrt (integral_nonneg (fun t => sq_nonneg ‖f t‖))] at h
  simpa only [timeMeasure,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hab] using h

theorem residual_prefix_charge (c : CellData) (hc : c.Valid) (m : Fin 3)
    (start t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    (∫ s in start..t,‖ModalCandidate.residual c hc m start (load c hc m start) s‖^2) ≤
      (modeI c m : ℝ) := by
  have hp := intervalIntegral.integral_mono_interval (μ := volume) (a := start) (b := t)
    (c := start) (d := start+(c.duration : ℝ)) le_rfl ht.1 ht.2
    (ae_of_all _ (fun _ => sq_nonneg _))
    (((residual_continuous c hc m start _ (load_continuous c hc m start)).norm.pow 2).intervalIntegrable _ _)
  exact hp.trans (residual_full_charge c hc m start (load_continuous c hc m start))

theorem kinematic_prefix_charge (c : CellData) (hc : c.Valid) (m : Fin 3)
    (start t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    (∫ s in start..t,‖physicalKinematicInsert (point c hc) (frequency m)
      (discrepancy c hc m start s)‖) ≤ Real.sqrt ((c.duration : ℝ)*(modeK c m : ℝ)) := by
  let f := fun s => physicalKinematicInsert (point c hc) (frequency m) (discrepancy c hc m start s)
  have hf : Continuous f := (physicalKinematicInsert _ _).continuous.comp
    (discrepancy_continuous c hc m start)
  have order : start≤start+(c.duration : ℝ) := le_add_of_nonneg_right (by exact_mod_cast hc.2.le)
  have whole := integral_norm_square_bound (continuous_time_memLp hf) order
  rw [show start+(c.duration : ℝ)-start=(c.duration : ℝ) by ring,
    kinematic_full_charge] at whole
  have wholeBound : (∫ s in start..start+(c.duration : ℝ),‖f s‖) ≤
      Real.sqrt ((c.duration : ℝ)*(modeK c m : ℝ)) :=
    (Real.le_sqrt (intervalIntegral.integral_nonneg_of_forall order (fun _ => norm_nonneg _))
      (mul_nonneg (by exact_mod_cast hc.2.le) (by exact_mod_cast modeK_nonneg c hc m))).mpr whole
  exact (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (ae_of_all _ (fun _ => norm_nonneg _)) ((hf.norm).intervalIntegrable _ _)).trans wholeBound

/-- The supplied solution obeys the actual affine Cartesian-load equation.
Its continuous trace is compared with this cell's decoded reference at every
interior time, using the positive full-cell charges. -/
theorem mode_cell_bound (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (u : ℝ → W (point c hc) (frequency m))
    (U : ℝ → X (point c hc) (frequency m))
    (hu : MemLp u 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) u
      (evolutionRhs _ _ (load c hc m start) u))
    (hU : ContinuousOn U (Icc start (start+(c.duration : ℝ))))
    (aeU : U =ᵐ[timeMeasure start (start+(c.duration : ℝ))] fun t => stateInclusion _ _ (u t))
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    ‖U t-state c hc m start t‖ ≤
      Real.sqrt (‖U start-state c hc m start start‖^2+(modeI c m : ℝ)/2)+
        Real.sqrt ((c.duration : ℝ)*(modeK c m : ℝ)) := by
  have order : start<start+(c.duration : ℝ) := lt_add_of_pos_right start (by exact_mod_cast hc.2)
  have hl := continuous_time_memLp (a := start) (b := start+(c.duration : ℝ)) (load_continuous c hc m start)
  have hr := continuous_time_memLp (a := start) (b := start+(c.duration : ℝ))
    (residual_continuous c hc m start _ (load_continuous c hc m start))
  have hz := continuous_time_memLp (a := start) (b := start+(c.duration : ℝ)) (discrepancy_continuous c hc m start)
  obtain ⟨E,hE,aeE,bound,unique⟩ :=
    Navier.Semantics.FreeSurfaceModalCandidateStability.weak_stability _ _ order
      (u-form c hc m start) (ModalCandidate.residual c hc m start (load c hc m start))
      (discrepancy c hc m start)
      (hu.sub (continuous_time_memLp (form_continuous c hc m start))) hr hz
      (reference_subtraction c hc m start _ u hl hu weak)
  have agree : EqOn (fun t => U t-state c hc m start t) E
      (Icc start (start+(c.duration : ℝ))) := by
    apply unique _ (hU.sub (state_continuous c hc m start).continuousOn)
    filter_upwards [aeU] with s hs
    simp only [hs,state,Pi.sub_apply,map_sub]
  have hs : start ∈ Icc start (start+(c.duration : ℝ)) := ⟨le_rfl,order.le⟩
  have h := bound start hs t ht ht.1
  rw [← agree hs,← agree ht] at h
  apply h.trans
  apply add_le_add
  · apply Real.sqrt_le_sqrt
    linarith [residual_prefix_charge c hc m start t ht]
  · exact kinematic_prefix_charge c hc m start t ht

def errorEnergy (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (U : ℝ → X (point c hc) (frequency m)) (t : ℝ) : ℝ :=
  ‖U t-state c hc m start t‖^2/2

theorem errorEnergy_physical (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (U : ℝ → X (point c hc) (frequency m)) (t : ℝ) :
    errorEnergy c hc m start U t=
      (‖velocity _ _ (U t-state c hc m start t)‖^2+
        ((parameterScales c.parameters m).R : ℝ)*
          ‖physicalHeight _ _ (U t-state c hc m start t)‖^2)/2 := by
  rw [errorEnergy,physical_state_norm_sq,restoring_parameter]

def radiusStep (X I K D : ℝ) : ℝ := Real.sqrt (X^2+I/4)+Real.sqrt (D*K/2)

theorem radiusStep_nonneg (X I K D : ℝ) : 0≤radiusStep X I K D :=
  add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem radiusStep_mono {X Y I J K L D E : ℝ}
    (hX : 0≤X) (hXY : X≤Y) (hIJ : I≤J) (hK : 0≤K) (hKL : K≤L)
    (hD : 0≤D) (hDE : D≤E) : radiusStep X I K D≤radiusStep Y J L E := by
  apply add_le_add (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Y-X)]))
    (Real.sqrt_le_sqrt (by nlinarith [mul_le_mul hDE hKL hK (hD.trans hDE)]))

theorem physical_half_scaling (a I K D : ℝ) :
    (Real.sqrt (a^2+I/2)+Real.sqrt (D*K))/Real.sqrt 2=
      radiusStep (a/Real.sqrt 2) I K D := by
  have h2 : (Real.sqrt (2 : ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have first : (a/Real.sqrt 2)^2+I/4=(a^2+I/2)/2 := by
    rw [div_pow,h2]
    ring
  rw [radiusStep,first,Real.sqrt_div' _ (by norm_num : (0 : ℝ)≤2),
    Real.sqrt_div' _ (by norm_num : (0 : ℝ)≤2)]
  ring

theorem sqrt_sum_squares {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    Real.sqrt (∑ i,a i^2)=‖WithLp.toLp 2 a‖ := by
  have h : ‖WithLp.toLp 2 a‖^2=∑ i,a i^2 := by
    simp only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs]
  rw [← h,Real.sqrt_sq (norm_nonneg _)]

theorem sharp_aggregation {ι : Type*} [Fintype ι] (x a b : ι → ℝ)
    (hx : ∀ i,0≤x i) (ha : ∀ i,0≤a i) (hb : ∀ i,0≤b i)
    (h : ∀ i,x i≤a i+b i) :
    Real.sqrt (∑ i,x i^2) ≤ Real.sqrt (∑ i,a i^2)+Real.sqrt (∑ i,b i^2) := by
  have first : Real.sqrt (∑ i,x i^2) ≤ Real.sqrt (∑ i,(a i+b i)^2) := by
    exact Real.sqrt_le_sqrt (sum_le_sum (fun i _ =>
      (sq_le_sq₀ (hx i) (add_nonneg (ha i) (hb i))).mpr (h i)))
  simp only [sqrt_sum_squares] at first ⊢
  exact first.trans (norm_add_le (WithLp.toLp 2 a) (WithLp.toLp 2 b))

def jointErrorRoot (c : CellData) (hc : c.Valid) (start : ℝ)
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m)) (t : ℝ) : ℝ :=
  Real.sqrt (∑ m,errorEnergy c hc m start (U m) t)

theorem jointErrorRoot_norm (c : CellData) (hc : c.Valid) (start : ℝ)
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m)) (t : ℝ) :
    jointErrorRoot c hc start U t=
      Real.sqrt (∑ m,‖U m t-state c hc m start t‖^2)/Real.sqrt 2 := by
  rw [jointErrorRoot]
  simp only [errorEnergy,← sum_div]
  exact Real.sqrt_div' _ (by norm_num)

/-- The three physical modes and both phases are combined before the final
energy bound. No factor depending on the number of modes is introduced. -/
theorem cell_bound (c : CellData) (hc : c.Valid) (start : ℝ)
    (u : (m : Fin 3) → ℝ → W (point c hc) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m))
    (hu : ∀ m,MemLp (u m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : ∀ m,HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) (u m)
      (evolutionRhs _ _ (load c hc m start) (u m)))
    (hU : ∀ m,ContinuousOn (U m) (Icc start (start+(c.duration : ℝ))))
    (aeU : ∀ m,U m =ᵐ[timeMeasure start (start+(c.duration : ℝ))]
      fun t => stateInclusion _ _ (u m t))
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    jointErrorRoot c hc start U t ≤
      radiusStep (jointErrorRoot c hc start U start) (c.I : ℝ) (c.K : ℝ) (c.duration : ℝ) := by
  have h := sharp_aggregation
    (fun m => ‖U m t-state c hc m start t‖)
    (fun m => Real.sqrt (‖U m start-state c hc m start start‖^2+(modeI c m : ℝ)/2))
    (fun m => Real.sqrt ((c.duration : ℝ)*(modeK c m : ℝ)))
    (fun _ => norm_nonneg _) (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    (fun m => mode_cell_bound c hc m start (u m) (U m) (hu m) (weak m) (hU m) (aeU m) t ht)
  have squaresI (m : Fin 3) :
      (Real.sqrt (‖U m start-state c hc m start start‖^2+(modeI c m : ℝ)/2))^2=
        ‖U m start-state c hc m start start‖^2+(modeI c m : ℝ)/2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (div_nonneg (by exact_mod_cast modeI_nonneg c hc m) (by norm_num)))
  have squaresK (m : Fin 3) : (Real.sqrt ((c.duration : ℝ)*(modeK c m : ℝ)))^2=
      (c.duration : ℝ)*(modeK c m : ℝ) :=
    Real.sq_sqrt (mul_nonneg (by exact_mod_cast hc.2.le) (by exact_mod_cast modeK_nonneg c hc m))
  simp_rw [squaresI,squaresK] at h
  simp only [sum_add_distrib,← sum_div,← mul_sum,modeI,modeK,← Rat.cast_sum] at h
  change Real.sqrt (∑ m,‖U m t-state c hc m start t‖^2) ≤
    Real.sqrt ((∑ m,‖U m start-state c hc m start start‖^2)+(c.I : ℝ)/2)+
      Real.sqrt ((c.duration : ℝ)*(c.K : ℝ)) at h
  have scaled := div_le_div_of_nonneg_right h (Real.sqrt_nonneg (2 : ℝ))
  rw [jointErrorRoot_norm,jointErrorRoot_norm]
  have hn : 0≤∑ m,‖U m start-state c hc m start start‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have half := physical_half_scaling (Real.sqrt (∑ m,‖U m start-state c hc m start start‖^2))
    (c.I : ℝ) (c.K : ℝ) (c.duration : ℝ)
  rw [Real.sq_sqrt hn] at half
  rw [← half]
  exact scaled

theorem outward_cell_bound (c : CellData) (hc : c.Valid) (start : ℝ)
    (u : (m : Fin 3) → ℝ → W (point c hc) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m))
    (hu : ∀ m,MemLp (u m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : ∀ m,HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) (u m)
      (evolutionRhs _ _ (load c hc m start) (u m)))
    (hU : ∀ m,ContinuousOn (U m) (Icc start (start+(c.duration : ℝ))))
    (aeU : ∀ m,U m =ᵐ[timeMeasure start (start+(c.duration : ℝ))]
      fun t => stateInclusion _ _ (u m t))
    (X A B Y Z : ℝ) (hX : jointErrorRoot c hc start U start≤X)
    (hA : Real.sqrt (X^2+(c.I : ℝ)/4)≤A)
    (hB : Real.sqrt ((c.duration : ℝ)*(c.K : ℝ)/2)≤B)
    (hY : A+B≤Y) (hZ : Y≤Z)
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    jointErrorRoot c hc start U t≤Z := by
  have h := cell_bound c hc start u U hu weak hU aeU t ht
  have hm : radiusStep (jointErrorRoot c hc start U start) (c.I : ℝ) (c.K : ℝ) (c.duration : ℝ)≤
      radiusStep X (c.I : ℝ) (c.K : ℝ) (c.duration : ℝ) :=
    radiusStep_mono (Real.sqrt_nonneg _) hX le_rfl
      (by exact_mod_cast c.K_nonneg hc) le_rfl (by exact_mod_cast hc.2.le) le_rfl
  exact (h.trans hm).trans ((add_le_add hA hB).trans (hY.trans hZ))

end
end Navier.FreeSurface.PiecewiseCharge.EnergyHistory
